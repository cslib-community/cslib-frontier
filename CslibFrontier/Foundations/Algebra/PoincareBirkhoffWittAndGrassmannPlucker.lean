/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The Poincaré–Birkhoff–Witt Theorem and Grassmann–Plücker Quadratic Relations

Strictly computable (`0 noncomputable`), zero-`Real`, and zero-`Complex` (`assert_not_exists Real`,
`assert_not_exists Complex`) formalization of:

1. **Poincaré–Birkhoff–Witt Theorem for Finite-Rank Free `R`-Lie Algebras (Poincaré 1900;
   Birkhoff 1937; Witt 1937; cf. Humphreys, *Introduction to Lie Algebras and Representation
   Theory*, §17.3):**
   Characteristic-free Lie structure constants `FreeLieStruct R d` (`[e_i, e_i] = 0`, valid in
   `char 2`), computable universal enveloping `R`-algebra `PBWEnvAlg L` over every `[CommRing R]`
   (including `ZMod 1`, `ZMod 2`, `ZMod 4`, and `ℤ`), `∃!` universal property
   (`pbwEnvAlg_universal`), explicit computable `R`-algebra isomorphism
   `universalEnvelopingEquivPBW` with Mathlib's `UniversalEnvelopingAlgebra R L` for any
   finite-rank free Lie algebra `e : L ≃ₗ[R] (Fin d → R)`, unconditional injectivity of
   `UniversalEnvelopingAlgebra.ι R` and `pbwEmbed L`, ordered-monomial linear independence and
   spanning over every `[CommRing R]` (with computable `Module.Basis` constructors `pbwBasis` and
   `universalEnvelopingPBWBasis` whenever `[DecidableEq R]`, since `Finsupp.support` requires
   decidable equality on coefficients, and existential `Module.Basis` over arbitrary
   `[CommRing R]`), filtered `Nat.choose (d + k) k` and graded `Nat.choose (d + k - 1) k` binomial
   free ranks, commutativity of the associated graded algebra, and concrete `3`-D Heisenberg and
   `sl_2(R)` (with universal integral Casimir centrality) realizations.
2. **Universal Odd Alternating Determinant Vanishing and Grassmann–Sylvester–Plücker Quadratic
   Decomposability (`iff`, Grassmann 1844; Sylvester 1851; Plücker 1868; Klein 1870):**
   Universal all-`CommRing` odd-size alternating `A.det = 0`, all-`CommRing` Sylvester–Plücker
   quadratic exchange identity, complete all-field two-way single-swap decomposability equivalence
   (`iff`, including `ZMod 2`), unconditional `GL_k` covariance and projective left-`GL_k(K)`
   `∃!` uniqueness, and Klein's `G(2, 4)` quadric identity and decomposability `iff`.

## Relation to Mathlib and Existing Repository Modules

* `Mathlib.Algebra.Lie.UniversalEnveloping` constructs `UniversalEnvelopingAlgebra` as a
  `RingCon.Quotient` of `TensorAlgebra` with its universal property, without proving the PBW
  ordered-monomial basis theorem, injectivity of `UniversalEnvelopingAlgebra.ι`, or filtered/graded
  ranks. Here `PBWEnvAlg L` is built directly on bounded-degree combinations of ordered monomials
  `PBWMonomial d`, and `universalEnvelopingEquivPBW` furnishes a computable `R`-algebra isomorphism
  `UniversalEnvelopingAlgebra R L ≃ₐ[R] PBWEnvAlg (FreeLieStruct.ofLinearEquiv e)` for any
  finite-rank free `R`-Lie algebra `e : L ≃ₗ[R] (Fin d → R)`, transferring the PBW ordered-monomial
  basis (`universalEnvelopingPBWBasis` under `[DecidableEq R]`, linear independence/spanning and
  existence over every `[CommRing R]`) and injectivity of `UniversalEnvelopingAlgebra.ι R` directly
  onto Mathlib's `UniversalEnvelopingAlgebra R L`.
* `Matrix.det` (`Mathlib.LinearAlgebra.Matrix.Determinant.Basic`) is reused directly for
  `plueckerMinorVec` and `altMatrix_odd_det_eq_zero`; Grassmann–Plücker decomposability is
  formulated directly in computable Plücker minor coordinates `PlueckerIdx n k → R` (distinct from
  `Mathlib.LinearAlgebra.ExteriorAlgebra` and `AlternatingMap`).
* Complements `CslibFrontier/Foundations/LinearAlgebra/Matrix/Pfaffian.lean` (`Matrix.pfaffian_sq`
  for even alternating Pfaffians, sharing its `(hA : Aᵀ = -A) (hdiag : ∀ i, A i i = 0)` interface)
  and `UpperTriangularQuadratic.lean` (`LinearMap.IsAlt` matrix characterization) with zero
  overlapping theorems.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Algebra.PBWAndGrassmannPlucker

open scoped BigOperators Matrix

universe u v

/-! ### 1. Poincaré–Birkhoff–Witt theorem over every commutative ring -/

/-- Characteristic-free Lie algebra structure constants on the free rank-`d` module `Fin d → R`
over an arbitrary commutative ring `R` (requiring `[e_i, e_i] = 0` so valid in `char 2`). -/
structure FreeLieStruct (R : Type u) [CommRing R] (d : ℕ) where
  /-- Structure constant `structConst i j k` giving the `e_k`-coefficient of `[e_i, e_j]`. -/
  structConst : Fin d → Fin d → Fin d → R
  /-- Alternating law `[e_i, e_i] = 0` (essential in characteristic `2`). -/
  alt : ∀ i k : Fin d, structConst i i k = 0
  /-- Skew-symmetry `[e_i, e_j] + [e_j, e_i] = 0`. -/
  skew : ∀ i j k : Fin d, structConst i j k + structConst j i k = 0
  /-- Jacobi identity `[e_i, [e_j, e_k]] + [e_j, [e_k, e_i]] + [e_k, [e_i, e_j]] = 0`. -/
  jacobi : ∀ i j k r : Fin d,
    (∑ m : Fin d, structConst j k m * structConst i m r) +
      (∑ m : Fin d, structConst k i m * structConst j m r) +
      (∑ m : Fin d, structConst i j m * structConst k m r) = 0

/-- Computable bilinear Lie bracket `[u, v]` on `Fin d → R` induced by `L : FreeLieStruct R d`. -/
@[expose] def lieBracketVec {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    (u v : Fin d → R) : Fin d → R :=
  fun k => ∑ i : Fin d, ∑ j : Fin d, u i * v j * L.structConst i j k

/-- Bilinearity, alternating law `[u, u] = 0` (even in `char 2`), skew-symmetry, and Jacobi
identity for `lieBracketVec L` over every commutative ring `R`. -/
theorem lieBracketVec_lie_axioms {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    (r : R) (u v w : Fin d → R) :
    lieBracketVec L (r • u + v) w = r • lieBracketVec L u w + lieBracketVec L v w ∧
      lieBracketVec L u (r • v + w) = r • lieBracketVec L u v + lieBracketVec L u w ∧
      lieBracketVec L u u = 0 ∧
      lieBracketVec L v u = -lieBracketVec L u v ∧
      lieBracketVec L u (lieBracketVec L v w) + lieBracketVec L v (lieBracketVec L w u) +
        lieBracketVec L w (lieBracketVec L u v) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext k
    simp only [lieBracketVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by simp only [mul_assoc]) rfl
  · funext k
    simp only [lieBracketVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by rw [mul_left_comm (u i) r, mul_assoc, mul_assoc]) rfl
  · funext k
    simp only [lieBracketVec, Pi.zero_apply]
    rw [← Fintype.sum_prod_type' (fun i j => u i * u j * L.structConst i j k)]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin d × Fin d))
      (fun p => p.1 = p.2)]
    have hdiag : (∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => p.1 = p.2),
        u p.1 * u p.2 * L.structConst p.1 p.2 k) = 0 :=
      Finset.sum_eq_zero fun p hp => by
        rw [(Finset.mem_filter.mp hp).2, L.alt, mul_zero]
    rw [hdiag, zero_add, ← Finset.sum_filter_add_sum_filter_not _ (fun p : Fin d × Fin d =>
      p.1 < p.2)]
    have hbij : (∑ p ∈ (Finset.univ.filter fun p : Fin d × Fin d => ¬ p.1 = p.2).filter
          (fun p => ¬ p.1 < p.2), u p.1 * u p.2 * L.structConst p.1 p.2 k) =
        ∑ p ∈ (Finset.univ.filter fun p : Fin d × Fin d => ¬ p.1 = p.2).filter
          (fun p => p.1 < p.2), u p.1 * u p.2 * L.structConst p.2 p.1 k := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨Ne.symm hp.1, lt_of_le_of_ne (not_lt.mp hp.2) (Ne.symm hp.1)⟩
      · intro ⟨_, _⟩ _ ⟨_, _⟩ _ h; cases h; rfl
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact ⟨(p.2, p.1), by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨Ne.symm hp.1, not_lt_of_gt hp.2⟩, rfl⟩
      · intro p _; rw [mul_comm (u p.1) (u p.2)]
    rw [hbij, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun p _ => by rw [← mul_add, L.skew, mul_zero]
  · funext k
    simp only [lieBracketVec, Pi.neg_apply, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm (v j) (u i), eq_neg_of_add_eq_zero_right (L.skew i j k), mul_neg]
  · funext r'
    simp only [Pi.add_apply, Pi.zero_apply]
    have hterm (a b c : Fin d → R) :
        lieBracketVec L a (lieBracketVec L b c) r' =
          ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
            a i * b j * c k * (∑ m : Fin d, L.structConst j k m * L.structConst i m r') := by
      dsimp only [lieBracketVec]
      refine Finset.sum_congr rfl fun i _ => ?_
      trans (∑ m : Fin d, ∑ j : Fin d, ∑ k : Fin d,
          a i * b j * c k * (L.structConst j k m * L.structConst i m r'))
      · refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by simp only [mul_assoc]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum ..).symm
    rw [hterm u v w, hterm v w u, hterm w u v]
    have h2 :
        (∑ j : Fin d, ∑ k : Fin d, ∑ i : Fin d,
            v j * w k * u i * (∑ m : Fin d, L.structConst k i m * L.structConst j m r')) =
          ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
            u i * v j * w k * (∑ m : Fin d, L.structConst k i m * L.structConst j m r') := by
      trans (∑ j : Fin d, ∑ i : Fin d, ∑ k : Fin d,
          u i * v j * w k * (∑ m : Fin d, L.structConst k i m * L.structConst j m r'))
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
        rw [mul_comm (v j * w k) (u i), ← mul_assoc]
      · rw [Finset.sum_comm]
    have h3 :
        (∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d,
            w k * u i * v j * (∑ m : Fin d, L.structConst i j m * L.structConst k m r')) =
          ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
            u i * v j * w k * (∑ m : Fin d, L.structConst i j m * L.structConst k m r') := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [mul_comm (w k) (u i), mul_assoc (u i), mul_comm (w k) (v j), ← mul_assoc]
    rw [h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun k _ => by rw [← mul_add, ← mul_add, L.jacobi, mul_zero]

/-- Extract computable `FreeLieStruct R d` structure constants from any Mathlib `LieAlgebra R L`
equipped with a linear equivalence `e : L ≃ₗ[R] (Fin d → R)`. -/
@[expose] def FreeLieStruct.ofLinearEquiv {R : Type u} [CommRing R] {L : Type v}
    [LieRing L] [LieAlgebra R L] {d : ℕ} (e : L ≃ₗ[R] (Fin d → R)) : FreeLieStruct R d where
  structConst i j k :=
    e ⁅e.symm (fun r => if r = i then 1 else 0), e.symm (fun r => if r = j then 1 else 0)⁆ k
  alt i k := by simp
  skew i j k := by
    rw [← Pi.add_apply, ← map_add, ← lie_skew, neg_add_cancel, map_zero, Pi.zero_apply]
  jacobi i j k r := by
    let b : Fin d → L := fun t => e.symm (fun s => if s = t then 1 else 0)
    have hlin : ∀ (x : L), ∑ m : Fin d, e x m • b m = x := fun x => by
      apply e.injective
      rw [map_sum]
      funext s
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, b,
        LinearEquiv.apply_symm_apply]
      rw [Fintype.sum_eq_single s (fun m hm => by simp [Ne.symm hm])]
      simp
    have hterm : ∀ (a c t : Fin d),
        (∑ m : Fin d, (e ⁅b c, b t⁆ m) * (e ⁅b a, b m⁆ r)) = e ⁅b a, ⁅b c, b t⁆⁆ r := by
      intro a c t
      calc (∑ m : Fin d, (e ⁅b c, b t⁆ m) * (e ⁅b a, b m⁆ r))
          = (∑ m : Fin d, e ⁅b a, e ⁅b c, b t⁆ m • b m⁆ r) :=
            Finset.sum_congr rfl fun m _ => by simp [lie_smul]
        _ = e ⁅b a, ∑ m : Fin d, e ⁅b c, b t⁆ m • b m⁆ r := by
            rw [lie_sum, map_sum, Finset.sum_apply]
        _ = e ⁅b a, ⁅b c, b t⁆⁆ r := by rw [hlin]
    change (∑ m : Fin d, e ⁅b j, b k⁆ m * e ⁅b i, b m⁆ r) +
        (∑ m : Fin d, e ⁅b k, b i⁆ m * e ⁅b j, b m⁆ r) +
        (∑ m : Fin d, e ⁅b i, b j⁆ m * e ⁅b k, b m⁆ r) = 0
    rw [hterm i j k, hterm j k i, hterm k i j, ← Pi.add_apply, ← Pi.add_apply, ← map_add, ← map_add,
      lie_jacobi, map_zero, Pi.zero_apply]

/-- `FreeLieStruct.ofLinearEquiv e` reproduces the Lie bracket of `L` under `e`. -/
theorem lieBracketVec_ofLinearEquiv {R : Type u} [CommRing R] {L : Type v}
    [LieRing L] [LieAlgebra R L] {d : ℕ} (e : L ≃ₗ[R] (Fin d → R)) (x y : L) :
    lieBracketVec (FreeLieStruct.ofLinearEquiv e) (e x) (e y) = e ⁅x, y⁆ := by
  let b : Fin d → L := fun t => e.symm (fun s => if s = t then 1 else 0)
  have hlin : ∀ z : L, ∑ i : Fin d, e z i • b i = z := fun z => by
    apply e.injective
    rw [map_sum]
    funext s
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, b,
      LinearEquiv.apply_symm_apply]
    rw [Fintype.sum_eq_single s fun m hm => by simp only [Ne.symm hm, ↓reduceIte, mul_zero],
      ite_eq_left_iff.mpr (fun h => (h rfl).elim), mul_one]
  funext k
  conv_rhs => rw [← hlin x, ← hlin y]
  rw [sum_lie, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lie_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [smul_lie, lie_smul, map_smul, Pi.smul_apply, smul_eq_mul, FreeLieStruct.ofLinearEquiv,
    b, mul_assoc]
  exact mul_left_comm (e x i) (e y j) _

/-- Weakly increasing words in `Fin d`, indexing the canonical Poincaré–Birkhoff–Witt basis. -/
@[expose] def PBWMonomial (d : ℕ) : Type :=
  {w : List (Fin d) // w.Pairwise (· ≤ ·)}

/-- Computable `DecidableEq` on `PBWMonomial d`. -/
instance instDecidableEqPBWMonomial (d : ℕ) : DecidableEq (PBWMonomial d) :=
  fun u v => decidable_of_iff (u.val = v.val) Subtype.ext_iff.symm

/-- Homogeneous degree-`k` PBW monomials (weakly increasing words of length `k`). -/
@[expose] def PBWMonomialDeg (d k : ℕ) : Type :=
  {w : PBWMonomial d // w.val.length = k}

/-- Filtered degree-`≤ k` PBW monomials (weakly increasing words of length at most `k`). -/
@[expose] def PBWMonomialLe (d k : ℕ) : Type :=
  {w : PBWMonomial d // w.val.length ≤ k}

/-! #### Type-safe accessors for `PBWMonomial`, `PBWMonomialDeg`, and `PBWMonomialLe` -/

private def pbwList {d : ℕ} (w : PBWMonomial d) : List (Fin d) := w.val
private theorem pbwPairwise {d : ℕ} (w : PBWMonomial d) : (pbwList w).Pairwise (· ≤ ·) := w.property
private def pbwMkMon {d : ℕ} (l : List (Fin d)) (hl : l.Pairwise (· ≤ ·)) : PBWMonomial d := ⟨l, hl⟩

private theorem pbwList_mkMon {d : ℕ} (l : List (Fin d)) (hl : l.Pairwise (· ≤ ·)) :
    pbwList (pbwMkMon l hl) = l := rfl

private theorem pbwMon_ext {d : ℕ} {u v : PBWMonomial d} (h : pbwList u = pbwList v) : u = v :=
  Subtype.ext h

private def pbwLeMon {d k : ℕ} (w : PBWMonomialLe d k) : PBWMonomial d := w.val
private theorem pbwLeProp {d k : ℕ} (w : PBWMonomialLe d k) : (pbwList (pbwLeMon w)).length ≤ k :=
  w.property
private def pbwMkLe {d k : ℕ} (w : PBWMonomial d) (hw : (pbwList w).length ≤ k) :
    PBWMonomialLe d k := ⟨w, hw⟩

private theorem pbwLeMon_mkLe {d k : ℕ} (w : PBWMonomial d) (hw : (pbwList w).length ≤ k) :
    pbwLeMon (pbwMkLe w hw) = w := rfl

private theorem pbwLe_ext {d k : ℕ} {u v : PBWMonomialLe d k} (h : pbwLeMon u = pbwLeMon v) :
    u = v :=
  Subtype.ext h

private instance instDecidableEqPBWMonomialLe (d k : ℕ) : DecidableEq (PBWMonomialLe d k) :=
  fun u v => decidable_of_iff (pbwLeMon u = pbwLeMon v) ⟨pbwLe_ext, congrArg pbwLeMon⟩

private def pbwDegMon {d k : ℕ} (w : PBWMonomialDeg d k) : PBWMonomial d := w.val
private theorem pbwDegProp {d k : ℕ} (w : PBWMonomialDeg d k) :
    (pbwList (pbwDegMon w)).length = k :=
  w.property
private def pbwMkDeg {d k : ℕ} (w : PBWMonomial d) (hw : (pbwList w).length = k) :
    PBWMonomialDeg d k := ⟨w, hw⟩

private def pbwNilMon (d : ℕ) : PBWMonomial d :=
  pbwMkMon [] List.Pairwise.nil

/-- Singleton degree-`1` PBW monomial `[i]`. -/
@[expose] def pbwSingleMon {d : ℕ} (i : Fin d) : PBWMonomial d :=
  ⟨[i], List.pairwise_singleton _ i⟩

private def pbwMonomialDegEquivFun (d k : ℕ) :
    PBWMonomialDeg d k ≃ {v : Fin k → Fin d // Monotone v} where
  toFun w :=
    ⟨fun i => (pbwList (pbwDegMon w)).get (i.cast (pbwDegProp w).symm), fun i j hij => by
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact List.pairwise_iff_get.mp (pbwPairwise (pbwDegMon w))
          (i.cast (pbwDegProp w).symm) (j.cast (pbwDegProp w).symm) hlt⟩
  invFun v :=
    pbwMkDeg
      (pbwMkMon (List.ofFn v.val) (List.pairwise_iff_get.mpr fun i j hij => by
        simp only [List.get_eq_getElem, List.getElem_ofFn]
        exact v.property (Nat.le_of_lt hij)))
      List.length_ofFn
  left_inv w := by
    apply Subtype.ext
    apply pbwMon_ext
    change List.ofFn (fun i : Fin k => (pbwList (pbwDegMon w)).get (i.cast (pbwDegProp w).symm)) =
      pbwList (pbwDegMon w)
    refine List.ext_get (by simp [pbwDegProp w]) fun n h1 h2 => ?_
    simp [List.getElem_ofFn]
  right_inv v := by
    apply Subtype.ext
    funext i
    change (List.ofFn v.val).get (i.cast _) = v.val i
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    exact congrArg v.val (Fin.ext rfl)

private instance instDecidableMonotoneFin (d k : ℕ) :
    DecidablePred (fun v : Fin k → Fin d => Monotone v) :=
  fun v => decidable_of_iff (∀ i j : Fin k, i ≤ j → v i ≤ v j) Iff.rfl

/-- Computable `Fintype` structure on `PBWMonomialDeg d k`. -/
@[no_expose] instance instFintypePBWMonomialDeg (d k : ℕ) : Fintype (PBWMonomialDeg d k) :=
  Fintype.ofEquiv {v : Fin k → Fin d // Monotone v} (pbwMonomialDegEquivFun d k).symm

private def pbwMonomialLeEquivSigma (d k : ℕ) :
    PBWMonomialLe d k ≃ Σ j : Fin (k + 1), PBWMonomialDeg d j.val where
  toFun w := ⟨⟨(pbwList (pbwLeMon w)).length, Nat.lt_succ_of_le (pbwLeProp w)⟩,
    pbwMkDeg (pbwLeMon w) rfl⟩
  invFun p := pbwMkLe (pbwDegMon p.snd) (by
    have h1 := p.fst.isLt; have h2 := pbwDegProp p.snd; omega)
  left_inv w := pbwLe_ext rfl
  right_inv p := by
    rcases p with ⟨⟨j, hj⟩, ⟨w, hw⟩⟩
    dsimp only at hw
    subst hw
    rfl

/-- Computable `Fintype` structure on `PBWMonomialLe d k`. -/
@[no_expose] instance instFintypePBWMonomialLe (d k : ℕ) : Fintype (PBWMonomialLe d k) :=
  Fintype.ofEquiv (Σ j : Fin (k + 1), PBWMonomialDeg d j.val) (pbwMonomialLeEquivSigma d k).symm

/-! #### Binomial cardinalities of `PBWMonomialDeg` and `PBWMonomialLe` -/

private def pbwMonomialDegEquivSym (d k : ℕ) : PBWMonomialDeg d k ≃ Sym (Fin d) k where
  toFun w := ⟨Multiset.ofList (pbwList (pbwDegMon w)), by simpa using pbwDegProp w⟩
  invFun s :=
    pbwMkDeg (pbwMkMon (s.val.sort (· ≤ ·)) (Multiset.pairwise_sort s.val (· ≤ ·)))
      ((Multiset.length_sort (· ≤ ·)).trans s.property)
  left_inv w :=
    Subtype.ext (pbwMon_ext
      ((List.mergeSort_perm (pbwList (pbwDegMon w)) (· ≤ ·)).eq_of_pairwise'
        (Multiset.pairwise_sort (Multiset.ofList (pbwList (pbwDegMon w))) (· ≤ ·))
        (pbwPairwise (pbwDegMon w))))
  right_inv s := Subtype.ext (Multiset.sort_eq s.val (· ≤ ·))

/-- Graded binomial cardinality `|PBWMonomialDeg d k| = Nat.choose (d + k - 1) k` for all `d, k`. -/
theorem card_pbwMonomialDeg (d k : ℕ) :
    Fintype.card (PBWMonomialDeg d k) = Nat.choose (d + k - 1) k := by
  classical
  rw [Fintype.card_congr (pbwMonomialDegEquivSym d k), Sym.card_sym_eq_choose, Fintype.card_fin]

/-- Filtered binomial cardinality `|PBWMonomialLe d k| = Nat.choose (d + k) k` for all `d, k`. -/
theorem card_pbwMonomialLe (d k : ℕ) :
    Fintype.card (PBWMonomialLe d k) = Nat.choose (d + k) k := by
  classical
  rw [Fintype.card_congr (pbwMonomialLeEquivSigma d k), Fintype.card_sigma]
  calc ∑ j : Fin (k + 1), Fintype.card (PBWMonomialDeg d j.val)
      = ∑ j : Fin (k + 1), Nat.multichoose d j.val :=
        Finset.sum_congr rfl fun j _ => by
          rw [Fintype.card_congr (pbwMonomialDegEquivSym d j.val),
            Sym.card_sym_eq_multichoose, Fintype.card_fin]
    _ = ∑ i ∈ Finset.range (k + 1), Nat.multichoose d i :=
        Fin.sum_univ_eq_sum_range (Nat.multichoose d) (k + 1)
    _ = (k + d).choose d := Nat.sum_range_multichoose k d
    _ = (d + k).choose k := by
        rw [add_comm k d, Nat.choose_symm_of_eq_add (add_comm d k)]

/-! #### Computable carrier `PBWEnvAlg L` and `R`-module structure -/

private abbrev RawPBW (R : Type u) (d : ℕ) : Type u :=
  Σ N : ℕ, (PBWMonomialLe d N → R)

private def rawCoeff {R : Type u} [Zero R] {d : ℕ} (x : RawPBW R d) (w : PBWMonomial d) : R :=
  if h : (pbwList w).length ≤ x.fst then x.snd (pbwMkLe w h) else 0

private def pbwSetoid (R : Type u) [Zero R] (d : ℕ) : Setoid (RawPBW R d) :=
  Setoid.ker (rawCoeff (R := R) (d := d))

/-- Computable universal enveloping `R`-algebra `U(L)` of `L : FreeLieStruct R d` over an arbitrary
`[CommRing R]` (`0` `[DecidableEq R]`, `0` `noncomputable`), carried by bounded-degree `R`-linear
combinations of `PBWMonomial d` under Humphreys's ordered-monomial multiplication. -/
def PBWEnvAlg {R : Type u} [CommRing R] {d : ℕ} (_L : FreeLieStruct R d) : Type u :=
  Quotient (pbwSetoid R d)

private def pbwMk {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    (N : ℕ) (f : PBWMonomialLe d N → R) : PBWEnvAlg L :=
  Quotient.mk (pbwSetoid R d) ⟨N, f⟩

private def pbwCoeffFun {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    (w : PBWMonomial d) (a : PBWEnvAlg L) : R :=
  Quotient.liftOn a (fun x => rawCoeff x w) (fun _ _ h => congrFun h w)

private theorem pbwCoeffFun_mk {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    (N : ℕ) (f : PBWMonomialLe d N → R) (w : PBWMonomial d) :
    pbwCoeffFun L w (pbwMk L N f) = if h : (pbwList w).length ≤ N then f (pbwMkLe w h) else 0 :=
  rfl

private theorem pbwEnvAlg_ext {R : Type u} [CommRing R] {d : ℕ} {L : FreeLieStruct R d}
    {a b : PBWEnvAlg L} (h : ∀ w : PBWMonomial d, pbwCoeffFun L w a = pbwCoeffFun L w b) :
    a = b := by
  induction a using Quotient.inductionOn with
  | h x =>
    induction b using Quotient.inductionOn with
    | h y =>
      exact Quotient.sound (funext h)

private def pbwZero {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d) : PBWEnvAlg L :=
  pbwMk L 0 (fun _ => 0)

private def pbwAdd {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d) :
    PBWEnvAlg L → PBWEnvAlg L → PBWEnvAlg L :=
  Quotient.lift₂
    (fun x y => pbwMk L (max x.fst y.fst)
      (fun w => rawCoeff x (pbwLeMon w) + rawCoeff y (pbwLeMon w)))
    (fun x₁ y₁ x₂ y₂ hx hy => pbwEnvAlg_ext fun w => by
      have hside (x y : RawPBW R d) :
          pbwCoeffFun L w (pbwMk L (max x.fst y.fst)
            (fun u => rawCoeff x (pbwLeMon u) + rawCoeff y (pbwLeMon u))) =
            rawCoeff x w + rawCoeff y w := by
        rw [pbwCoeffFun_mk]
        split_ifs with h
        · rfl
        · have hx0 : rawCoeff x w = 0 := by
            dsimp only [rawCoeff]; exact dite_eq_right_iff.mpr fun h' => absurd h' (by omega)
          have hy0 : rawCoeff y w = 0 := by
            dsimp only [rawCoeff]; exact dite_eq_right_iff.mpr fun h' => absurd h' (by omega)
          rw [hx0, hy0, add_zero]
      rw [hside x₁ y₁, hside x₂ y₂, congrFun hx w, congrFun hy w])

private theorem pbwCoeffFun_add {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    (a b : PBWEnvAlg L) (w : PBWMonomial d) :
    pbwCoeffFun L w (pbwAdd L a b) = pbwCoeffFun L w a + pbwCoeffFun L w b := by
  induction a using Quotient.inductionOn with
  | h x =>
    induction b using Quotient.inductionOn with
    | h y =>
      change (if h : (pbwList w).length ≤ max x.fst y.fst then
          rawCoeff x w + rawCoeff y w else 0) = rawCoeff x w + rawCoeff y w
      split_ifs with h
      · rfl
      · have hx : rawCoeff x w = 0 := by
          dsimp only [rawCoeff]; exact dite_eq_right_iff.mpr fun h' => absurd h' (by omega)
        have hy : rawCoeff y w = 0 := by
          dsimp only [rawCoeff]; exact dite_eq_right_iff.mpr fun h' => absurd h' (by omega)
        rw [hx, hy, add_zero]

private def pbwNeg {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d) :
    PBWEnvAlg L → PBWEnvAlg L :=
  Quotient.lift
    (fun x => pbwMk L x.fst (fun w => -x.snd w))
    (fun x₁ x₂ h => pbwEnvAlg_ext fun w => by
      have hside (x : RawPBW R d) :
          pbwCoeffFun L w (pbwMk L x.fst (fun u => -x.snd u)) = -rawCoeff x w := by
        rw [pbwCoeffFun_mk]; dsimp only [rawCoeff]; split_ifs <;> simp
      rw [hside x₁, hside x₂, congrFun h w])

private theorem pbwCoeffFun_neg {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    (a : PBWEnvAlg L) (w : PBWMonomial d) :
    pbwCoeffFun L w (pbwNeg L a) = -pbwCoeffFun L w a := by
  induction a using Quotient.inductionOn with
  | h x =>
    change (if h : (pbwList w).length ≤ x.fst then -x.snd (pbwMkLe w h) else 0) = -rawCoeff x w
    dsimp only [rawCoeff]
    split_ifs <;> simp

private def pbwSMul {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    (r : R) : PBWEnvAlg L → PBWEnvAlg L :=
  Quotient.lift
    (fun x => pbwMk L x.fst (fun w => r * x.snd w))
    (fun x₁ x₂ h => pbwEnvAlg_ext fun w => by
      have hside (x : RawPBW R d) :
          pbwCoeffFun L w (pbwMk L x.fst (fun u => r * x.snd u)) = r * rawCoeff x w := by
        rw [pbwCoeffFun_mk]; dsimp only [rawCoeff]; split_ifs <;> simp
      rw [hside x₁, hside x₂, congrFun h w])

private theorem pbwCoeffFun_smul {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    (r : R) (a : PBWEnvAlg L) (w : PBWMonomial d) :
    pbwCoeffFun L w (pbwSMul L r a) = r * pbwCoeffFun L w a := by
  induction a using Quotient.inductionOn with
  | h x =>
    change (if h : (pbwList w).length ≤ x.fst then r * x.snd (pbwMkLe w h) else 0) =
      r * rawCoeff x w
    dsimp only [rawCoeff]
    split_ifs <;> simp

private theorem pbwCoeffFun_zero {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    (w : PBWMonomial d) :
    pbwCoeffFun L w (pbwZero L) = 0 := by
  change (if h : (pbwList w).length ≤ 0 then (0 : R) else 0) = 0
  split_ifs <;> rfl

@[implicit_reducible]
private def pbwAddCommGroup {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d) :
    AddCommGroup (PBWEnvAlg L) where
  zero := pbwZero L
  add := pbwAdd L
  neg := pbwNeg L
  nsmul n a := pbwSMul L (n : R) a
  zsmul n a := pbwSMul L (n : R) a
  add_assoc a b c := pbwEnvAlg_ext fun w => by
    change pbwCoeffFun L w (pbwAdd L (pbwAdd L a b) c) = pbwCoeffFun L w (pbwAdd L a (pbwAdd L b c))
    simp only [pbwCoeffFun_add, add_assoc]
  zero_add a := pbwEnvAlg_ext fun w => by
    change pbwCoeffFun L w (pbwAdd L (pbwZero L) a) = pbwCoeffFun L w a
    simp only [pbwCoeffFun_add, pbwCoeffFun_zero, zero_add]
  add_zero a := pbwEnvAlg_ext fun w => by
    change pbwCoeffFun L w (pbwAdd L a (pbwZero L)) = pbwCoeffFun L w a
    simp only [pbwCoeffFun_add, pbwCoeffFun_zero, add_zero]
  nsmul_zero a := pbwEnvAlg_ext fun w => by
    change pbwCoeffFun L w (pbwSMul L ((0 : ℕ) : R) a) = pbwCoeffFun L w (pbwZero L)
    simp only [pbwCoeffFun_smul, pbwCoeffFun_zero, Nat.cast_zero, zero_mul]
  nsmul_succ n a := pbwEnvAlg_ext fun w => by
    change pbwCoeffFun L w (pbwSMul L ((n + 1 : ℕ) : R) a) =
      pbwCoeffFun L w (pbwAdd L (pbwSMul L (n : R) a) a)
    simp only [pbwCoeffFun_smul, pbwCoeffFun_add, Nat.cast_succ, add_mul, one_mul]
  zsmul_zero' a := pbwEnvAlg_ext fun w => by
    change pbwCoeffFun L w (pbwSMul L ((0 : ℤ) : R) a) = pbwCoeffFun L w (pbwZero L)
    simp only [pbwCoeffFun_smul, pbwCoeffFun_zero, Int.cast_zero, zero_mul]
  zsmul_succ' n a := pbwEnvAlg_ext fun w => by
    change pbwCoeffFun L w (pbwSMul L (((n.succ : ℕ) : ℤ) : R) a) =
      pbwCoeffFun L w (pbwAdd L (pbwSMul L ((n : ℤ) : R) a) a)
    simp only [pbwCoeffFun_smul, pbwCoeffFun_add, Nat.cast_succ, Int.cast_add, Int.cast_one,
      Int.cast_natCast, add_mul, one_mul]
  zsmul_neg' n a := pbwEnvAlg_ext fun w => by
    change pbwCoeffFun L w (pbwSMul L ((Int.negSucc n : ℤ) : R) a) =
      pbwCoeffFun L w (pbwNeg L (pbwSMul L (((n.succ : ℕ) : ℤ) : R) a))
    simp only [pbwCoeffFun_smul, pbwCoeffFun_neg, Int.cast_negSucc, Nat.cast_succ, Int.cast_add,
      Int.cast_one, Int.cast_natCast, neg_mul]
  neg_add_cancel a := pbwEnvAlg_ext fun w => by
    change pbwCoeffFun L w (pbwAdd L (pbwNeg L a) a) = pbwCoeffFun L w (pbwZero L)
    simp only [pbwCoeffFun_add, pbwCoeffFun_neg, pbwCoeffFun_zero, neg_add_cancel]
  add_comm a b := pbwEnvAlg_ext fun w => by
    change pbwCoeffFun L w (pbwAdd L a b) = pbwCoeffFun L w (pbwAdd L b a)
    simp only [pbwCoeffFun_add, add_comm]

@[implicit_reducible]
private def pbwModule {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d) :
    @Module R (PBWEnvAlg L) _ (pbwAddCommGroup L).toAddCommMonoid :=
  letI : AddCommGroup (PBWEnvAlg L) := pbwAddCommGroup L
  { smul := pbwSMul L
    one_smul := fun a => pbwEnvAlg_ext fun w => by
      change pbwCoeffFun L w (pbwSMul L 1 a) = pbwCoeffFun L w a
      simp only [pbwCoeffFun_smul, one_mul]
    mul_smul := fun r s a => pbwEnvAlg_ext fun w => by
      change pbwCoeffFun L w (pbwSMul L (r * s) a) = pbwCoeffFun L w (pbwSMul L r (pbwSMul L s a))
      simp only [pbwCoeffFun_smul, mul_assoc]
    smul_zero := fun r => pbwEnvAlg_ext fun w => by
      change pbwCoeffFun L w (pbwSMul L r (pbwZero L)) = pbwCoeffFun L w (pbwZero L)
      simp only [pbwCoeffFun_smul, pbwCoeffFun_zero, mul_zero]
    smul_add := fun r a b => pbwEnvAlg_ext fun w => by
      change pbwCoeffFun L w (pbwSMul L r (pbwAdd L a b)) =
        pbwCoeffFun L w (pbwAdd L (pbwSMul L r a) (pbwSMul L r b))
      simp only [pbwCoeffFun_smul, pbwCoeffFun_add, mul_add]
    add_smul := fun r s a => pbwEnvAlg_ext fun w => by
      change pbwCoeffFun L w (pbwSMul L (r + s) a) =
        pbwCoeffFun L w (pbwAdd L (pbwSMul L r a) (pbwSMul L s a))
      simp only [pbwCoeffFun_smul, pbwCoeffFun_add, add_mul]
    zero_smul := fun a => pbwEnvAlg_ext fun w => by
      change pbwCoeffFun L w (pbwSMul L 0 a) = pbwCoeffFun L w (pbwZero L)
      simp only [pbwCoeffFun_smul, pbwCoeffFun_zero, zero_mul] }

/-! #### Humphreys's computable ordered-monomial action `rhoMon` and `rhoGen` -/

private def pbwOne {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d) : PBWEnvAlg L :=
  pbwMk L 0 (fun _ => 1)

/-- Canonical ordered-monomial basis vector `e_{i₁} ⋯ e_{i_k} ∈ PBWEnvAlg L` for
`w : PBWMonomial d`. -/
def pbwMonomialElem {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    (w : PBWMonomial d) : PBWEnvAlg L :=
  pbwMk L (pbwList w).length (fun u => if pbwLeMon u = w then 1 else 0)

private theorem pbwCoeffFun_monomialElem {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    (w w' : PBWMonomial d) :
    pbwCoeffFun L w' (pbwMonomialElem L w) = if w = w' then 1 else 0 := by
  change (if h : (pbwList w').length ≤ (pbwList w).length then if w' = w then 1 else 0 else 0) =
    if w = w' then 1 else 0
  by_cases heq : w = w'
  · subst heq; simp
  · have hne : w' ≠ w := Ne.symm heq
    simp only [heq, hne, ↓reduceIte]
    split_ifs <;> rfl

private theorem pbwMonomialLe_sum_eq_single {α : Type v} [AddCommMonoid α] {d N : ℕ}
    (a : PBWMonomialLe d N) (f : PBWMonomialLe d N → α)
    (h : ∀ b : PBWMonomialLe d N, pbwLeMon b ≠ pbwLeMon a → f b = 0) :
    ∑ b : PBWMonomialLe d N, f b = f a :=
  Fintype.sum_eq_single a fun b hb => h b fun heq => hb (pbwLe_ext heq)

private theorem pbwSum_le_congr {α : Type v} [AddCommMonoid α] {d M N : ℕ} (hMN : M ≤ N)
    (f : PBWMonomialLe d M → α) (g : PBWMonomialLe d N → α)
    (hagree : ∀ w : PBWMonomialLe d M, f w = g (pbwMkLe (pbwLeMon w) (le_trans (pbwLeProp w) hMN)))
    (hzero : ∀ w : PBWMonomialLe d N, ¬ ((pbwList (pbwLeMon w)).length ≤ M) → g w = 0) :
    (∑ w : PBWMonomialLe d M, f w) = ∑ w : PBWMonomialLe d N, g w := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter
    fun w : PBWMonomialLe d N => (pbwList (pbwLeMon w)).length ≤ M))]
  · refine Finset.sum_bij
      (fun w _ => pbwMkLe (pbwLeMon w) (le_trans (pbwLeProp w) hMN)) ?_ ?_ ?_ ?_
    · intro w _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, pbwLeProp w⟩
    · intro w₁ _ w₂ _ heq
      have h := congrArg pbwLeMon heq
      rw [pbwLeMon_mkLe, pbwLeMon_mkLe] at h
      exact pbwLe_ext h
    · intro w hw
      have hwl : (pbwList (pbwLeMon w)).length ≤ M := (Finset.mem_filter.mp hw).right
      exact ⟨pbwMkLe (pbwLeMon w) hwl, Finset.mem_univ _, pbwLe_ext rfl⟩
    · intro w _; exact hagree w
  · intro w _ hnw
    exact hzero w fun h => hnw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

private def rawBasisVec {R : Type u} [CommRing R] {d : ℕ} (N : ℕ) (w : PBWMonomial d) :
    PBWMonomialLe d N → R :=
  fun u => if pbwLeMon u = w then 1 else 0

private def rawCast {R : Type u} [Zero R] {d : ℕ} {M N : ℕ} (_h : M ≤ N)
    (f : PBWMonomialLe d M → R) : PBWMonomialLe d N → R :=
  fun u => if hu : (pbwList (pbwLeMon u)).length ≤ M then f (pbwMkLe (pbwLeMon u) hu) else 0

private theorem pbwAllLe_cons_of_le {d : ℕ} {x y : Fin d} {v : List (Fin d)}
    (hxy : x ≤ y) (hyv : (y :: v).Pairwise (· ≤ ·)) :
    ∀ a ∈ y :: v, x ≤ a := fun _ ha =>
  (List.mem_cons.mp ha).elim (fun h => h ▸ hxy)
    (fun hav => le_trans hxy ((List.pairwise_cons.mp hyv).left _ hav))

private def rhoMon {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d) :
    (k : ℕ) → Fin d → PBWMonomialLe d k → (PBWMonomialLe d (k + 1) → R)
  | 0, x, _ => rawBasisVec 1 (pbwSingleMon x)
  | k + 1, x, u =>
    match hval : pbwList (pbwLeMon u) with
    | [] => rawBasisVec (k + 2) (pbwSingleMon x)
    | y :: v =>
      have hul : (y :: v).Pairwise (· ≤ ·) := hval ▸ pbwPairwise (pbwLeMon u)
      have hv_pair : v.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hul).right
      have hv_len : (pbwList (pbwMkMon v hv_pair)).length ≤ k := by
        have hu := pbwLeProp u
        rw [hval, List.length_cons] at hu
        rw [pbwList_mkMon]
        omega
      if hxy : x ≤ y then
        have hxyv : (x :: y :: v).Pairwise (· ≤ ·) :=
          List.pairwise_cons.mpr ⟨pbwAllLe_cons_of_le hxy hul, hul⟩
        rawBasisVec (k + 2) (pbwMkMon (x :: y :: v) hxyv)
      else
        let t : PBWMonomialLe d (k + 1) → R := rhoMon L k x (pbwMkLe (pbwMkMon v hv_pair) hv_len)
        fun z =>
          (∑ w : PBWMonomialLe d (k + 1),
            if hw : (pbwList (pbwLeMon w)).length ≤ k then
              t w * rawCast (Nat.le_succ (k + 1)) (rhoMon L k y (pbwMkLe (pbwLeMon w) hw)) z
            else if hhead : ∀ a ∈ pbwList (pbwLeMon w), y ≤ a then
              t w * rawBasisVec (k + 2)
                (pbwMkMon (y :: pbwList (pbwLeMon w))
                  (List.pairwise_cons.mpr ⟨hhead, pbwPairwise (pbwLeMon w)⟩)) z
            else 0) +
          ∑ m : Fin d, L.structConst x y m *
            rawCast (Nat.le_succ (k + 1)) (rhoMon L k m (pbwMkLe (pbwMkMon v hv_pair) hv_len)) z

private theorem rawCast_apply_mkLe {R : Type u} [Zero R] {d M N : ℕ} (h : M ≤ N)
    (f : PBWMonomialLe d M → R) (z : PBWMonomial d) (hz : (pbwList z).length ≤ N) :
    rawCast h f (pbwMkLe z hz) = rawCoeff ⟨M, f⟩ z :=
  rfl

private theorem rawCoeff_rawBasisVec {R : Type u} [CommRing R] {d : ℕ} (N : ℕ)
    (w : PBWMonomial d) (hw : (pbwList w).length ≤ N) (z : PBWMonomial d) :
    rawCoeff ⟨N, rawBasisVec (R := R) N w⟩ z = if z = w then 1 else 0 := by
  dsimp only [rawCoeff, rawBasisVec]
  by_cases hzw : z = w
  · subst hzw; simp only [hw, ↓reduceDIte, pbwLeMon_mkLe, ↓reduceIte]
  · by_cases hz : (pbwList z).length ≤ N
    · simp only [hz, ↓reduceDIte, pbwLeMon_mkLe, hzw, ↓reduceIte]
    · simp only [hz, ↓reduceDIte, hzw, ↓reduceIte]

private theorem rhoMon_succ_le {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    (k : ℕ) (x y : Fin d) (v : List (Fin d)) (hul : (y :: v).Pairwise (· ≤ ·))
    (hulen : (pbwList (pbwMkMon (y :: v) hul)).length ≤ k + 1) (hxy : x ≤ y)
    (hxyv : (x :: y :: v).Pairwise (· ≤ ·)) :
    rhoMon L (k + 1) x (pbwMkLe (pbwMkMon (y :: v) hul) hulen) =
      rawBasisVec (k + 2) (pbwMkMon (x :: y :: v) hxyv) := by
  dsimp only [rhoMon, pbwLeMon, pbwMkLe, pbwList, pbwMkMon]
  simp only [hxy, ↓reduceDIte]

private theorem rhoMon_succ_gt {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    (k : ℕ) (x y : Fin d) (v : List (Fin d)) (hul : (y :: v).Pairwise (· ≤ ·))
    (hulen : (pbwList (pbwMkMon (y :: v) hul)).length ≤ k + 1) (hxy : ¬ x ≤ y)
    (z : PBWMonomialLe d (k + 2)) :
    let hv_pair : v.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hul).right
    let hv_len : (pbwList (pbwMkMon v hv_pair)).length ≤ k := by
      rw [pbwList_mkMon] at hulen ⊢; rw [List.length_cons] at hulen; omega
    let t : PBWMonomialLe d (k + 1) → R := rhoMon L k x (pbwMkLe (pbwMkMon v hv_pair) hv_len)
    rhoMon L (k + 1) x (pbwMkLe (pbwMkMon (y :: v) hul) hulen) z =
      (∑ w : PBWMonomialLe d (k + 1),
        if hw : (pbwList (pbwLeMon w)).length ≤ k then
          t w * rawCast (Nat.le_succ (k + 1)) (rhoMon L k y (pbwMkLe (pbwLeMon w) hw)) z
        else if hhead : ∀ a ∈ pbwList (pbwLeMon w), y ≤ a then
          t w * rawBasisVec (k + 2)
            (pbwMkMon (y :: pbwList (pbwLeMon w))
              (List.pairwise_cons.mpr ⟨hhead, pbwPairwise (pbwLeMon w)⟩)) z
        else 0) +
      ∑ m : Fin d, L.structConst x y m *
        rawCast (Nat.le_succ (k + 1)) (rhoMon L k m (pbwMkLe (pbwMkMon v hv_pair) hv_len)) z := by
  dsimp only [rhoMon, pbwLeMon, pbwMkLe, pbwList, pbwMkMon]
  simp only [hxy, ↓reduceDIte]

private theorem rhoMon_support {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d) :
    ∀ (k : ℕ) (x : Fin d) (u : PBWMonomialLe d k) (z : PBWMonomialLe d (k + 1)),
      rhoMon L k x u z ≠ 0 →
        (pbwList (pbwLeMon z)).length ≤ (pbwList (pbwLeMon u)).length + 1 ∧
          ((pbwList (pbwLeMon z)).length = (pbwList (pbwLeMon u)).length + 1 →
            ∀ a ∈ pbwList (pbwLeMon z), a = x ∨ a ∈ pbwList (pbwLeMon u)) := by
  have hbv {N : ℕ} {w : PBWMonomial d} {z : PBWMonomialLe d N}
      (h : rawBasisVec (R := R) N w z ≠ 0) : pbwLeMon z = w := by
    by_contra hne
    exact h (by simp only [rawBasisVec, hne, ↓reduceIte])
  have hrc {M N : ℕ} {hMN : M ≤ N} {f : PBWMonomialLe d M → R} {z : PBWMonomialLe d N}
      (h : rawCast hMN f z ≠ 0) :
      ∃ hz : (pbwList (pbwLeMon z)).length ≤ M, f (pbwMkLe (pbwLeMon z) hz) ≠ 0 := by
    dsimp only [rawCast] at h
    split_ifs at h with hz
    · exact ⟨hz, h⟩
    · exact absurd rfl h
  intro k
  induction k with
  | zero =>
    intro x u z hz
    rw [hbv hz]
    exact ⟨by simp only [pbwSingleMon, pbwList, List.length_singleton]; omega,
      fun _ _ ha => Or.inl (List.mem_singleton.mp ha)⟩
  | succ k ih =>
    intro x u z hz
    rcases u with ⟨⟨ul, hul⟩, hulen⟩
    cases ul with
    | nil =>
      rw [hbv hz]
      exact ⟨Nat.le_add_left 1 _, fun _ _ ha => Or.inl (List.mem_singleton.mp ha)⟩
    | cons y v =>
      have hv_pair : v.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hul).right
      have hulen' : (pbwList (pbwMkMon (y :: v) hul)).length ≤ k + 1 := hulen
      have hv_len : (pbwList (pbwMkMon v hv_pair)).length ≤ k := by
        rw [pbwList_mkMon] at hulen' ⊢; rw [List.length_cons] at hulen'; omega
      let u1 : PBWMonomialLe d k := pbwMkLe (pbwMkMon v hv_pair) hv_len
      change rhoMon L (k + 1) x (pbwMkLe (pbwMkMon (y :: v) hul) hulen') z ≠ 0 at hz
      change (pbwList (pbwLeMon z)).length ≤ (y :: v).length + 1 ∧
        ((pbwList (pbwLeMon z)).length = (y :: v).length + 1 →
          ∀ a ∈ pbwList (pbwLeMon z), a = x ∨ a ∈ y :: v)
      by_cases hxy : x ≤ y
      · have hxyv : (x :: y :: v).Pairwise (· ≤ ·) :=
          List.pairwise_cons.mpr ⟨pbwAllLe_cons_of_le hxy hul, hul⟩
        rw [rhoMon_succ_le L k x y v hul hulen' hxy hxyv] at hz
        rw [hbv hz]
        exact ⟨le_rfl, fun _ _ ha => (List.mem_cons.mp ha).imp_right id⟩
      · rw [rhoMon_succ_gt L k x y v hul hulen' hxy z] at hz
        have hne :
            (∃ w : PBWMonomialLe d (k + 1),
              (if hw : (pbwList (pbwLeMon w)).length ≤ k then
                rhoMon L k x u1 w *
                  rawCast (Nat.le_succ (k + 1)) (rhoMon L k y (pbwMkLe (pbwLeMon w) hw)) z
              else if hhead : ∀ a ∈ pbwList (pbwLeMon w), y ≤ a then
                rhoMon L k x u1 w *
                  rawBasisVec (k + 2)
                    (pbwMkMon (y :: pbwList (pbwLeMon w))
                      (List.pairwise_cons.mpr ⟨hhead, pbwPairwise (pbwLeMon w)⟩)) z
              else 0) ≠ 0) ∨
            (∃ m : Fin d,
              L.structConst x y m *
                rawCast (Nat.le_succ (k + 1)) (rhoMon L k m u1) z ≠ 0) := by
          by_contra hnone
          push Not at hnone
          exact hz (by rw [Finset.sum_eq_zero fun w _ => hnone.1 w,
            Finset.sum_eq_zero fun m _ => hnone.2 m, add_zero])
        rcases hne with ⟨w, hwne⟩ | ⟨m, hmne⟩
        · split_ifs at hwne with hw hhead
          · obtain ⟨hzle, hrz⟩ := hrc (right_ne_zero_of_mul hwne)
            obtain ⟨hw_len, hw_mem⟩ := ih x u1 w (left_ne_zero_of_mul hwne)
            obtain ⟨hz_len, hz_mem⟩ :=
              ih y (pbwMkLe (pbwLeMon w) hw) (pbwMkLe (pbwLeMon z) hzle) hrz
            rw [pbwLeMon_mkLe, pbwList_mkMon] at hw_len hw_mem
            rw [pbwLeMon_mkLe, pbwLeMon_mkLe] at hz_len hz_mem
            refine ⟨by rw [List.length_cons]; omega, fun hzeq a ha => ?_⟩
            rw [List.length_cons] at hzeq
            rcases hz_mem (by omega) a ha with rfl | haw
            · exact Or.inr List.mem_cons_self
            · exact (hw_mem (by omega) a haw).imp_right (List.mem_cons_of_mem y)
          · obtain ⟨hw_len, hw_mem⟩ := ih x u1 w (left_ne_zero_of_mul hwne)
            rw [pbwLeMon_mkLe, pbwList_mkMon] at hw_len hw_mem
            rw [hbv (right_ne_zero_of_mul hwne), pbwList_mkMon]
            refine ⟨by simp only [List.length_cons]; omega, fun hlen a ha => ?_⟩
            rw [List.length_cons, List.length_cons] at hlen
            rcases List.mem_cons.mp ha with rfl | haw
            · exact Or.inr List.mem_cons_self
            · exact (hw_mem (by omega) a haw).imp_right (List.mem_cons_of_mem y)
          · exact absurd rfl hwne
        · obtain ⟨hzle, hrm⟩ := hrc (right_ne_zero_of_mul hmne)
          obtain ⟨hz_len, _⟩ := ih m u1 (pbwMkLe (pbwLeMon z) hzle) hrm
          rw [pbwLeMon_mkLe, pbwLeMon_mkLe, pbwList_mkMon] at hz_len
          exact ⟨by rw [List.length_cons]; omega,
            fun hzeq => by rw [List.length_cons] at hzeq; omega⟩

private theorem rhoMon_support_all_le {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    {k : ℕ} {x y : Fin d} {v : List (Fin d)} (hxy : y < x) (hyv : ∀ a ∈ v, y ≤ a)
    (hv_pair : v.Pairwise (· ≤ ·)) (hv_len : (pbwList (pbwMkMon v hv_pair)).length ≤ k)
    (u : PBWMonomialLe d (k + 1))
    (hu_ne : rhoMon L k x (pbwMkLe (pbwMkMon v hv_pair) hv_len) u ≠ 0)
    (hu_gt : v.length < (pbwList (pbwLeMon u)).length) :
    ∀ a ∈ pbwList (pbwLeMon u), y ≤ a := by
  obtain ⟨hu_len, hu_mem⟩ := rhoMon_support L k x (pbwMkLe (pbwMkMon v hv_pair) hv_len) u hu_ne
  rw [pbwLeMon_mkLe, pbwList_mkMon] at hu_len hu_mem
  intro a ha
  exact (hu_mem (by omega) a ha).elim (fun h => h ▸ le_of_lt hxy) (hyv a)

private theorem rhoMon_cast {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d) :
    ∀ (k : ℕ) (x : Fin d) (u : PBWMonomialLe d k) (z : PBWMonomial d),
      rawCoeff ⟨k + 1, rhoMon L k x u⟩ z =
        rawCoeff ⟨k + 2, rhoMon L (k + 1) x
          (pbwMkLe (pbwLeMon u) (Nat.le_succ_of_le (pbwLeProp u)))⟩ z := by
  intro k
  induction k with
  | zero =>
    intro x u z
    have hnil : pbwList (pbwLeMon u) = [] :=
      List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (pbwLeProp u))
    rcases u with ⟨⟨ul, hul⟩, hulen⟩
    dsimp only [pbwLeMon, pbwList] at hnil
    subst hnil
    change rawCoeff ⟨1, rawBasisVec 1 (pbwSingleMon x)⟩ z =
      rawCoeff ⟨2, rawBasisVec 2 (pbwSingleMon x)⟩ z
    rw [rawCoeff_rawBasisVec 1 (pbwSingleMon x) le_rfl,
      rawCoeff_rawBasisVec 2 (pbwSingleMon x) (Nat.le_succ 1)]
  | succ k ih =>
    intro x u z
    rcases u with ⟨⟨ul, hul⟩, hulen⟩
    cases ul with
    | nil =>
      change rawCoeff ⟨k + 2, rawBasisVec (k + 2) (pbwSingleMon x)⟩ z =
        rawCoeff ⟨k + 3, rawBasisVec (k + 3) (pbwSingleMon x)⟩ z
      have h1 : (pbwList (pbwSingleMon x)).length ≤ k + 2 := Nat.le_add_left 1 (k + 1)
      rw [rawCoeff_rawBasisVec (k + 2) _ h1, rawCoeff_rawBasisVec (k + 3) _ (Nat.le_succ_of_le h1)]
    | cons y v =>
      have hv_pair : v.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hul).right
      have hy_le : ∀ a ∈ v, y ≤ a := (List.pairwise_cons.mp hul).left
      have hulen' : (pbwList (pbwMkMon (y :: v) hul)).length ≤ k + 1 := hulen
      have hv_len : (pbwList (pbwMkMon v hv_pair)).length ≤ k := by
        rw [pbwList_mkMon] at hulen' ⊢; rw [List.length_cons] at hulen'; omega
      have hv_len' : v.length ≤ k := by rwa [pbwList_mkMon] at hv_len
      let u1 : PBWMonomialLe d k := pbwMkLe (pbwMkMon v hv_pair) hv_len
      let u2 : PBWMonomialLe d (k + 1) := pbwMkLe (pbwMkMon v hv_pair) (Nat.le_succ_of_le hv_len)
      change rawCoeff ⟨k + 2, rhoMon L (k + 1) x (pbwMkLe (pbwMkMon (y :: v) hul) hulen')⟩ z =
        rawCoeff ⟨k + 3,
          rhoMon L (k + 2) x (pbwMkLe (pbwMkMon (y :: v) hul) (Nat.le_succ_of_le hulen'))⟩ z
      by_cases hxy : x ≤ y
      · have hxyv : (x :: y :: v).Pairwise (· ≤ ·) :=
          List.pairwise_cons.mpr ⟨pbwAllLe_cons_of_le hxy hul, hul⟩
        have hlen2 : (pbwList (pbwMkMon (x :: y :: v) hxyv)).length ≤ k + 2 := by
          rw [pbwList_mkMon, List.length_cons, List.length_cons]; omega
        rw [rhoMon_succ_le L k x y v hul hulen' hxy hxyv,
          rhoMon_succ_le L (k + 1) x y v hul (Nat.le_succ_of_le hulen') hxy hxyv,
          rawCoeff_rawBasisVec (k + 2) _ hlen2,
          rawCoeff_rawBasisVec (k + 3) _ (Nat.le_succ_of_le hlen2)]
      · have hxy_lt : y < x := lt_of_not_ge hxy
        by_cases hz_le : (pbwList z).length ≤ k + 2
        · have hz_le3 : (pbwList z).length ≤ k + 3 := Nat.le_succ_of_le hz_le
          dsimp only [rawCoeff]; simp only [hz_le, hz_le3, ↓reduceDIte]
          rw [rhoMon_succ_gt L k x y v hul hulen' hxy (pbwMkLe z hz_le),
            rhoMon_succ_gt L (k + 1) x y v hul (Nat.le_succ_of_le hulen') hxy (pbwMkLe z hz_le3)]
          refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun m _ => congrArg
            (L.structConst x y m * ·) (by
              rw [rawCast_apply_mkLe, rawCast_apply_mkLe]; exact ih m u1 z))
          refine pbwSum_le_congr (Nat.le_succ (k + 1)) _ _ (fun w => ?_) (fun w hw => ?_)
          · have hw1 : (pbwList (pbwLeMon w)).length ≤ k + 1 := pbwLeProp w
            have ht : rhoMon L k x u1 w =
                rhoMon L (k + 1) x u2 (pbwMkLe (pbwLeMon w) (Nat.le_succ_of_le hw1)) := by
              have h := ih x u1 (pbwLeMon w)
              dsimp only [rawCoeff] at h; simp only [hw1, Nat.le_succ_of_le hw1, ↓reduceDIte] at h
              exact h
            change _ = (if hw : (pbwList (pbwLeMon w)).length ≤ k + 1 then
                rhoMon L (k + 1) x u2 (pbwMkLe (pbwLeMon w) (Nat.le_succ_of_le hw1)) *
                  rawCast (Nat.le_succ (k + 2))
                    (rhoMon L (k + 1) y (pbwMkLe (pbwLeMon w) hw)) (pbwMkLe z hz_le3)
              else if hhead : ∀ a ∈ pbwList (pbwLeMon w), y ≤ a then _ else 0)
            simp only [hw1, ↓reduceDIte, ← ht]
            by_cases hwk : (pbwList (pbwLeMon w)).length ≤ k
            · simp only [hwk, ↓reduceDIte]
              refine congrArg (rhoMon L k x u1 w * ·) ?_
              rw [rawCast_apply_mkLe, rawCast_apply_mkLe]; exact ih y (pbwMkLe (pbwLeMon w) hwk) z
            · simp only [hwk, ↓reduceDIte]
              by_cases htw0 : rhoMon L k x u1 w = 0
              · dsimp only [u1] at htw0 ⊢; split_ifs <;> simp only [htw0, zero_mul]
              · have hhead := rhoMon_support_all_le L hxy_lt hy_le hv_pair hv_len w htw0 (by omega)
                rw [dite_eq_left_of_eq_true (eq_true hhead)]
                refine congrArg (rhoMon L k x u1 w * ·) ?_
                rw [rawCast_apply_mkLe]; dsimp only [rawCoeff]; simp only [hz_le, ↓reduceDIte]
                rcases w with ⟨⟨wl, hwl⟩, hwlen⟩
                cases wl with
                | nil => exact absurd (Nat.zero_le k) hwk
                | cons a tl =>
                  exact congrFun (rhoMon_succ_le L k y a tl hwl hwlen (hhead a List.mem_cons_self)
                    (List.pairwise_cons.mpr ⟨hhead, hwl⟩)).symm (pbwMkLe z hz_le)
          · simp only [hw, ↓reduceDIte]
            have hts : rhoMon L (k + 1) x u2 w = 0 := by
              by_contra hne
              have hlen := (rhoMon_support L (k + 1) x u2 w hne).left
              rw [pbwLeMon_mkLe, pbwList_mkMon] at hlen; omega
            dsimp only [u2] at hts
            split_ifs
            · simp only [hts, zero_mul]
            · rfl
        · dsimp only [rawCoeff]; simp only [hz_le, ↓reduceDIte]
          split_ifs with hz3
          · symm; by_contra hne
            have hlen := (rhoMon_support L (k + 2) x
              (pbwMkLe (pbwMkMon (y :: v) hul) (Nat.le_succ_of_le hulen'))
              (pbwMkLe z hz3) hne).left
            rw [pbwLeMon_mkLe, pbwLeMon_mkLe, pbwList_mkMon, List.length_cons] at hlen; omega
          · rfl

private theorem rhoMon_cast_le {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    {M N : ℕ} (hMN : M ≤ N) (x : Fin d) (u : PBWMonomialLe d M) (z : PBWMonomial d) :
    rawCoeff ⟨M + 1, rhoMon L M x u⟩ z =
      rawCoeff ⟨N + 1, rhoMon L N x (pbwMkLe (pbwLeMon u) (le_trans (pbwLeProp u) hMN))⟩ z := by
  induction hMN with
  | refl => rfl
  | @step m h ih =>
    rw [ih, rhoMon_cast L m x (pbwMkLe (pbwLeMon u) (le_trans (pbwLeProp u) h)) z]
    rfl

private theorem rhoGen_raw_coeff {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    (x : Fin d) (r : RawPBW R d) {M : ℕ} (hrM : r.fst ≤ M) (z : PBWMonomial d) :
    pbwCoeffFun L z (pbwMk L (r.fst + 1) fun z' =>
        ∑ u : PBWMonomialLe d r.fst, r.snd u * rhoMon L r.fst x u z') =
      ∑ u : PBWMonomialLe d M,
        rawCoeff r (pbwLeMon u) * rawCoeff ⟨M + 1, rhoMon L M x u⟩ z := by
  trans (∑ u : PBWMonomialLe d r.fst, r.snd u * rawCoeff ⟨r.fst + 1, rhoMon L r.fst x u⟩ z)
  · rw [pbwCoeffFun_mk]
    split_ifs with hz
    · refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [rawCoeff]; simp only [hz, ↓reduceDIte]
    · symm
      refine Finset.sum_eq_zero fun u _ => ?_
      dsimp only [rawCoeff]; simp only [hz, ↓reduceDIte, mul_zero]
  · refine pbwSum_le_congr hrM _ _ ?_ ?_
    · intro u
      rw [rhoMon_cast_le L hrM x u z]
      dsimp only [rawCoeff]
      rw [pbwLeMon_mkLe]
      have hu : (pbwList (pbwLeMon u)).length ≤ r.fst := pbwLeProp u
      simp only [hu, ↓reduceDIte]
      rfl
    · intro u hu
      dsimp only [rawCoeff]
      simp only [hu, ↓reduceDIte, zero_mul]

private def rhoGen {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d) (x : Fin d)
    (a : PBWEnvAlg L) : PBWEnvAlg L :=
  Quotient.liftOn a
    (fun r => pbwMk L (r.fst + 1) fun z =>
      ∑ u : PBWMonomialLe d r.fst, r.snd u * rhoMon L r.fst x u z)
    (fun r₁ r₂ hr => pbwEnvAlg_ext fun z => by
      rw [rhoGen_raw_coeff L x r₁ (le_max_left r₁.fst r₂.fst) z,
        rhoGen_raw_coeff L x r₂ (le_max_right r₁.fst r₂.fst) z]
      refine Finset.sum_congr rfl fun u _ => by rw [congrFun hr (pbwLeMon u)])

private theorem rhoGen_add {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    (x : Fin d) (a b : PBWEnvAlg L) :
    rhoGen L x (pbwAdd L a b) = pbwAdd L (rhoGen L x a) (rhoGen L x b) := by
  induction a using Quotient.inductionOn with
  | h r₁ =>
    induction b using Quotient.inductionOn with
    | h r₂ =>
      apply pbwEnvAlg_ext; intro z
      rw [pbwCoeffFun_add]
      let M := max r₁.fst r₂.fst
      change pbwCoeffFun L z (pbwMk L (M + 1) _) =
        pbwCoeffFun L z (pbwMk L (r₁.fst + 1) _) + pbwCoeffFun L z (pbwMk L (r₂.fst + 1) _)
      rw [rhoGen_raw_coeff L x r₁ (le_max_left _ _) z,
        rhoGen_raw_coeff L x r₂ (le_max_right _ _) z, pbwCoeffFun_mk, ← Finset.sum_add_distrib]
      split_ifs with hz
      · refine Finset.sum_congr rfl fun u _ => ?_
        have h1 : rawCoeff ⟨M + 1, rhoMon L M x u⟩ z = rhoMon L M x u (pbwMkLe z hz) := by
          dsimp only [rawCoeff]; simp only [hz, ↓reduceDIte]
        rw [h1, add_mul]
      · symm
        refine Finset.sum_eq_zero fun u _ => ?_
        have h1 : rawCoeff ⟨M + 1, rhoMon L M x u⟩ z = 0 := by
          dsimp only [rawCoeff]; simp only [hz, ↓reduceDIte]
        rw [h1, mul_zero, mul_zero, add_zero]

private theorem rhoGen_smul {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    (x : Fin d) (c : R) (a : PBWEnvAlg L) :
    rhoGen L x (pbwSMul L c a) = pbwSMul L c (rhoGen L x a) := by
  induction a using Quotient.inductionOn with
  | h r =>
    apply pbwEnvAlg_ext; intro z
    rw [pbwCoeffFun_smul]
    change pbwCoeffFun L z (pbwMk L (r.fst + 1) _) = c * pbwCoeffFun L z (pbwMk L (r.fst + 1) _)
    rw [pbwCoeffFun_mk, pbwCoeffFun_mk]
    split_ifs with hz
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by ring
    · simp

private theorem rhoGen_monomialElem {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    (x : Fin d) (w : PBWMonomial d) :
    rhoGen L x (pbwMonomialElem L w) =
      pbwMk L ((pbwList w).length + 1) (rhoMon L (pbwList w).length x (pbwMkLe w le_rfl)) := by
  apply pbwEnvAlg_ext; intro z
  change pbwCoeffFun L z (pbwMk L ((pbwList w).length + 1) _) = _
  rw [pbwCoeffFun_mk, pbwCoeffFun_mk]
  split_ifs with hz
  · rw [pbwMonomialLe_sum_eq_single (pbwMkLe w le_rfl)]
    · dsimp only; rw [pbwLeMon_mkLe]; simp only [↓reduceIte, one_mul]
    · intro u hu; dsimp only; rw [pbwLeMon_mkLe] at hu; simp only [hu, ↓reduceIte, zero_mul]
  · rfl

section PBWInternal

private local instance instPBWAddCommGroupInternal {R : Type u} [CommRing R] {d : ℕ}
    (L : FreeLieStruct R d) : AddCommGroup (PBWEnvAlg L) :=
  pbwAddCommGroup L

private local instance instPBWModuleInternal {R : Type u} [CommRing R] {d : ℕ}
    (L : FreeLieStruct R d) : Module R (PBWEnvAlg L) :=
  pbwModule L

private theorem pbwCoeffFun_sum {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    {ι : Type} (s : Finset ι) (g : ι → PBWEnvAlg L) (z : PBWMonomial d) :
    pbwCoeffFun L z (∑ i ∈ s, g i) = ∑ i ∈ s, pbwCoeffFun L z (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact pbwCoeffFun_zero L z
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (pbwCoeffFun_add L _ _ z).trans (congrArg (pbwCoeffFun L z (g a) + ·) ih)

private theorem pbwEnvAlg_eq_sum_monomial {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    (N : ℕ) (f : PBWMonomialLe d N → R) :
    pbwMk L N f = ∑ w : PBWMonomialLe d N, f w • pbwMonomialElem L (pbwLeMon w) := by
  apply pbwEnvAlg_ext; intro z
  rw [pbwCoeffFun_mk, pbwCoeffFun_sum]
  have hterm : ∀ w : PBWMonomialLe d N,
      pbwCoeffFun L z (f w • pbwMonomialElem L (pbwLeMon w)) =
        if pbwLeMon w = z then f w else 0 := by
    intro w
    change pbwCoeffFun L z (pbwSMul L (f w) (pbwMonomialElem L (pbwLeMon w))) = _
    rw [pbwCoeffFun_smul, pbwCoeffFun_monomialElem]
    split_ifs <;> simp only [mul_one, mul_zero]
  simp_rw [hterm]
  split_ifs with hz
  · rw [pbwMonomialLe_sum_eq_single (pbwMkLe z hz)]
    · rw [pbwLeMon_mkLe]; simp only [↓reduceIte]
    · intro w hw; rw [pbwLeMon_mkLe] at hw; simp only [hw, ↓reduceIte]
  · refine (Finset.sum_eq_zero fun w _ => ?_).symm
    have hne : pbwLeMon w ≠ z := fun h => hz (h ▸ pbwLeProp w)
    simp only [hne, ↓reduceIte]

private def rhoGenLin {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d) (x : Fin d) :
    PBWEnvAlg L →ₗ[R] PBWEnvAlg L where
  toFun := rhoGen L x
  map_add' := rhoGen_add L x
  map_smul' := rhoGen_smul L x

private theorem rhoGen_nil {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d) (x : Fin d) :
    rhoGen L x (pbwMonomialElem L (pbwNilMon d)) = pbwMonomialElem L (pbwSingleMon x) := by
  rw [rhoGen_monomialElem]
  apply pbwEnvAlg_ext; intro z
  change rawCoeff ⟨1, rhoMon L 0 x (pbwMkLe (pbwNilMon d) le_rfl)⟩ z =
    pbwCoeffFun L z (pbwMonomialElem L (pbwSingleMon x))
  rw [pbwCoeffFun_monomialElem]
  dsimp only [rhoMon]
  rw [rawCoeff_rawBasisVec 1 _ le_rfl]
  by_cases hz : z = pbwSingleMon x
  · subst hz; simp only [↓reduceIte]
  · simp only [hz, Ne.symm hz, ↓reduceIte]

private theorem rhoGen_cons_le {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    (x y : Fin d) (v : List (Fin d)) (hxy : x ≤ y)
    (hyv : (y :: v).Pairwise (· ≤ ·)) (hxyv : (x :: y :: v).Pairwise (· ≤ ·)) :
    rhoGen L x (pbwMonomialElem L (pbwMkMon (y :: v) hyv)) =
      pbwMonomialElem L (pbwMkMon (x :: y :: v) hxyv) := by
  rw [rhoGen_monomialElem]
  apply pbwEnvAlg_ext; intro z
  have hlen : (pbwList (pbwMkMon (y :: v) hyv)).length ≤ v.length + 1 := by
    rw [pbwList_mkMon, List.length_cons]
  have hrm := rhoMon_succ_le L v.length x y v hyv hlen hxy hxyv
  change rawCoeff ⟨v.length + 2, rhoMon L (v.length + 1) x
      (pbwMkLe (pbwMkMon (y :: v) hyv) hlen)⟩ z =
    pbwCoeffFun L z (pbwMonomialElem L (pbwMkMon (x :: y :: v) hxyv))
  rw [hrm, pbwCoeffFun_monomialElem,
    rawCoeff_rawBasisVec (v.length + 2) _
      (by rw [pbwList_mkMon, List.length_cons, List.length_cons])]
  by_cases hz : z = pbwMkMon (x :: y :: v) hxyv
  · subst hz; simp only [↓reduceIte]
  · simp only [hz, Ne.symm hz, ↓reduceIte]

private theorem rhoGen_monomialElem_of_le {R : Type u} [CommRing R] {d : ℕ}
    (L : FreeLieStruct R d) (x : Fin d) (w : PBWMonomial d) (hxw : ∀ a ∈ pbwList w, x ≤ a) :
    rhoGen L x (pbwMonomialElem L w) =
      pbwMonomialElem L
        (pbwMkMon (x :: pbwList w) (List.pairwise_cons.mpr ⟨hxw, pbwPairwise w⟩)) := by
  rcases w with ⟨wl, hwl⟩
  cases wl with
  | nil => exact rhoGen_nil L x
  | cons y rest => exact rhoGen_cons_le L x y rest (hxw y List.mem_cons_self) hwl _

private theorem rhoGen_monomialElem_eq_sum {R : Type u} [CommRing R] {d : ℕ}
    (L : FreeLieStruct R d) (x : Fin d) (v : PBWMonomial d) :
    rhoGen L x (pbwMonomialElem L v) =
      ∑ u : PBWMonomialLe d ((pbwList v).length + 1),
        rhoMon L (pbwList v).length x (pbwMkLe v le_rfl) u •
          pbwMonomialElem L (pbwLeMon u) := by
  rw [rhoGen_monomialElem]
  exact pbwEnvAlg_eq_sum_monomial L _ _

private theorem rhoGen_rhoGen_monomialElem {R : Type u} [CommRing R] {d : ℕ}
    (L : FreeLieStruct R d) (y x : Fin d) (v : PBWMonomial d) :
    rhoGen L y (rhoGen L x (pbwMonomialElem L v)) =
      ∑ u : PBWMonomialLe d ((pbwList v).length + 1),
        rhoMon L (pbwList v).length x (pbwMkLe v le_rfl) u •
          rhoGen L y (pbwMonomialElem L (pbwLeMon u)) := by
  change rhoGenLin L y (rhoGen L x (pbwMonomialElem L v)) = _
  rw [rhoGen_monomialElem_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun u _ => map_smul (rhoGenLin L y) _ _

private theorem rhoGen_cons_gt {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    (x y : Fin d) (v : List (Fin d)) (hxy : y < x)
    (hyv : (y :: v).Pairwise (· ≤ ·)) :
    let hv : PBWMonomial d := pbwMkMon v (List.pairwise_cons.mp hyv).right
    rhoGen L x (pbwMonomialElem L (pbwMkMon (y :: v) hyv)) =
      rhoGen L y (rhoGen L x (pbwMonomialElem L hv)) +
        ∑ m : Fin d, L.structConst x y m • rhoGen L m (pbwMonomialElem L hv) := by
  have hv_pair : v.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hyv).right
  have hy_le : ∀ a ∈ v, y ≤ a := (List.pairwise_cons.mp hyv).left
  let hv : PBWMonomial d := pbwMkMon v hv_pair
  have hv_le : (pbwList hv).length ≤ v.length := by rw [pbwList_mkMon]
  let t : PBWMonomialLe d (v.length + 1) → R := rhoMon L v.length x (pbwMkLe hv hv_le)
  have hryrx :
      rhoGen L y (rhoGen L x (pbwMonomialElem L hv)) =
        ∑ w : PBWMonomialLe d (v.length + 1),
          t w • rhoGen L y (pbwMonomialElem L (pbwLeMon w)) :=
    rhoGen_rhoGen_monomialElem L y x hv
  apply pbwEnvAlg_ext; intro z
  change pbwCoeffFun L z (rhoGen L x (pbwMonomialElem L (pbwMkMon (y :: v) hyv))) =
    pbwCoeffFun L z (pbwAdd L (rhoGen L y (rhoGen L x (pbwMonomialElem L hv)))
      (∑ m : Fin d, L.structConst x y m • rhoGen L m (pbwMonomialElem L hv)))
  rw [pbwCoeffFun_add, hryrx, pbwCoeffFun_sum, pbwCoeffFun_sum, rhoGen_monomialElem, pbwCoeffFun_mk]
  have hnxy : ¬ (x ≤ y) := not_le_of_gt hxy
  by_cases hz : (pbwList z).length ≤ v.length + 2
  · have hz' : (pbwList z).length ≤ (pbwList (pbwMkMon (y :: v) hyv)).length + 1 := by
      rw [pbwList_mkMon, List.length_cons]; omega
    simp only [hz', ↓reduceDIte]
    have hylen : (pbwList (pbwMkMon (y :: v) hyv)).length ≤ v.length + 1 := by
      rw [pbwList_mkMon, List.length_cons]
    change rhoMon L (v.length + 1) x (pbwMkLe (pbwMkMon (y :: v) hyv) hylen) (pbwMkLe z hz) = _
    rw [rhoMon_succ_gt L v.length x y v hyv hylen hnxy (pbwMkLe z hz)]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun w _ => ?_)
      (Finset.sum_congr rfl fun m _ => ?_)
    · change _ = pbwCoeffFun L z (pbwSMul L (t w) (rhoGen L y (pbwMonomialElem L (pbwLeMon w))))
      rw [pbwCoeffFun_smul]
      by_cases hwk : (pbwList (pbwLeMon w)).length ≤ v.length
      · simp only [hwk, ↓reduceDIte]
        refine congrArg (t w * ·) ?_
        rw [rhoGen_monomialElem, rawCast_apply_mkLe]
        exact (rhoMon_cast_le L hwk y (pbwMkLe (pbwLeMon w) le_rfl) z).symm
      · simp only [hwk, ↓reduceDIte]
        by_cases htw0 : t w = 0
        · change (if hhead : ∀ a ∈ pbwList (pbwLeMon w), y ≤ a then
              t w * rawBasisVec (v.length + 2)
                (pbwMkMon (y :: pbwList (pbwLeMon w))
                  (List.pairwise_cons.mpr ⟨hhead, pbwPairwise (pbwLeMon w)⟩)) (pbwMkLe z hz)
            else 0) = t w * pbwCoeffFun L z (rhoGen L y (pbwMonomialElem L (pbwLeMon w)))
          split_ifs <;> simp only [htw0, zero_mul]
        · have hhead := rhoMon_support_all_le L hxy hy_le hv_pair hv_le w htw0 (by omega)
          rw [dite_eq_left_of_eq_true (eq_true hhead)]
          refine congrArg (t w * ·) ?_
          rw [rhoGen_monomialElem_of_le L y (pbwLeMon w) hhead, pbwCoeffFun_monomialElem]
          dsimp only [rawBasisVec]
          rw [pbwLeMon_mkLe]
          by_cases hzeq : z = pbwMkMon (y :: pbwList (pbwLeMon w))
              (List.pairwise_cons.mpr ⟨hhead, pbwPairwise (pbwLeMon w)⟩)
          · subst hzeq; simp only [↓reduceIte]
          · simp only [hzeq, Ne.symm hzeq, ↓reduceIte]
    · change _ = pbwCoeffFun L z (pbwSMul L (L.structConst x y m)
        (rhoGen L m (pbwMonomialElem L hv)))
      rw [pbwCoeffFun_smul, rhoGen_monomialElem]
      rfl
  · have hz' : ¬ ((pbwList z).length ≤ (pbwList (pbwMkMon (y :: v) hyv)).length + 1) := by
      rw [pbwList_mkMon, List.length_cons]; omega
    simp only [hz', ↓reduceDIte]
    symm
    rw [Finset.sum_eq_zero fun w _ => by
        change pbwCoeffFun L z (pbwSMul L (t w) (rhoGen L y (pbwMonomialElem L (pbwLeMon w)))) = 0
        rw [pbwCoeffFun_smul, rhoGen_monomialElem, pbwCoeffFun_mk]
        have hlen : ¬ ((pbwList z).length ≤ (pbwList (pbwLeMon w)).length + 1) := by
          have := pbwLeProp w; omega
        simp only [hlen, ↓reduceDIte, mul_zero],
      Finset.sum_eq_zero fun m _ => by
        change pbwCoeffFun L z (pbwSMul L (L.structConst x y m)
          (rhoGen L m (pbwMonomialElem L hv))) = 0
        rw [pbwCoeffFun_smul, rhoGen_monomialElem, pbwCoeffFun_mk]
        have hlen : ¬ ((pbwList z).length ≤ (pbwList hv).length + 1) := by
          rw [pbwList_mkMon]; omega
        simp only [hlen, ↓reduceDIte, mul_zero],
      add_zero]

/-! #### Commutator theorem `[rhoGen x, rhoGen y] = ∑ m, c_{x,y,m} • rhoGen m` -/

private theorem pbwMon_ind_le_or_gt {d : ℕ} (P : Fin d → PBWMonomial d → Prop)
    (hle : ∀ (x : Fin d) (w : PBWMonomial d), (∀ a ∈ pbwList w, x ≤ a) → P x w)
    (hgt : ∀ (n : ℕ) (x y : Fin d) (v : List (Fin d)) (hwl : (y :: v).Pairwise (· ≤ ·)),
      v.length ≤ n → y < x →
      (∀ (u : PBWMonomial d), (pbwList u).length ≤ n → ∀ a : Fin d, P a u) →
      P x (pbwMkMon (y :: v) hwl)) :
    ∀ (n : ℕ) (w : PBWMonomial d), (pbwList w).length ≤ n → ∀ x : Fin d, P x w := by
  intro n
  induction n with
  | zero =>
    intro w hw x
    have hnil : pbwList w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hw)
    exact hle x w fun a ha => by rw [hnil] at ha; exact (List.not_mem_nil ha).elim
  | succ n ih =>
    intro w hw x
    by_cases hwn : (pbwList w).length ≤ n
    · exact ih w hwn x
    · rcases w with ⟨wl, hwl⟩
      cases wl with
      | nil => exact absurd (Nat.zero_le n) hwn
      | cons y v =>
        have hv_len : v.length ≤ n := by simp only [pbwList, List.length_cons] at hw; omega
        by_cases hxy : x ≤ y
        · exact hle x (pbwMkMon (y :: v) hwl) (pbwAllLe_cons_of_le hxy hwl)
        · exact hgt n x y v hwl hv_len (lt_of_not_ge hxy) ih

private theorem rhoGen_comm_monomial {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d) :
    ∀ (n : ℕ) (w : PBWMonomial d), (pbwList w).length ≤ n →
      ∀ (x y : Fin d),
        rhoGen L x (rhoGen L y (pbwMonomialElem L w)) -
          rhoGen L y (rhoGen L x (pbwMonomialElem L w)) =
          ∑ m : Fin d, L.structConst x y m • rhoGen L m (pbwMonomialElem L w) := by
  have hof_gt (w : PBWMonomial d)
      (hgt : ∀ x y : Fin d, y < x →
        rhoGen L x (rhoGen L y (pbwMonomialElem L w)) -
          rhoGen L y (rhoGen L x (pbwMonomialElem L w)) =
          ∑ m : Fin d, L.structConst x y m • rhoGen L m (pbwMonomialElem L w))
      (x y : Fin d) :
      rhoGen L x (rhoGen L y (pbwMonomialElem L w)) -
        rhoGen L y (rhoGen L x (pbwMonomialElem L w)) =
        ∑ m : Fin d, L.structConst x y m • rhoGen L m (pbwMonomialElem L w) := by
    rcases lt_trichotomy y x with hlt | rfl | hlt
    · exact hgt x y hlt
    · rw [sub_self]
      exact (Finset.sum_eq_zero fun m _ => by rw [L.alt, zero_smul]).symm
    · have h := hgt y x hlt
      rw [← neg_sub, h, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← neg_smul, eq_neg_of_add_eq_zero_left (L.skew x y m)]
  have hgt_le (y : Fin d) (w : PBWMonomial d) (hyle : ∀ a ∈ pbwList w, y ≤ a)
      (x : Fin d) (hlt : y < x) :
      rhoGen L x (rhoGen L y (pbwMonomialElem L w)) -
        rhoGen L y (rhoGen L x (pbwMonomialElem L w)) =
        ∑ m : Fin d, L.structConst x y m • rhoGen L m (pbwMonomialElem L w) := by
    rw [rhoGen_monomialElem_of_le L y w hyle, rhoGen_cons_gt L x y (pbwList w) hlt _]
    have hw' : pbwMkMon (pbwList w) (List.pairwise_cons.mp
        (List.pairwise_cons.mpr ⟨hyle, pbwPairwise w⟩)).right = w := pbwMon_ext rfl
    rw [hw', add_sub_cancel_left]
  have hmain := pbwMon_ind_le_or_gt
    (fun y w => ∀ x : Fin d, y < x →
      rhoGen L x (rhoGen L y (pbwMonomialElem L w)) -
        rhoGen L y (rhoGen L x (pbwMonomialElem L w)) =
        ∑ m : Fin d, L.structConst x y m • rhoGen L m (pbwMonomialElem L w))
    hgt_le
    (fun n y z v hwl hv_len hzy ih_gt x hxy => by
      have ih : ∀ (u : PBWMonomial d), (pbwList u).length ≤ n → ∀ a b : Fin d,
          rhoGen L a (rhoGen L b (pbwMonomialElem L u)) -
            rhoGen L b (rhoGen L a (pbwMonomialElem L u)) =
            ∑ m : Fin d, L.structConst a b m • rhoGen L m (pbwMonomialElem L u) :=
        fun u hu => hof_gt u fun a b hba => ih_gt u hu b a hba
      have hv_pair : v.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hwl).right
      have hz_le : ∀ a ∈ v, z ≤ a := (List.pairwise_cons.mp hwl).left
      let hv : PBWMonomial d := pbwMkMon v hv_pair
      have hzx : z < x := lt_trans hzy hxy
      have hcomm_on_rb (a b : Fin d) (hza : z < a) (hzb : z < b) :
          rhoGen L a (rhoGen L z (rhoGen L b (pbwMonomialElem L hv))) -
            rhoGen L z (rhoGen L a (rhoGen L b (pbwMonomialElem L hv))) =
            ∑ m : Fin d, L.structConst a z m • rhoGen L m (rhoGen L b (pbwMonomialElem L hv)) := by
        let t : PBWMonomialLe d (v.length + 1) → R := rhoMon L v.length b (pbwMkLe hv le_rfl)
        have hlin (f : PBWEnvAlg L →ₗ[R] PBWEnvAlg L) :
            f (rhoGen L b (pbwMonomialElem L hv)) =
              ∑ u : PBWMonomialLe d (v.length + 1), t u • f (pbwMonomialElem L (pbwLeMon u)) := by
          rw [rhoGen_monomialElem_eq_sum L b hv, map_sum]
          exact Finset.sum_congr rfl fun u _ => LinearMap.map_smul f (t u) _
        have hcomp_apply (i j : Fin d) (c : PBWEnvAlg L) :
            rhoGen L i (rhoGen L j c) = ((rhoGenLin L i).comp (rhoGenLin L j)) c := rfl
        have hrg (i : Fin d) (c : PBWEnvAlg L) : rhoGen L i c = rhoGenLin L i c := rfl
        rw [hcomp_apply a z, hcomp_apply z a, hlin ((rhoGenLin L a).comp (rhoGenLin L z)),
          hlin ((rhoGenLin L z).comp (rhoGenLin L a))]
        have hrhs_rb :
            (∑ m : Fin d, L.structConst a z m • rhoGen L m (rhoGen L b (pbwMonomialElem L hv))) =
              ∑ u : PBWMonomialLe d (v.length + 1), ∑ m : Fin d,
                L.structConst a z m • (t u • rhoGen L m (pbwMonomialElem L (pbwLeMon u))) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [hrg m, hlin (rhoGenLin L m), Finset.smul_sum]
          rfl
        rw [hrhs_rb, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases htu : t u = 0
        · rw [htu, zero_smul, zero_smul, sub_self]
          exact (Finset.sum_eq_zero fun _ _ => by rw [zero_smul, smul_zero]).symm
        · rw [← smul_sub]
          have hterm :
              rhoGen L a (rhoGen L z (pbwMonomialElem L (pbwLeMon u))) -
                rhoGen L z (rhoGen L a (pbwMonomialElem L (pbwLeMon u))) =
                ∑ m : Fin d, L.structConst a z m • rhoGen L m (pbwMonomialElem L (pbwLeMon u)) := by
            by_cases hu_le : (pbwList (pbwLeMon u)).length ≤ n
            · exact ih (pbwLeMon u) hu_le a z
            · exact hgt_le z (pbwLeMon u)
                (rhoMon_support_all_le L (k := v.length) hzb hz_le hv_pair le_rfl u htu
                  (by omega)) a hza
          rw [← hcomp_apply a z, ← hcomp_apply z a, hterm, Finset.smul_sum]
          exact Finset.sum_congr rfl fun m _ => smul_comm _ _ _
      have hrz_v : rhoGen L z (pbwMonomialElem L hv) =
          pbwMonomialElem L (pbwMkMon (z :: v) hwl) :=
        rhoGen_monomialElem_of_le L z hv hz_le
      have hlhs_step (a b : Fin d) (hza : z < a) (hzb : z < b) :
          rhoGen L a (rhoGen L b (pbwMonomialElem L (pbwMkMon (z :: v) hwl))) =
            rhoGen L z (rhoGen L a (rhoGen L b (pbwMonomialElem L hv))) +
              (∑ m : Fin d, L.structConst a z m • rhoGen L m (rhoGen L b (pbwMonomialElem L hv))) +
              (∑ m : Fin d, L.structConst b z m •
                rhoGen L a (rhoGen L m (pbwMonomialElem L hv))) := by
        have hra (c : PBWEnvAlg L) : rhoGen L a c = rhoGenLin L a c := rfl
        rw [rhoGen_cons_gt L b z v hzb hwl, hra, LinearMap.map_add, map_sum, ← hra,
          eq_add_of_sub_eq' (hcomm_on_rb a b hza hzb)]
        exact congrArg (_ + ·) (Finset.sum_congr rfl fun m _ =>
          (LinearMap.map_smul (rhoGenLin L a) _ _).trans
            (congrArg (L.structConst b z m • ·) (hra _).symm))
      have hrhs :
          (∑ m : Fin d, L.structConst x y m •
              rhoGen L m (pbwMonomialElem L (pbwMkMon (z :: v) hwl))) =
            rhoGen L z (∑ m : Fin d, L.structConst x y m • rhoGen L m (pbwMonomialElem L hv)) +
              ∑ m : Fin d, L.structConst x y m •
                ∑ r : Fin d, L.structConst m z r • rhoGen L r (pbwMonomialElem L hv) := by
        have hrz (c : PBWEnvAlg L) : rhoGen L z c = rhoGenLin L z c := rfl
        rw [hrz, map_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [LinearMap.map_smul, ← hrz, ← smul_add, ← hrz_v]
        exact congrArg (L.structConst x y m • ·) (eq_add_of_sub_eq' (ih hv hv_len m z))
      have hdiff_sum (c : Fin d → R) (p q r : Fin d → PBWEnvAlg L) (h : ∀ m, p m - q m = r m) :
          (∑ m : Fin d, c m • p m) - (∑ m : Fin d, c m • q m) = ∑ m : Fin d, c m • r m := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun m _ => by rw [← smul_sub, h m]
      have hdiff1 :
          rhoGen L z (rhoGen L x (rhoGen L y (pbwMonomialElem L hv))) -
            rhoGen L z (rhoGen L y (rhoGen L x (pbwMonomialElem L hv))) =
            rhoGen L z (∑ m : Fin d, L.structConst x y m • rhoGen L m (pbwMonomialElem L hv)) := by
        have hr (a : PBWEnvAlg L) : rhoGen L z a = rhoGenLin L z a := rfl
        rw [hr, hr, hr, ← LinearMap.map_sub, ih hv hv_len x y]
      have hjac_zero :
          (∑ m : Fin d, L.structConst x z m •
              ∑ r : Fin d, L.structConst m y r • rhoGen L r (pbwMonomialElem L hv)) +
            (∑ m : Fin d, L.structConst y z m •
              ∑ r : Fin d, L.structConst x m r • rhoGen L r (pbwMonomialElem L hv)) -
            (∑ m : Fin d, L.structConst x y m •
              ∑ r : Fin d, L.structConst m z r • rhoGen L r (pbwMonomialElem L hv)) = 0 := by
        have hdouble (c₁ c₂ : Fin d → Fin d → R) :
            (∑ m : Fin d, c₁ m m • ∑ r : Fin d, c₂ m r • rhoGen L r (pbwMonomialElem L hv)) =
              ∑ r : Fin d, (∑ m : Fin d, c₁ m m * c₂ m r) •
                rhoGen L r (pbwMonomialElem L hv) := by
          trans (∑ m : Fin d, ∑ r : Fin d, (c₁ m m * c₂ m r) • rhoGen L r (pbwMonomialElem L hv))
          · exact Finset.sum_congr rfl fun m _ =>
              (Finset.smul_sum ..).trans (Finset.sum_congr rfl fun r _ => smul_smul ..)
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun r _ => (Finset.sum_smul ..).symm
        rw [hdouble (fun m _ => L.structConst x z m) (fun m r => L.structConst m y r),
          hdouble (fun m _ => L.structConst y z m) (fun m r => L.structConst x m r),
          hdouble (fun m _ => L.structConst x y m) (fun m r => L.structConst m z r),
          ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [← add_smul, ← sub_smul]
        have hcoeff :
            (∑ m : Fin d, L.structConst x z m * L.structConst m y r) +
              (∑ m : Fin d, L.structConst y z m * L.structConst x m r) -
              (∑ m : Fin d, L.structConst x y m * L.structConst m z r) = 0 := by
          rw [sub_eq_add_neg, ← Finset.sum_neg_distrib,
            add_comm (∑ m : Fin d, L.structConst x z m * L.structConst m y r)]
          have h1 : (∑ m : Fin d, L.structConst x z m * L.structConst m y r) =
              ∑ m : Fin d, L.structConst z x m * L.structConst y m r :=
            Finset.sum_congr rfl fun m _ => by
              rw [eq_neg_of_add_eq_zero_left (L.skew x z m),
                eq_neg_of_add_eq_zero_left (L.skew m y r), neg_mul_neg]
          have h2 : (∑ m : Fin d, -(L.structConst x y m * L.structConst m z r)) =
              ∑ m : Fin d, L.structConst x y m * L.structConst z m r :=
            Finset.sum_congr rfl fun m _ => by
              rw [eq_neg_of_add_eq_zero_left (L.skew m z r), mul_neg, neg_neg]
          rw [h1, h2]
          exact L.jacobi x y z r
        rw [hcoeff, zero_smul]
      rw [hlhs_step x y hzx hzy, hlhs_step y x hzy hzx, hrhs]
      apply sub_eq_zero.mp
      have hrearr : ∀ (a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : PBWEnvAlg L),
          (a₁ + b₁ + c₁) - (a₂ + c₂ + b₂) - (d₁ + d₂) =
            ((a₁ - a₂) - d₁) + ((b₁ - b₂) + (c₁ - c₂) - d₂) := fun _ _ _ _ _ _ _ _ => by abel
      rw [hrearr, hdiff1, sub_self, zero_add,
        hdiff_sum (L.structConst x z) _ _ _ (fun m => ih hv hv_len m y),
        hdiff_sum (L.structConst y z) _ _ _ (fun m => ih hv hv_len x m), hjac_zero])
  intro n w hw
  exact hof_gt w fun x y hlt => hmain n w hw y x hlt

private theorem rhoGen_comm {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    (x y : Fin d) (a : PBWEnvAlg L) :
    rhoGen L x (rhoGen L y a) - rhoGen L y (rhoGen L x a) =
      ∑ m : Fin d, L.structConst x y m • rhoGen L m a := by
  induction a using Quotient.inductionOn with
  | h r =>
    have ha : (⟦r⟧ : PBWEnvAlg L) =
        ∑ w : PBWMonomialLe d r.fst, r.snd w • pbwMonomialElem L (pbwLeMon w) :=
      pbwEnvAlg_eq_sum_monomial L r.fst r.snd
    have hcomp (i j : Fin d) (c : PBWEnvAlg L) :
        rhoGen L i (rhoGen L j c) = ((rhoGenLin L i).comp (rhoGenLin L j)) c := rfl
    have hrg (i : Fin d) (c : PBWEnvAlg L) : rhoGen L i c = rhoGenLin L i c := rfl
    have hlin (f : PBWEnvAlg L →ₗ[R] PBWEnvAlg L) :
        f ⟦r⟧ = ∑ w : PBWMonomialLe d r.fst, r.snd w • f (pbwMonomialElem L (pbwLeMon w)) := by
      rw [ha, map_sum]
      exact Finset.sum_congr rfl fun w _ => LinearMap.map_smul f (r.snd w) _
    rw [hcomp x y ⟦r⟧, hcomp y x ⟦r⟧, hlin ((rhoGenLin L x).comp (rhoGenLin L y)),
      hlin ((rhoGenLin L y).comp (rhoGenLin L x)), ← Finset.sum_sub_distrib]
    have hrhs : (∑ m : Fin d, L.structConst x y m • rhoGen L m ⟦r⟧) =
        ∑ w : PBWMonomialLe d r.fst, ∑ m : Fin d,
          L.structConst x y m • (r.snd w • rhoGen L m (pbwMonomialElem L (pbwLeMon w))) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ => by
        rw [hrg m ⟦r⟧, hlin (rhoGenLin L m), Finset.smul_sum]; rfl
    rw [hrhs]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← smul_sub, ← hcomp x y, ← hcomp y x,
      rhoGen_comm_monomial L (pbwList (pbwLeMon w)).length (pbwLeMon w) le_rfl x y,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun m _ => smul_comm _ _ _

/-! #### Computable multiplication, `Ring`, `Algebra R`, and PBW basis -/

private def rhoWord {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    (w : List (Fin d)) : PBWEnvAlg L →ₗ[R] PBWEnvAlg L :=
  w.foldr (fun x acc => (rhoGenLin L x).comp acc) LinearMap.id

private theorem rhoWord_cons {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    (x : Fin d) (w : List (Fin d)) (a : PBWEnvAlg L) :
    rhoWord L (x :: w) a = rhoGen L x (rhoWord L w a) :=
  rfl

private theorem pbwOne_eq_monomialElem_nil {R : Type u} [CommRing R] {d : ℕ}
    (L : FreeLieStruct R d) :
    pbwOne L = pbwMonomialElem L (pbwNilMon d) := by
  apply pbwEnvAlg_ext; intro z
  rw [pbwCoeffFun_monomialElem]
  change (if h : (pbwList z).length ≤ 0 then (1 : R) else 0) = if pbwNilMon d = z then 1 else 0
  by_cases hz : z = pbwNilMon d
  · subst hz
    have h0 : (pbwList (pbwNilMon d)).length ≤ 0 := le_rfl
    simp only [h0, ↓reduceDIte, ↓reduceIte]
  · have hpos : ¬ ((pbwList z).length ≤ 0) := fun h =>
      hz (pbwMon_ext (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h)))
    simp only [hpos, ↓reduceDIte, Ne.symm hz, ↓reduceIte]

private theorem rhoWord_one {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    (w : PBWMonomial d) :
    rhoWord L (pbwList w) (pbwOne L) = pbwMonomialElem L w := by
  have haux : ∀ (wl : List (Fin d)) (hwl : wl.Pairwise (· ≤ ·)),
      rhoWord L wl (pbwOne L) = pbwMonomialElem L (pbwMkMon wl hwl) := by
    intro wl
    induction wl with
    | nil => intro _; exact pbwOne_eq_monomialElem_nil L
    | cons x tl ih =>
      intro hwl
      rw [rhoWord_cons, ih (List.pairwise_cons.mp hwl).right]
      exact rhoGen_monomialElem_of_le L x (pbwMkMon tl (List.pairwise_cons.mp hwl).right)
        (List.pairwise_cons.mp hwl).left
  exact haux (pbwList w) (pbwPairwise w)

private theorem leftMul_raw_sum {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    (r : RawPBW R d) {M : ℕ} (hrM : r.fst ≤ M) :
    (∑ w : PBWMonomialLe d r.fst, r.snd w • rhoWord L (pbwList (pbwLeMon w))) =
      ∑ w : PBWMonomialLe d M, rawCoeff r (pbwLeMon w) • rhoWord L (pbwList (pbwLeMon w)) := by
  refine pbwSum_le_congr hrM _ _ ?_ ?_
  · intro w
    dsimp only [rawCoeff]
    rw [pbwLeMon_mkLe]
    have hw : (pbwList (pbwLeMon w)).length ≤ r.fst := pbwLeProp w
    simp only [hw, ↓reduceDIte]
    rfl
  · intro w hw
    dsimp only [rawCoeff]
    simp only [hw, ↓reduceDIte, zero_smul]

private def leftMul {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    (a : PBWEnvAlg L) : PBWEnvAlg L →ₗ[R] PBWEnvAlg L :=
  Quotient.liftOn a
    (fun r => ∑ w : PBWMonomialLe d r.fst, r.snd w • rhoWord L (pbwList (pbwLeMon w)))
    (fun r₁ r₂ hr => by
      rw [leftMul_raw_sum L r₁ (le_max_left r₁.fst r₂.fst),
        leftMul_raw_sum L r₂ (le_max_right r₁.fst r₂.fst)]
      refine Finset.sum_congr rfl fun w _ => by rw [congrFun hr (pbwLeMon w)])

private theorem leftMul_monomialElem {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    (w : PBWMonomial d) :
    leftMul L (pbwMonomialElem L w) = rhoWord L (pbwList w) := by
  change (∑ u : PBWMonomialLe d (pbwList w).length,
      (if pbwLeMon u = w then (1 : R) else 0) • rhoWord L (pbwList (pbwLeMon u))) =
    rhoWord L (pbwList w)
  rw [pbwMonomialLe_sum_eq_single (pbwMkLe w le_rfl)]
  · rw [pbwLeMon_mkLe]; simp only [↓reduceIte, one_smul]
  · intro u hu; rw [pbwLeMon_mkLe] at hu; simp only [hu, ↓reduceIte, zero_smul]

private theorem leftMul_add {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    (a b : PBWEnvAlg L) :
    leftMul L (pbwAdd L a b) = leftMul L a + leftMul L b := by
  induction a using Quotient.inductionOn with
  | h r₁ =>
    induction b using Quotient.inductionOn with
    | h r₂ =>
      let M := max r₁.fst r₂.fst
      change (∑ w : PBWMonomialLe d M,
          (rawCoeff r₁ (pbwLeMon w) + rawCoeff r₂ (pbwLeMon w)) •
            rhoWord L (pbwList (pbwLeMon w))) =
        (∑ w : PBWMonomialLe d r₁.fst, r₁.snd w • rhoWord L (pbwList (pbwLeMon w))) +
          (∑ w : PBWMonomialLe d r₂.fst, r₂.snd w • rhoWord L (pbwList (pbwLeMon w)))
      rw [leftMul_raw_sum L r₁ (le_max_left r₁.fst r₂.fst),
        leftMul_raw_sum L r₂ (le_max_right r₁.fst r₂.fst)]
      simp only [add_smul, Finset.sum_add_distrib]
      rfl

private theorem leftMul_smul {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    (c : R) (a : PBWEnvAlg L) :
    leftMul L (pbwSMul L c a) = c • leftMul L a := by
  induction a using Quotient.inductionOn with
  | h r =>
    change (∑ w : PBWMonomialLe d r.fst, (c * r.snd w) • rhoWord L (pbwList (pbwLeMon w))) =
      c • ∑ w : PBWMonomialLe d r.fst, r.snd w • rhoWord L (pbwList (pbwLeMon w))
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ => mul_smul c (r.snd w) _

private theorem leftMul_zero {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d) :
    leftMul L (pbwZero L) = 0 := by
  change (∑ w : PBWMonomialLe d 0, (0 : R) • rhoWord L (pbwList (pbwLeMon w))) = 0
  simp only [zero_smul, Finset.sum_const_zero]

private def leftMulLin {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d) :
    PBWEnvAlg L →ₗ[R] (PBWEnvAlg L →ₗ[R] PBWEnvAlg L) where
  toFun := leftMul L
  map_add' := leftMul_add L
  map_smul' := leftMul_smul L

private theorem rhoGen_comp_leftMul_sum {R : Type u} [CommRing R] {d : ℕ}
    (L : FreeLieStruct R d) (y : Fin d) {N : ℕ} (c : PBWMonomialLe d N → R)
    (hstep : ∀ u : PBWMonomialLe d N, c u ≠ 0 →
      (rhoGenLin L y).comp (rhoWord L (pbwList (pbwLeMon u))) =
        leftMul L (rhoGen L y (pbwMonomialElem L (pbwLeMon u)))) :
    (rhoGenLin L y).comp
        (leftMul L (∑ u : PBWMonomialLe d N, c u • pbwMonomialElem L (pbwLeMon u))) =
      leftMul L (rhoGen L y
        (∑ u : PBWMonomialLe d N, c u • pbwMonomialElem L (pbwLeMon u))) := by
  have hl : ∀ a : PBWEnvAlg L, leftMul L a = leftMulLin L a := fun _ => rfl
  have hr : ∀ a : PBWEnvAlg L, rhoGen L y a = rhoGenLin L y a := fun _ => rfl
  rw [hl, hl, hr, map_sum, map_sum, map_sum]
  have hcomp (g : PBWMonomialLe d N → PBWEnvAlg L →ₗ[R] PBWEnvAlg L) :
      (rhoGenLin L y).comp (∑ u : PBWMonomialLe d N, g u) =
        ∑ u : PBWMonomialLe d N, (rhoGenLin L y).comp (g u) := by
    ext a; simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  rw [hcomp]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, LinearMap.comp_smul]
  by_cases hcu : c u = 0
  · rw [hcu, zero_smul, zero_smul]
  · refine congrArg (c u • ·) ?_
    rw [← hl, leftMul_monomialElem, ← hr, ← hl]
    exact hstep u hcu

private theorem rhoGen_comp_rhoWord {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d) :
    ∀ (n : ℕ) (w : PBWMonomial d), (pbwList w).length ≤ n →
      ∀ (x : Fin d),
        (rhoGenLin L x).comp (rhoWord L (pbwList w)) =
          leftMul L (rhoGen L x (pbwMonomialElem L w)) := by
  have hle_case (x : Fin d) (w : PBWMonomial d) (hxw : ∀ a ∈ pbwList w, x ≤ a) :
      (rhoGenLin L x).comp (rhoWord L (pbwList w)) =
        leftMul L (rhoGen L x (pbwMonomialElem L w)) := by
    rw [rhoGen_monomialElem_of_le L x w hxw, leftMul_monomialElem]
    rfl
  exact pbwMon_ind_le_or_gt
    (fun x w => (rhoGenLin L x).comp (rhoWord L (pbwList w)) =
      leftMul L (rhoGen L x (pbwMonomialElem L w)))
    hle_case
    (fun n x y v hwl hv_len hyx ih => by
      have hv_pair : v.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hwl).right
      have hy_le : ∀ a ∈ v, y ≤ a := (List.pairwise_cons.mp hwl).left
      let hv : PBWMonomial d := pbwMkMon v hv_pair
      have hl : ∀ a : PBWEnvAlg L, leftMul L a = leftMulLin L a := fun _ => rfl
      rw [pbwList_mkMon, rhoGen_cons_gt L x y v hyx hwl, hl, map_add, map_sum]
      have hcomm_comp :
          (rhoGenLin L x).comp (rhoWord L (y :: v)) =
            (rhoGenLin L y).comp ((rhoGenLin L x).comp (rhoWord L v)) +
              ∑ m : Fin d, L.structConst x y m • (rhoGenLin L m).comp (rhoWord L v) := by
        ext c
        simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sum_apply,
          LinearMap.smul_apply]
        change rhoGen L x (rhoGen L y (rhoWord L v c)) =
          rhoGen L y (rhoGen L x (rhoWord L v c)) +
            ∑ m : Fin d, L.structConst x y m • rhoGen L m (rhoWord L v c)
        exact eq_add_of_sub_eq' (rhoGen_comm L x y (rhoWord L v c))
      rw [hcomm_comp, show (rhoGenLin L x).comp (rhoWord L v) =
          leftMul L (rhoGen L x (pbwMonomialElem L hv)) from ih hv hv_len x]
      refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun m _ => by
        rw [map_smul, ← hl]
        exact congrArg (L.structConst x y m • ·) (ih hv hv_len m))
      rw [← hl, rhoGen_monomialElem_eq_sum L x hv]
      exact rhoGen_comp_leftMul_sum L y _ fun u htu => by
        by_cases hu_le : (pbwList (pbwLeMon u)).length ≤ n
        · exact ih (pbwLeMon u) hu_le y
        · exact hle_case y (pbwLeMon u)
            (rhoMon_support_all_le L hyx hy_le hv_pair le_rfl u htu (by omega)))

private theorem leftMul_comp_leftMul {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    (a b : PBWEnvAlg L) :
    (leftMul L a).comp (leftMul L b) = leftMul L (leftMul L a b) := by
  have hgen : ∀ (x : Fin d) (c : PBWEnvAlg L),
      (rhoGenLin L x).comp (leftMul L c) = leftMul L (rhoGen L x c) := by
    intro x c
    induction c using Quotient.inductionOn with
    | h r =>
      have hc : (⟦r⟧ : PBWEnvAlg L) =
          ∑ w : PBWMonomialLe d r.fst, r.snd w • pbwMonomialElem L (pbwLeMon w) :=
        pbwEnvAlg_eq_sum_monomial L r.fst r.snd
      rw [hc]
      exact rhoGen_comp_leftMul_sum L x r.snd fun w _ =>
        rhoGen_comp_rhoWord L (pbwList (pbwLeMon w)).length (pbwLeMon w) le_rfl x
  have hword : ∀ (u : List (Fin d)) (c : PBWEnvAlg L),
      (rhoWord L u).comp (leftMul L c) = leftMul L (rhoWord L u c) := by
    intro u
    induction u with
    | nil => intro c; rfl
    | cons x tl ih =>
      intro c
      change ((rhoGenLin L x).comp (rhoWord L tl)).comp (leftMul L c) =
        leftMul L (rhoGen L x (rhoWord L tl c))
      rw [LinearMap.comp_assoc, ih c, hgen]
  induction a using Quotient.inductionOn with
  | h r =>
    have ha : (⟦r⟧ : PBWEnvAlg L) =
        ∑ w : PBWMonomialLe d r.fst, r.snd w • pbwMonomialElem L (pbwLeMon w) :=
      pbwEnvAlg_eq_sum_monomial L r.fst r.snd
    have hl : ∀ x : PBWEnvAlg L, leftMul L x = leftMulLin L x := fun _ => rfl
    rw [ha, hl, hl, hl, map_sum]
    have hsum_comp :
        (∑ w : PBWMonomialLe d r.fst,
            leftMulLin L (r.snd w • pbwMonomialElem L (pbwLeMon w))).comp (leftMulLin L b) =
          ∑ w : PBWMonomialLe d r.fst,
            (leftMulLin L (r.snd w • pbwMonomialElem L (pbwLeMon w))).comp (leftMulLin L b) := by
      ext z; simp only [LinearMap.comp_apply, LinearMap.sum_apply]
    rw [hsum_comp, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [map_smul, LinearMap.smul_comp, LinearMap.smul_apply]
    refine congrArg (r.snd w • ·) ?_
    rw [← hl, ← hl, leftMul_monomialElem]
    exact hword (pbwList (pbwLeMon w)) b

private def pbwMul {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    (a b : PBWEnvAlg L) : PBWEnvAlg L :=
  leftMul L a b

private theorem pbwMul_one {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    (a : PBWEnvAlg L) : pbwMul L a (pbwOne L) = a := by
  induction a using Quotient.inductionOn with
  | h r =>
    change (∑ w : PBWMonomialLe d r.fst,
        r.snd w • rhoWord L (pbwList (pbwLeMon w))) (pbwOne L) = ⟦r⟧
    rw [LinearMap.sum_apply]
    simp_rw [LinearMap.smul_apply, rhoWord_one]
    exact (pbwEnvAlg_eq_sum_monomial L r.fst r.snd).symm

private theorem one_pbwMul {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    (a : PBWEnvAlg L) : pbwMul L (pbwOne L) a = a := by
  rw [pbwMul, pbwOne_eq_monomialElem_nil L, leftMul_monomialElem]
  rfl

private theorem pbwMul_assoc {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    (a b c : PBWEnvAlg L) : pbwMul L (pbwMul L a b) c = pbwMul L a (pbwMul L b c) := by
  change leftMul L (leftMul L a b) c = (leftMul L a).comp (leftMul L b) c
  rw [leftMul_comp_leftMul]

private theorem pbwMul_zero_left {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    (a : PBWEnvAlg L) : pbwMul L (pbwZero L) a = pbwZero L := by
  change leftMul L (pbwZero L) a = 0
  rw [leftMul_zero]; rfl

private theorem pbwMul_zero_right {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    (a : PBWEnvAlg L) : pbwMul L a (pbwZero L) = pbwZero L :=
  (leftMul L a).map_zero

private theorem pbwMul_add_right {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    (a b c : PBWEnvAlg L) :
    pbwMul L a (pbwAdd L b c) = pbwAdd L (pbwMul L a b) (pbwMul L a c) :=
  (leftMul L a).map_add b c

private theorem pbwMul_add_left {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    (a b c : PBWEnvAlg L) :
    pbwMul L (pbwAdd L a b) c = pbwAdd L (pbwMul L a c) (pbwMul L b c) := by
  change leftMul L (pbwAdd L a b) c = leftMul L a c + leftMul L b c
  rw [leftMul_add]; rfl

private theorem pbwMul_smul_left {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    (r : R) (a b : PBWEnvAlg L) :
    pbwMul L (pbwSMul L r a) b = pbwSMul L r (pbwMul L a b) := by
  change leftMul L (pbwSMul L r a) b = r • leftMul L a b
  rw [leftMul_smul]; rfl

private theorem pbwMul_smul_right {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    (r : R) (a b : PBWEnvAlg L) :
    pbwMul L a (pbwSMul L r b) = pbwSMul L r (pbwMul L a b) :=
  (leftMul L a).map_smul r b

end PBWInternal

/-- Computable associative unital `Ring` instance on `PBWEnvAlg L`. -/
@[no_expose] instance instRingPBWEnvAlg {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d) :
    Ring (PBWEnvAlg L) :=
  { __ := pbwAddCommGroup L
    one := pbwOne L
    mul := pbwMul L
    mul_assoc := pbwMul_assoc L
    one_mul := one_pbwMul L
    mul_one := pbwMul_one L
    zero_mul := pbwMul_zero_left L
    mul_zero := pbwMul_zero_right L
    left_distrib := pbwMul_add_right L
    right_distrib := pbwMul_add_left L }

/-- Computable `Algebra R` instance on `PBWEnvAlg L` (constructed via `Algebra.ofModule` with no
separate public `Module` instance, preventing `SMul` diamonds). -/
@[no_expose] instance instAlgebraPBWEnvAlg {R : Type u} [CommRing R] {d : ℕ}
    (L : FreeLieStruct R d) : Algebra R (PBWEnvAlg L) :=
  @Algebra.ofModule R (PBWEnvAlg L) _ (instRingPBWEnvAlg L).toSemiring (pbwModule L)
    (pbwMul_smul_left L) (pbwMul_smul_right L)

/-- Computable `R`-linear coefficient extraction along the PBW monomial `w : PBWMonomial d`. -/
def pbwCoeff {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    (w : PBWMonomial d) : PBWEnvAlg L →ₗ[R] R where
  toFun := pbwCoeffFun L w
  map_add' a b := pbwCoeffFun_add L a b w
  map_smul' r a := pbwCoeffFun_smul L r a w

/-- Canonical `R`-linear Lie embedding `ι_L : (Fin d → R) →ₗ[R] PBWEnvAlg L` sending `e_i` to the
singleton PBW monomial `[i]`. -/
def pbwEmbed {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d) :
    (Fin d → R) →ₗ[R] PBWEnvAlg L where
  toFun u := ∑ i : Fin d, u i • pbwMonomialElem L (pbwSingleMon i)
  map_add' u v := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r u := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]

/-- Defining expansion of `pbwEmbed L u` in the singleton PBW monomial basis. -/
@[simp] theorem pbwEmbed_apply {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    (u : Fin d → R) :
    pbwEmbed L u = ∑ i : Fin d, u i • pbwMonomialElem L (pbwSingleMon i) := by
  rfl

/-- Standard generator `pbwGen L i := pbwEmbed L e_i` in `PBWEnvAlg L`. -/
@[expose] def pbwGen {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d) (i : Fin d) :
    PBWEnvAlg L :=
  pbwEmbed L (fun j => if j = i then 1 else 0)

private theorem pbwEnvAlg_eq_sum_monomial_alg {R : Type u} [CommRing R] {d : ℕ}
    (L : FreeLieStruct R d) (N : ℕ) (f : PBWMonomialLe d N → R) :
    pbwMk L N f = ∑ w : PBWMonomialLe d N, f w • pbwMonomialElem L (pbwLeMon w) :=
  pbwEnvAlg_eq_sum_monomial L N f

/-- Each standard generator `pbwGen L i` equals the singleton PBW monomial `[i]`. -/
theorem pbwGen_eq_monomialElem {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    (i : Fin d) :
    pbwGen L i = pbwMonomialElem L (pbwSingleMon i) := by
  dsimp only [pbwGen, pbwEmbed, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Fintype.sum_eq_single i]
  · simp
  · intro j hj; simp [hj]

private theorem pbwGen_mul_eq_rhoGen {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    (i : Fin d) (a : PBWEnvAlg L) :
    pbwGen L i * a = rhoGen L i a := by
  have hmul (x y : PBWEnvAlg L) : x * y = leftMul L x y := rfl
  rw [hmul, pbwGen_eq_monomialElem, leftMul_monomialElem]
  rfl

/-- Ordered-product representation `pbwMonomialElem L w = (w.val.map (pbwGen L)).prod`. -/
theorem pbwMonomialElem_eq_list_prod {R : Type u} [CommRing R] {d : ℕ}
    (L : FreeLieStruct R d) (w : PBWMonomial d) :
    pbwMonomialElem L w = (w.val.map (pbwGen L)).prod := by
  have haux : ∀ (wl : List (Fin d)) (hwl : wl.Pairwise (· ≤ ·)),
      pbwMonomialElem L (pbwMkMon wl hwl) = (wl.map (pbwGen L)).prod := by
    intro wl
    induction wl with
    | nil => intro _; exact (pbwOne_eq_monomialElem_nil L).symm
    | cons x tl ih =>
      intro hwl
      rw [List.map_cons, List.prod_cons, ← ih (List.pairwise_cons.mp hwl).right,
        pbwGen_mul_eq_rhoGen]
      exact (rhoGen_monomialElem_of_le L x (pbwMkMon tl (List.pairwise_cons.mp hwl).right)
        (List.pairwise_cons.mp hwl).left).symm
  exact haux (pbwList w) (pbwPairwise w)

/-- Kronecker duality between `pbwCoeff` and `pbwMonomialElem`. -/
@[simp] theorem pbwCoeff_pbwMonomialElem {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    (w w' : PBWMonomial d) :
    pbwCoeff L w' (pbwMonomialElem L w) = if w = w' then 1 else 0 :=
  pbwCoeffFun_monomialElem L w w'

/-- Coefficient extensionality on `PBWEnvAlg L`. -/
@[ext] theorem PBWEnvAlg.ext {R : Type u} [CommRing R] {d : ℕ} {L : FreeLieStruct R d}
    {a b : PBWEnvAlg L} (h : ∀ w : PBWMonomial d, pbwCoeff L w a = pbwCoeff L w b) :
    a = b :=
  pbwEnvAlg_ext h

/-- The singleton PBW coefficient of `pbwEmbed L u` recovers `u i`. -/
theorem pbwCoeff_pbwEmbed {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    (u : Fin d → R) (i : Fin d) :
    pbwCoeff L (pbwSingleMon i) (pbwEmbed L u) = u i := by
  rw [pbwEmbed_apply, map_sum, Fintype.sum_eq_single i]
  · rw [map_smul, smul_eq_mul, pbwCoeff_pbwMonomialElem]
    simp
  · intro j hj
    rw [map_smul, smul_eq_mul, pbwCoeff_pbwMonomialElem]
    have hne : pbwSingleMon j ≠ pbwSingleMon i := fun h =>
      hj (List.cons.inj (congrArg Subtype.val h)).left
    simp [hne]

/-- Lie-bracket compatibility of `pbwEmbed L` over every commutative ring `R`. -/
theorem pbwEmbed_lieBracketVec {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    (u v : Fin d → R) :
    pbwEmbed L (lieBracketVec L u v) =
      pbwEmbed L u * pbwEmbed L v - pbwEmbed L v * pbwEmbed L u := by
  have hgen_comm (i j : Fin d) :
      pbwGen L i * pbwGen L j - pbwGen L j * pbwGen L i =
        ∑ m : Fin d, L.structConst i j m • pbwGen L m := by
    have h1 : rhoGen L i (rhoGen L j (pbwOne L)) - rhoGen L j (rhoGen L i (pbwOne L)) =
        ∑ m : Fin d, L.structConst i j m • rhoGen L m (pbwOne L) := rhoGen_comm L i j (pbwOne L)
    have h2 : ∀ k : Fin d, rhoGen L k (pbwOne L) = pbwGen L k := fun k => by
      rw [← pbwGen_mul_eq_rhoGen, show pbwOne L = 1 from rfl, mul_one]
    have h3 : rhoGen L i (rhoGen L j (pbwOne L)) = pbwGen L i * pbwGen L j := by
      rw [h2 j, ← pbwGen_mul_eq_rhoGen]
    have h4 : rhoGen L j (rhoGen L i (pbwOne L)) = pbwGen L j * pbwGen L i := by
      rw [h2 i, ← pbwGen_mul_eq_rhoGen]
    rw [h3, h4] at h1
    simpa only [h2] using h1
  have hembed (x : Fin d → R) : pbwEmbed L x = ∑ i : Fin d, x i • pbwGen L i := by
    rw [pbwEmbed_apply]
    refine Finset.sum_congr rfl fun i _ => by rw [pbwGen_eq_monomialElem]
  rw [hembed (lieBracketVec L u v), hembed u, hembed v, Finset.sum_mul, Finset.sum_mul]
  have hprod (a b : Fin d → R) :
      (∑ i : Fin d, (a i • pbwGen L i) * ∑ j : Fin d, b j • pbwGen L j) =
        ∑ i : Fin d, ∑ j : Fin d, (a i * b j) • (pbwGen L i * pbwGen L j) :=
    Finset.sum_congr rfl fun i _ =>
      (Finset.mul_sum ..).trans (Finset.sum_congr rfl fun j _ => by
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul])
  rw [hprod u v, hprod v u]
  conv_rhs =>
    arg 2
    rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  have hsub :
      (∑ i : Fin d,
          ((∑ j : Fin d, (u i * v j) • (pbwGen L i * pbwGen L j)) -
            ∑ j : Fin d, (v j * u i) • (pbwGen L j * pbwGen L i))) =
        ∑ i : Fin d, ∑ j : Fin d, ∑ m : Fin d,
          (u i * v j * L.structConst i j m) • pbwGen L m :=
    Finset.sum_congr rfl fun i _ =>
      (Finset.sum_sub_distrib ..).symm.trans (Finset.sum_congr rfl fun j _ => by
        rw [mul_comm (v j) (u i), ← smul_sub, hgen_comm, Finset.smul_sum]
        exact Finset.sum_congr rfl fun m _ => smul_smul ..)
  rw [hsub]
  trans (∑ m : Fin d, ∑ i : Fin d, ∑ j : Fin d, (u i * v j * L.structConst i j m) • pbwGen L m)
  · refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [lieBracketVec]
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_smul ..
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- Unconditional all-`CommRing` PBW injectivity of `pbwEmbed L` (including `ZMod 1`, `ZMod 2`,
and `ZMod 4`). -/
theorem pbwEmbed_injective {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d) :
    Function.Injective (pbwEmbed L) := fun x y hxy => by
  funext i
  have hi := congrArg (pbwCoeff L (pbwSingleMon i)) hxy
  simpa only [pbwCoeff_pbwEmbed] using hi

/-! #### Universal property `pbwLift` and `pbwEnvAlg_universal` -/

private theorem pbwEval_raw_sum {R : Type u} [CommRing R] {d : ℕ}
    {A : Type v} [Ring A] [Algebra R A] (e : Fin d → A) (r : RawPBW R d) {M : ℕ} (hrM : r.fst ≤ M) :
    (∑ w : PBWMonomialLe d r.fst, r.snd w • ((pbwList (pbwLeMon w)).map e).prod) =
      ∑ w : PBWMonomialLe d M, rawCoeff r (pbwLeMon w) • ((pbwList (pbwLeMon w)).map e).prod := by
  refine pbwSum_le_congr hrM _ _ ?_ ?_
  · intro w
    dsimp only [rawCoeff]
    rw [pbwLeMon_mkLe]
    have hw : (pbwList (pbwLeMon w)).length ≤ r.fst := pbwLeProp w
    simp only [hw, ↓reduceDIte]
    rfl
  · intro w hw
    dsimp only [rawCoeff]
    simp only [hw, ↓reduceDIte, zero_smul]

private def pbwEval {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    {A : Type v} [Ring A] [Algebra R A] (f : (Fin d → R) →ₗ[R] A) (a : PBWEnvAlg L) : A :=
  let e : Fin d → A := fun i => f (fun j => if j = i then 1 else 0)
  Quotient.liftOn a
    (fun r => ∑ w : PBWMonomialLe d r.fst, r.snd w • ((pbwList (pbwLeMon w)).map e).prod)
    (fun r₁ r₂ hr => by
      rw [pbwEval_raw_sum e r₁ (le_max_left r₁.fst r₂.fst),
        pbwEval_raw_sum e r₂ (le_max_right r₁.fst r₂.fst)]
      refine Finset.sum_congr rfl fun w _ => by rw [congrFun hr (pbwLeMon w)])

private theorem pbwEval_add {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    {A : Type v} [Ring A] [Algebra R A] (f : (Fin d → R) →ₗ[R] A) (a b : PBWEnvAlg L) :
    pbwEval L f (a + b) = pbwEval L f a + pbwEval L f b := by
  let e : Fin d → A := fun i => f (fun j => if j = i then 1 else 0)
  induction a using Quotient.inductionOn with
  | h r₁ =>
    induction b using Quotient.inductionOn with
    | h r₂ =>
      let M := max r₁.fst r₂.fst
      change (∑ w : PBWMonomialLe d M,
          (rawCoeff r₁ (pbwLeMon w) + rawCoeff r₂ (pbwLeMon w)) •
            ((pbwList (pbwLeMon w)).map e).prod) =
        (∑ w : PBWMonomialLe d r₁.fst, r₁.snd w • ((pbwList (pbwLeMon w)).map e).prod) +
          (∑ w : PBWMonomialLe d r₂.fst, r₂.snd w • ((pbwList (pbwLeMon w)).map e).prod)
      rw [pbwEval_raw_sum e r₁ (le_max_left r₁.fst r₂.fst),
        pbwEval_raw_sum e r₂ (le_max_right r₁.fst r₂.fst)]
      simp only [add_smul, Finset.sum_add_distrib]
      rfl

private theorem pbwEval_smul {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    {A : Type v} [Ring A] [Algebra R A] (f : (Fin d → R) →ₗ[R] A) (c : R) (a : PBWEnvAlg L) :
    pbwEval L f (c • a) = c • pbwEval L f a := by
  let e : Fin d → A := fun i => f (fun j => if j = i then 1 else 0)
  induction a using Quotient.inductionOn with
  | h r =>
    change (∑ w : PBWMonomialLe d r.fst, (c * r.snd w) • ((pbwList (pbwLeMon w)).map e).prod) =
      c • ∑ w : PBWMonomialLe d r.fst, r.snd w • ((pbwList (pbwLeMon w)).map e).prod
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ => mul_smul c (r.snd w) _

private theorem pbwEval_monomialElem {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    {A : Type v} [Ring A] [Algebra R A] (f : (Fin d → R) →ₗ[R] A) (w : PBWMonomial d) :
    pbwEval L f (pbwMonomialElem L w) =
      ((pbwList w).map fun i => f (fun j => if j = i then 1 else 0)).prod := by
  change (∑ u : PBWMonomialLe d (pbwList w).length,
      (if pbwLeMon u = w then (1 : R) else 0) •
        ((pbwList (pbwLeMon u)).map fun i => f (fun j => if j = i then 1 else 0)).prod) = _
  rw [pbwMonomialLe_sum_eq_single (pbwMkLe w le_rfl)]
  · rw [pbwLeMon_mkLe]; simp only [↓reduceIte, one_smul]
  · intro u hu; rw [pbwLeMon_mkLe] at hu; simp only [hu, ↓reduceIte, zero_smul]

private def pbwEvalLin {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    {A : Type v} [Ring A] [Algebra R A] (f : (Fin d → R) →ₗ[R] A) :
    PBWEnvAlg L →ₗ[R] A where
  toFun := pbwEval L f
  map_add' := pbwEval_add L f
  map_smul' := pbwEval_smul L f

private theorem pbwEval_rhoGen_monomial {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    {A : Type v} [Ring A] [Algebra R A] (f : (Fin d → R) →ₗ[R] A)
    (hf : ∀ u v : Fin d → R, f (lieBracketVec L u v) = f u * f v - f v * f u) :
    ∀ (n : ℕ) (w : PBWMonomial d), (pbwList w).length ≤ n → ∀ (x : Fin d),
      pbwEval L f (rhoGen L x (pbwMonomialElem L w)) =
        f (fun j => if j = x then 1 else 0) * pbwEval L f (pbwMonomialElem L w) := by
  let e : Fin d → A := fun i => f (fun j => if j = i then 1 else 0)
  have hbracket (x y : Fin d) :
      ∑ m : Fin d, L.structConst x y m • e m = e x * e y - e y * e x := by
    have hvec :
        lieBracketVec L (fun j => if j = x then 1 else 0) (fun j => if j = y then 1 else 0) =
          ∑ m : Fin d, L.structConst x y m • (fun j => if j = m then 1 else 0) := by
      funext k
      simp only [lieBracketVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Fintype.sum_eq_single x fun i hi =>
            Finset.sum_eq_zero fun _ _ => by simp only [hi, ↓reduceIte, zero_mul],
        Fintype.sum_eq_single y fun j hj => by simp only [hj, ↓reduceIte, mul_zero, zero_mul],
        Fintype.sum_eq_single k fun m hm => by simp only [Ne.symm hm, ↓reduceIte, mul_zero]]
      simp only [↓reduceIte, one_mul, mul_one]
    have h := hf (fun j => if j = x then 1 else 0) (fun j => if j = y then 1 else 0)
    rw [hvec, map_sum] at h
    simpa only [map_smul] using h
  have hle_case (x : Fin d) (w : PBWMonomial d) (hxw : ∀ a ∈ pbwList w, x ≤ a) :
      pbwEval L f (rhoGen L x (pbwMonomialElem L w)) = e x * pbwEval L f (pbwMonomialElem L w) := by
    rw [rhoGen_monomialElem_of_le L x w hxw, pbwEval_monomialElem, pbwEval_monomialElem]
    exact List.prod_cons
  have hev (a : PBWEnvAlg L) : pbwEval L f a = pbwEvalLin L f a := rfl
  exact pbwMon_ind_le_or_gt
    (fun x w => pbwEval L f (rhoGen L x (pbwMonomialElem L w)) =
      e x * pbwEval L f (pbwMonomialElem L w))
    hle_case
    (fun n x y v hwl hv_len hyx ih => by
      have hv_pair : v.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hwl).right
      have hy_le : ∀ a ∈ v, y ≤ a := (List.pairwise_cons.mp hwl).left
      let hv : PBWMonomial d := pbwMkMon v hv_pair
      rw [rhoGen_cons_gt L x y v hyx hwl, hev, map_add, map_sum]
      have h1 : pbwEvalLin L f (rhoGen L y (rhoGen L x (pbwMonomialElem L hv))) =
          e y * (e x * pbwEval L f (pbwMonomialElem L hv)) := by
        rw [rhoGen_rhoGen_monomialElem L y x hv, map_sum, ← ih hv hv_len x,
          hev (rhoGen L x (pbwMonomialElem L hv)), rhoGen_monomialElem_eq_sum L x hv,
          map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [map_smul, map_smul, Algebra.mul_smul_comm]
        by_cases htu : rhoMon L (pbwList hv).length x (pbwMkLe hv le_rfl) u = 0
        · rw [htu, zero_smul, zero_smul]
        · refine congrArg (rhoMon L (pbwList hv).length x (pbwMkLe hv le_rfl) u • ·) ?_
          rw [← hev, ← hev]
          by_cases hu_le : (pbwList (pbwLeMon u)).length ≤ n
          · exact ih (pbwLeMon u) hu_le y
          · exact hle_case y (pbwLeMon u)
              (rhoMon_support_all_le L hyx hy_le hv_pair le_rfl u htu (by omega))
      have h2 :
          (∑ m : Fin d, pbwEvalLin L f (L.structConst x y m •
              rhoGen L m (pbwMonomialElem L hv))) =
            (e x * e y - e y * e x) * pbwEval L f (pbwMonomialElem L hv) := by
        rw [← hbracket x y, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [map_smul, Algebra.smul_mul_assoc, ← hev]
        exact congrArg (L.structConst x y m • ·) (ih hv hv_len m)
      rw [h1, h2, pbwEval_monomialElem, pbwEval_monomialElem]
      change e y * (e x * (v.map e).prod) + (e x * e y - e y * e x) * (v.map e).prod =
        e x * ((y :: v).map e).prod
      rw [List.map_cons, List.prod_cons, sub_mul, ← mul_assoc, ← mul_assoc, add_sub_cancel])

/-- Computable universal `R`-algebra homomorphism `PBWEnvAlg L →ₐ[R] A` extending any
bracket-preserving `R`-linear map `f : (Fin d → R) →ₗ[R] A`. -/
def pbwLift {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    {A : Type v} [Ring A] [Algebra R A] (f : (Fin d → R) →ₗ[R] A)
    (hf : ∀ u v : Fin d → R, f (lieBracketVec L u v) = f u * f v - f v * f u) :
    PBWEnvAlg L →ₐ[R] A where
  toFun := pbwEval L f
  map_one' := by
    have h1 : (1 : PBWEnvAlg L) = pbwMonomialElem L (pbwNilMon d) := pbwOne_eq_monomialElem_nil L
    rw [h1, pbwEval_monomialElem]
    rfl
  map_mul' a b := by
    have hgen : ∀ (x : Fin d) (c : PBWEnvAlg L),
        pbwEval L f (pbwGen L x * c) = f (fun j => if j = x then 1 else 0) * pbwEval L f c := by
      intro x c
      induction c using Quotient.inductionOn with
      | h r =>
        have hq : (Quotient.mk (pbwSetoid R d) r : PBWEnvAlg L) = pbwMk L r.fst r.snd := rfl
        have hc : pbwMk L r.fst r.snd =
            ∑ w : PBWMonomialLe d r.fst, r.snd w • pbwMonomialElem L (pbwLeMon w) :=
          pbwEnvAlg_eq_sum_monomial_alg L r.fst r.snd
        change pbwEvalLin L f (pbwGen L x * pbwMk L r.fst r.snd) =
          f (fun j => if j = x then 1 else 0) * pbwEvalLin L f (pbwMk L r.fst r.snd)
        rw [hc, Finset.mul_sum, map_sum, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Algebra.mul_smul_comm, map_smul, map_smul, Algebra.mul_smul_comm]
        congr 1
        rw [pbwGen_mul_eq_rhoGen]
        exact pbwEval_rhoGen_monomial L f hf (pbwList (pbwLeMon w)).length (pbwLeMon w) le_rfl x
    have hlist : ∀ (u : List (Fin d)) (c : PBWEnvAlg L),
        pbwEval L f ((u.map (pbwGen L)).prod * c) =
          (u.map fun i => f (fun j => if j = i then 1 else 0)).prod * pbwEval L f c := by
      intro u
      induction u with
      | nil => intro c; simp
      | cons x tl ih =>
        intro c
        rw [List.map_cons, List.prod_cons, mul_assoc, hgen, ih, List.map_cons, List.prod_cons,
          mul_assoc]
    induction a using Quotient.inductionOn with
    | h r =>
      have ha : pbwMk L r.fst r.snd =
          ∑ w : PBWMonomialLe d r.fst, r.snd w • pbwMonomialElem L (pbwLeMon w) :=
        pbwEnvAlg_eq_sum_monomial_alg L r.fst r.snd
      change pbwEvalLin L f (pbwMk L r.fst r.snd * b) =
        (∑ w : PBWMonomialLe d r.fst,
          r.snd w • ((pbwList (pbwLeMon w)).map
            fun i => f (fun j => if j = i then 1 else 0)).prod) *
          pbwEval L f b
      rw [ha, Finset.sum_mul, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Algebra.smul_mul_assoc, map_smul, Algebra.smul_mul_assoc]
      congr 1
      rw [pbwMonomialElem_eq_list_prod]
      exact hlist (pbwList (pbwLeMon w)) b
  map_zero' := (pbwEvalLin L f).map_zero
  map_add' := pbwEval_add L f
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, pbwEval_smul, Algebra.algebraMap_eq_smul_one]
    congr 1
    have h1 : (1 : PBWEnvAlg L) = pbwMonomialElem L (pbwNilMon d) := pbwOne_eq_monomialElem_nil L
    rw [h1, pbwEval_monomialElem]
    rfl

/-- `pbwLift L f hf` extends `f` along `pbwEmbed L`. -/
theorem pbwLift_pbwEmbed {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    {A : Type v} [Ring A] [Algebra R A] (f : (Fin d → R) →ₗ[R] A)
    (hf : ∀ u v : Fin d → R, f (lieBracketVec L u v) = f u * f v - f v * f u)
    (u : Fin d → R) :
    pbwLift L f hf (pbwEmbed L u) = f u := by
  have hu : u = ∑ i : Fin d, u i • (fun j => if j = i then (1 : R) else 0) := by
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fintype.sum_eq_single k fun i hi => by simp only [Ne.symm hi, ↓reduceIte, mul_zero]]
    simp only [↓reduceIte, mul_one]
  have hlift (a : PBWEnvAlg L) : pbwLift L f hf a = pbwEval L f a := rfl
  conv_rhs => rw [hu]
  rw [map_sum, pbwEmbed_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, hlift, pbwEval_monomialElem]
  exact congrArg (u i • ·) (mul_one _)

private theorem pbwEnvAlg_ind_gen {R : Type u} [CommRing R] {d : ℕ}
    (L : FreeLieStruct R d) (P : PBWEnvAlg L → Prop)
    (hzero : P 0) (hone : P 1)
    (hadd : ∀ a b, P a → P b → P (a + b))
    (hsmul : ∀ (r : R) (a : PBWEnvAlg L), P a → P (r • a))
    (hgen : ∀ (i : Fin d) (a : PBWEnvAlg L), P a → P (pbwGen L i * a))
    (a : PBWEnvAlg L) : P a := by
  have hlist : ∀ l : List (Fin d), P (l.map (pbwGen L)).prod := fun l => by
    induction l with
    | nil => exact hone
    | cons i tl ih => exact hgen i _ ih
  induction a using Quotient.inductionOn with
  | h r =>
    have ha : (⟦r⟧ : PBWEnvAlg L) =
        ∑ w : PBWMonomialLe d r.fst, r.snd w • pbwMonomialElem L (pbwLeMon w) :=
      pbwEnvAlg_eq_sum_monomial_alg L r.fst r.snd
    rw [ha]
    exact Finset.sum_induction _ P hadd hzero fun w _ =>
      hsmul _ _ (pbwMonomialElem_eq_list_prod L (pbwLeMon w) ▸ hlist (pbwList (pbwLeMon w)))

/-- Universal property of `PBWEnvAlg L` (`∃!`, over every commutative ring `R`). -/
theorem pbwEnvAlg_universal {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    {A : Type v} [Ring A] [Algebra R A] (f : (Fin d → R) →ₗ[R] A)
    (hf : ∀ u v : Fin d → R, f (lieBracketVec L u v) = f u * f v - f v * f u) :
    ∃! F : PBWEnvAlg L →ₐ[R] A, ∀ u : Fin d → R, F (pbwEmbed L u) = f u := by
  refine ⟨pbwLift L f hf, pbwLift_pbwEmbed L f hf, fun F hF => ?_⟩
  ext a
  exact pbwEnvAlg_ind_gen L (fun x => F x = pbwLift L f hf x)
    (F.map_zero.trans (pbwLift L f hf).map_zero.symm)
    (F.map_one.trans (pbwLift L f hf).map_one.symm)
    (fun x y hx hy => (F.map_add x y).trans ((congrArg₂ (· + ·) hx hy).trans
      ((pbwLift L f hf).map_add x y).symm))
    (fun r x hx => (F.toLinearMap.map_smul r x).trans ((congrArg (r • ·) hx).trans
      ((pbwLift L f hf).toLinearMap.map_smul r x).symm))
    (fun i x hx => (F.map_mul (pbwGen L i) x).trans
      ((congrArg₂ (· * ·) ((hF _).trans (pbwLift_pbwEmbed L f hf _).symm) hx).trans
        ((pbwLift L f hf).map_mul (pbwGen L i) x).symm)) a

private def pbwToFinsupp {R : Type u} [CommRing R] [DecidableEq R] {d : ℕ}
    (L : FreeLieStruct R d) (a : PBWEnvAlg L) : PBWMonomial d →₀ R :=
  Quotient.liftOn a
    (fun r =>
      let emb : PBWMonomialLe d r.fst ↪ PBWMonomial d := ⟨pbwLeMon, fun _ _ h => pbwLe_ext h⟩
      { support :=
          ((Finset.univ : Finset (PBWMonomialLe d r.fst)).filter (fun w => r.snd w ≠ 0)).map emb
        toFun := rawCoeff r
        mem_support_toFun := fun w => by
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨u, hu, rfl⟩
            change rawCoeff r (pbwLeMon u) ≠ 0
            dsimp only [rawCoeff]
            simp only [pbwLeProp u, ↓reduceDIte]
            exact hu
          · intro hw
            dsimp only [rawCoeff] at hw
            by_cases hlen : (pbwList w).length ≤ r.fst
            · simp only [hlen, ↓reduceDIte] at hw
              exact ⟨pbwMkLe w hlen, hw, rfl⟩
            · simp only [hlen, ↓reduceDIte] at hw
              exact absurd rfl hw })
    (fun _ _ hr => Finsupp.ext fun w => congrFun hr w)

private def pbwOfFinsupp {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    (g : PBWMonomial d →₀ R) : PBWEnvAlg L :=
  let N := g.support.sup fun w => (pbwList w).length
  pbwMk L N fun w => g.toFun (pbwLeMon w)

private theorem pbwToFinsupp_apply {R : Type u} [CommRing R] [DecidableEq R] {d : ℕ}
    (L : FreeLieStruct R d) (a : PBWEnvAlg L) (w : PBWMonomial d) :
    pbwToFinsupp L a w = pbwCoeff L w a := by
  induction a using Quotient.inductionOn with
  | h r => rfl

private theorem pbwToFinsupp_add {R : Type u} [CommRing R] [DecidableEq R] {d : ℕ}
    (L : FreeLieStruct R d) (a b : PBWEnvAlg L) :
    pbwToFinsupp L (a + b) = pbwToFinsupp L a + pbwToFinsupp L b := by
  ext w
  rw [Finsupp.add_apply, pbwToFinsupp_apply, pbwToFinsupp_apply, pbwToFinsupp_apply, map_add]

private theorem pbwToFinsupp_smul {R : Type u} [CommRing R] [DecidableEq R] {d : ℕ}
    (L : FreeLieStruct R d) (c : R) (a : PBWEnvAlg L) :
    pbwToFinsupp L (c • a) = c • pbwToFinsupp L a := by
  ext w
  rw [Finsupp.smul_apply, pbwToFinsupp_apply, pbwToFinsupp_apply, map_smul]

private theorem pbwOfFinsupp_toFinsupp {R : Type u} [CommRing R] [DecidableEq R] {d : ℕ}
    (L : FreeLieStruct R d) (a : PBWEnvAlg L) :
    pbwOfFinsupp L (pbwToFinsupp L a) = a := by
  refine PBWEnvAlg.ext fun w => ?_
  change pbwCoeffFun L w (pbwOfFinsupp L (pbwToFinsupp L a)) = pbwCoeff L w a
  dsimp only [pbwOfFinsupp]
  rw [pbwCoeffFun_mk]
  by_cases hw : pbwCoeff L w a = 0
  · split_ifs
    · change pbwToFinsupp L a w = pbwCoeff L w a
      exact pbwToFinsupp_apply L a w
    · exact hw.symm
  · have hmem : w ∈ (pbwToFinsupp L a).support :=
      Finsupp.mem_support_iff.mpr (by rw [pbwToFinsupp_apply]; exact hw)
    have hle : (pbwList w).length ≤ (pbwToFinsupp L a).support.sup fun u => (pbwList u).length :=
      Finset.le_sup (f := fun u => (pbwList u).length) hmem
    simp only [hle, ↓reduceDIte]
    exact pbwToFinsupp_apply L a w

private theorem pbwToFinsupp_ofFinsupp {R : Type u} [CommRing R] [DecidableEq R] {d : ℕ}
    (L : FreeLieStruct R d) (g : PBWMonomial d →₀ R) :
    pbwToFinsupp L (pbwOfFinsupp L g) = g := by
  ext w
  rw [pbwToFinsupp_apply]
  change pbwCoeffFun L w (pbwOfFinsupp L g) = g w
  dsimp only [pbwOfFinsupp]
  rw [pbwCoeffFun_mk]
  by_cases hw : g w = 0
  · split_ifs
    · rfl
    · exact hw.symm
  · have hmem : w ∈ g.support := Finsupp.mem_support_iff.mpr hw
    have hle : (pbwList w).length ≤ g.support.sup fun u => (pbwList u).length :=
      Finset.le_sup (f := fun u => (pbwList u).length) hmem
    simp only [hle, ↓reduceDIte]
    rfl

/-- Computable PBW ordered-monomial `R`-module basis of `PBWEnvAlg L` for any finite-rank free
`R`-Lie algebra `L : FreeLieStruct R d` over a commutative ring with decidable equality
(`[DecidableEq R]`, required by `Finsupp.support`). -/
def pbwBasis {R : Type u} [CommRing R] [DecidableEq R] {d : ℕ} (L : FreeLieStruct R d) :
    Module.Basis (PBWMonomial d) R (PBWEnvAlg L) :=
  Module.Basis.ofRepr
    { toFun := pbwToFinsupp L
      invFun := pbwOfFinsupp L
      map_add' := pbwToFinsupp_add L
      map_smul' := pbwToFinsupp_smul L
      left_inv := pbwOfFinsupp_toFinsupp L
      right_inv := pbwToFinsupp_ofFinsupp L }

/-- Coordinate representation of `pbwBasis L` agrees with `pbwCoeff L`. -/
@[simp] theorem pbwBasis_repr_apply {R : Type u} [CommRing R] [DecidableEq R] {d : ℕ}
    (L : FreeLieStruct R d) (a : PBWEnvAlg L) (w : PBWMonomial d) :
    (pbwBasis L).repr a w = pbwCoeff L w a :=
  pbwToFinsupp_apply L a w

/-- The `w`-th basis vector of `pbwBasis L` is `pbwMonomialElem L w`. -/
@[simp] theorem pbwBasis_apply {R : Type u} [CommRing R] [DecidableEq R] {d : ℕ}
    (L : FreeLieStruct R d) (w : PBWMonomial d) :
    pbwBasis L w = pbwMonomialElem L w := by
  ext u
  rw [← pbwBasis_repr_apply, Module.Basis.repr_self, Finsupp.single_apply,
    pbwCoeff_pbwMonomialElem]

/-- Linear independence of the PBW ordered monomials for any finite-rank free `R`-Lie algebra
over an arbitrary commutative ring `R` (no `[DecidableEq R]`). -/
theorem pbwMonomialElem_linearIndependent {R : Type u} [CommRing R] {d : ℕ}
    (L : FreeLieStruct R d) :
    LinearIndependent R (pbwMonomialElem L) := by
  classical
  have hfn : (pbwBasis L : PBWMonomial d → PBWEnvAlg L) = pbwMonomialElem L :=
    funext (pbwBasis_apply L)
  rw [← hfn]
  exact (pbwBasis L).linearIndependent

/-- The PBW ordered monomials span `PBWEnvAlg L` over any commutative ring `R`. -/
theorem pbwMonomialElem_span_top {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d) :
    Submodule.span R (Set.range (pbwMonomialElem L)) = ⊤ := by
  classical
  have hfn : (pbwBasis L : PBWMonomial d → PBWEnvAlg L) = pbwMonomialElem L :=
    funext (pbwBasis_apply L)
  rw [← hfn]
  exact (pbwBasis L).span_eq

/-- H. Poincaré (1900), G. Birkhoff (1937), and E. Witt's (1937) free `R`-module basis theorem
for finite-rank free `R`-Lie algebras over every commutative ring `R` (including `char 2` and
`ZMod 4`; see `pbwBasis` for the computable constructor under `[DecidableEq R]`). -/
theorem exists_pbwBasis {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d) :
    ∃ B : Module.Basis (PBWMonomial d) R (PBWEnvAlg L),
      (∀ w : PBWMonomial d, B w = pbwMonomialElem L w) ∧
        ∀ (a : PBWEnvAlg L) (w : PBWMonomial d), B.repr a w = pbwCoeff L w a := by
  classical
  exact ⟨pbwBasis L, pbwBasis_apply L, pbwBasis_repr_apply L⟩

/-! #### Bridge to Mathlib's `UniversalEnvelopingAlgebra` -/

section UniversalEnvelopingBridge

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Computable `R`-algebra isomorphism between Mathlib's `UniversalEnvelopingAlgebra R L` and
`PBWEnvAlg (FreeLieStruct.ofLinearEquiv e)` for any finite-rank free `R`-Lie algebra
`e : L ≃ₗ[R] (Fin d → R)`. -/
def universalEnvelopingEquivPBW {R : Type u} [CommRing R] {L : Type v}
    [LieRing L] [LieAlgebra R L] {d : ℕ} (e : L ≃ₗ[R] (Fin d → R)) :
    UniversalEnvelopingAlgebra R L ≃ₐ[R] PBWEnvAlg (FreeLieStruct.ofLinearEquiv e) :=
  let L' := FreeLieStruct.ofLinearEquiv e
  let fLie : L →ₗ⁅R⁆ PBWEnvAlg L' :=
    { (pbwEmbed L').comp e.toLinearMap with
      map_lie' := fun {x y} => by
        change pbwEmbed L' (e ⁅x, y⁆) = pbwEmbed L' (e x) * pbwEmbed L' (e y) -
          pbwEmbed L' (e y) * pbwEmbed L' (e x)
        rw [← lieBracketVec_ofLinearEquiv e x y, pbwEmbed_lieBracketVec] }
  let fwd : UniversalEnvelopingAlgebra R L →ₐ[R] PBWEnvAlg L' :=
    UniversalEnvelopingAlgebra.lift R fLie
  let gLin : (Fin d → R) →ₗ[R] UniversalEnvelopingAlgebra R L :=
    (UniversalEnvelopingAlgebra.ι R).toLinearMap.comp e.symm.toLinearMap
  let hg : ∀ u v : Fin d → R, gLin (lieBracketVec L' u v) = gLin u * gLin v - gLin v * gLin u :=
    fun u v => by
      have hbr : lieBracketVec L' u v = e ⁅e.symm u, e.symm v⁆ := by
        simpa using lieBracketVec_ofLinearEquiv e (e.symm u) (e.symm v)
      change UniversalEnvelopingAlgebra.ι R (e.symm (lieBracketVec L' u v)) =
        UniversalEnvelopingAlgebra.ι R (e.symm u) * UniversalEnvelopingAlgebra.ι R (e.symm v) -
          UniversalEnvelopingAlgebra.ι R (e.symm v) * UniversalEnvelopingAlgebra.ι R (e.symm u)
      rw [hbr, LinearEquiv.symm_apply_apply]
      exact (UniversalEnvelopingAlgebra.ι R).map_lie (e.symm u) (e.symm v)
  let inv : PBWEnvAlg L' →ₐ[R] UniversalEnvelopingAlgebra R L := pbwLift L' gLin hg
  AlgEquiv.ofAlgHom fwd inv
    (by
      obtain ⟨F, hF, huniq⟩ := pbwEnvAlg_universal L' (pbwEmbed L') (pbwEmbed_lieBracketVec L')
      have h1 : fwd.comp inv = F := huniq (fwd.comp inv) fun u => by
        change fwd (inv (pbwEmbed L' u)) = pbwEmbed L' u
        rw [pbwLift_pbwEmbed]
        change UniversalEnvelopingAlgebra.lift R fLie (UniversalEnvelopingAlgebra.ι R (e.symm u)) =
          pbwEmbed L' u
        rw [UniversalEnvelopingAlgebra.lift_ι_apply]
        change pbwEmbed L' (e (e.symm u)) = pbwEmbed L' u
        rw [LinearEquiv.apply_symm_apply]
      have h2 : AlgHom.id R (PBWEnvAlg L') = F := huniq (AlgHom.id R (PBWEnvAlg L')) fun _ => rfl
      exact h1.trans h2.symm)
    (by
      apply UniversalEnvelopingAlgebra.hom_ext
      ext x
      change inv (fwd (UniversalEnvelopingAlgebra.ι R x)) = UniversalEnvelopingAlgebra.ι R x
      change inv (UniversalEnvelopingAlgebra.lift R fLie (UniversalEnvelopingAlgebra.ι R x)) =
        UniversalEnvelopingAlgebra.ι R x
      rw [UniversalEnvelopingAlgebra.lift_ι_apply]
      change pbwLift L' gLin hg (pbwEmbed L' (e x)) = UniversalEnvelopingAlgebra.ι R x
      rw [pbwLift_pbwEmbed]
      change UniversalEnvelopingAlgebra.ι R (e.symm (e x)) = UniversalEnvelopingAlgebra.ι R x
      rw [LinearEquiv.symm_apply_apply])

/-- `universalEnvelopingEquivPBW e` intertwines `UniversalEnvelopingAlgebra.ι R` with `pbwEmbed`. -/
theorem universalEnvelopingEquivPBW_ι {R : Type u} [CommRing R] {L : Type v}
    [LieRing L] [LieAlgebra R L] {d : ℕ} (e : L ≃ₗ[R] (Fin d → R)) (x : L) :
    universalEnvelopingEquivPBW e (UniversalEnvelopingAlgebra.ι R x) =
      pbwEmbed (FreeLieStruct.ofLinearEquiv e) (e x) :=
  UniversalEnvelopingAlgebra.lift_ι_apply R _ x

/-- The inverse of `universalEnvelopingEquivPBW e` intertwines `pbwEmbed` with
`UniversalEnvelopingAlgebra.ι R`. -/
theorem universalEnvelopingEquivPBW_symm_pbwEmbed {R : Type u} [CommRing R] {L : Type v}
    [LieRing L] [LieAlgebra R L] {d : ℕ} (e : L ≃ₗ[R] (Fin d → R)) (u : Fin d → R) :
    (universalEnvelopingEquivPBW e).symm (pbwEmbed (FreeLieStruct.ofLinearEquiv e) u) =
      UniversalEnvelopingAlgebra.ι R (e.symm u) := by
  apply (universalEnvelopingEquivPBW e).injective
  rw [AlgEquiv.apply_symm_apply, universalEnvelopingEquivPBW_ι, LinearEquiv.apply_symm_apply]

end UniversalEnvelopingBridge

/-- Ordered PBW monomial `ι(b_{i_1}) ⋯ ι(b_{i_m})` in Mathlib's `UniversalEnvelopingAlgebra R L`
associated to `e : L ≃ₗ[R] (Fin d → R)`. -/
@[expose] def universalEnvelopingPBWMonomial {R : Type u} [CommRing R] {L : Type v}
    [LieRing L] [LieAlgebra R L] {d : ℕ} (e : L ≃ₗ[R] (Fin d → R)) (w : PBWMonomial d) :
    UniversalEnvelopingAlgebra R L :=
  (w.val.map fun i =>
    UniversalEnvelopingAlgebra.ι R (e.symm (fun j => if j = i then 1 else 0))).prod

/-- `universalEnvelopingEquivPBW e` sends `universalEnvelopingPBWMonomial e w` to
`pbwMonomialElem (FreeLieStruct.ofLinearEquiv e) w`. -/
@[simp] theorem universalEnvelopingEquivPBW_pbwMonomial {R : Type u} [CommRing R] {L : Type v}
    [LieRing L] [LieAlgebra R L] {d : ℕ} (e : L ≃ₗ[R] (Fin d → R)) (w : PBWMonomial d) :
    universalEnvelopingEquivPBW e (universalEnvelopingPBWMonomial e w) =
      pbwMonomialElem (FreeLieStruct.ofLinearEquiv e) w := by
  rw [universalEnvelopingPBWMonomial, map_list_prod, List.map_map, pbwMonomialElem_eq_list_prod]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  rw [Function.comp_apply, universalEnvelopingEquivPBW_ι, LinearEquiv.apply_symm_apply]
  rfl

/-- **PBW Injectivity on Mathlib's `UniversalEnvelopingAlgebra`:** for any finite-rank free
`R`-Lie algebra `e : L ≃ₗ[R] (Fin d → R)` over any commutative ring `R`, the canonical map
`UniversalEnvelopingAlgebra.ι R` is injective. -/
theorem universalEnvelopingAlgebra_ι_injective {R : Type u} [CommRing R] {L : Type v}
    [LieRing L] [LieAlgebra R L] {d : ℕ} (e : L ≃ₗ[R] (Fin d → R)) :
    Function.Injective (UniversalEnvelopingAlgebra.ι R (L := L)) := fun x y hxy => by
  have h := congrArg (universalEnvelopingEquivPBW e) hxy
  rw [universalEnvelopingEquivPBW_ι, universalEnvelopingEquivPBW_ι] at h
  exact e.injective (pbwEmbed_injective (FreeLieStruct.ofLinearEquiv e) h)

/-- **PBW Injectivity on Mathlib's `UniversalEnvelopingAlgebra`** from a finite `Module.Basis`. -/
theorem universalEnvelopingAlgebra_ι_injective_of_basis {R : Type u} [CommRing R] {L : Type v}
    [LieRing L] [LieAlgebra R L] {d : ℕ} (B : Module.Basis (Fin d) R L) :
    Function.Injective (UniversalEnvelopingAlgebra.ι R (L := L)) :=
  universalEnvelopingAlgebra_ι_injective B.equivFun

/-- Computable PBW ordered-monomial `R`-module basis of Mathlib's `UniversalEnvelopingAlgebra R L`
for any finite-rank free `R`-Lie algebra `e : L ≃ₗ[R] (Fin d → R)` with `[DecidableEq R]`. -/
def universalEnvelopingPBWBasis {R : Type u} [CommRing R] [DecidableEq R] {L : Type v}
    [LieRing L] [LieAlgebra R L] {d : ℕ} (e : L ≃ₗ[R] (Fin d → R)) :
    Module.Basis (PBWMonomial d) R (UniversalEnvelopingAlgebra R L) :=
  let eqv := universalEnvelopingEquivPBW e
  Module.Basis.ofRepr
    { toFun := fun a => pbwToFinsupp (FreeLieStruct.ofLinearEquiv e) (eqv a)
      invFun := fun g => eqv.symm (pbwOfFinsupp (FreeLieStruct.ofLinearEquiv e) g)
      map_add' := fun a b => by rw [map_add, pbwToFinsupp_add]
      map_smul' := fun r a => by rw [map_smul, pbwToFinsupp_smul]; rfl
      left_inv := fun a => by dsimp only; rw [pbwOfFinsupp_toFinsupp, AlgEquiv.symm_apply_apply]
      right_inv := fun g => by dsimp only; rw [AlgEquiv.apply_symm_apply, pbwToFinsupp_ofFinsupp] }

/-- The `w`-th basis vector of `universalEnvelopingPBWBasis e` is
`universalEnvelopingPBWMonomial e w`. -/
@[simp] theorem universalEnvelopingPBWBasis_apply {R : Type u} [CommRing R] [DecidableEq R]
    {L : Type v} [LieRing L] [LieAlgebra R L] {d : ℕ} (e : L ≃ₗ[R] (Fin d → R))
    (w : PBWMonomial d) :
    universalEnvelopingPBWBasis e w = universalEnvelopingPBWMonomial e w := by
  have hrepr (x : UniversalEnvelopingAlgebra R L) :
      (universalEnvelopingPBWBasis e).repr x =
        pbwToFinsupp (FreeLieStruct.ofLinearEquiv e) (universalEnvelopingEquivPBW e x) := rfl
  apply (universalEnvelopingPBWBasis e).repr.injective
  rw [Module.Basis.repr_self, hrepr]
  ext u
  rw [pbwToFinsupp_apply, universalEnvelopingEquivPBW_pbwMonomial, pbwCoeff_pbwMonomialElem,
    Finsupp.single_apply]

/-- Linear independence of the PBW ordered monomials in Mathlib's `UniversalEnvelopingAlgebra R L`
over every commutative ring `R`. -/
theorem universalEnvelopingPBWMonomial_linearIndependent {R : Type u} [CommRing R] {L : Type v}
    [LieRing L] [LieAlgebra R L] {d : ℕ} (e : L ≃ₗ[R] (Fin d → R)) :
    LinearIndependent R (universalEnvelopingPBWMonomial e) := by
  classical
  have hfn : (universalEnvelopingPBWBasis e : PBWMonomial d → UniversalEnvelopingAlgebra R L) =
      universalEnvelopingPBWMonomial e :=
    funext (universalEnvelopingPBWBasis_apply e)
  rw [← hfn]
  exact (universalEnvelopingPBWBasis e).linearIndependent

/-- The PBW ordered monomials span Mathlib's `UniversalEnvelopingAlgebra R L` over every
commutative ring `R`. -/
theorem universalEnvelopingPBWMonomial_span_top {R : Type u} [CommRing R] {L : Type v}
    [LieRing L] [LieAlgebra R L] {d : ℕ} (e : L ≃ₗ[R] (Fin d → R)) :
    Submodule.span R (Set.range (universalEnvelopingPBWMonomial e)) = ⊤ := by
  classical
  have hfn : (universalEnvelopingPBWBasis e : PBWMonomial d → UniversalEnvelopingAlgebra R L) =
      universalEnvelopingPBWMonomial e :=
    funext (universalEnvelopingPBWBasis_apply e)
  rw [← hfn]
  exact (universalEnvelopingPBWBasis e).span_eq

/-- Existence of a PBW ordered-monomial `Module.Basis` of Mathlib's `UniversalEnvelopingAlgebra R L`
for any finite-rank free `R`-Lie algebra `e : L ≃ₗ[R] (Fin d → R)` over any commutative ring `R`. -/
theorem exists_universalEnvelopingPBWBasis {R : Type u} [CommRing R] {L : Type v}
    [LieRing L] [LieAlgebra R L] {d : ℕ} (e : L ≃ₗ[R] (Fin d → R)) :
    ∃ B : Module.Basis (PBWMonomial d) R (UniversalEnvelopingAlgebra R L),
      ∀ w : PBWMonomial d, B w = universalEnvelopingPBWMonomial e w := by
  classical
  exact ⟨universalEnvelopingPBWBasis e, universalEnvelopingPBWBasis_apply e⟩

/-! #### Filtered and graded free isomorphisms and commutator degree drop -/

/-- Degree-`≤ k` PBW filtration submodule `U_{≤ k}(L) ≤ PBWEnvAlg L`. -/
def pbwFilteredSubmod {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d) (k : ℕ) :
    Submodule R (PBWEnvAlg L) where
  carrier := {a : PBWEnvAlg L | ∀ w : PBWMonomial d, k < (pbwList w).length → pbwCoeff L w a = 0}
  zero_mem' w _ := map_zero (pbwCoeff L w)
  add_mem' ha hb w hw := by rw [map_add, ha w hw, hb w hw, add_zero]
  smul_mem' r _ ha w hw := by rw [map_smul, ha w hw, smul_zero]

/-- Computable `R`-linear isomorphism identifying `pbwFilteredSubmod L k` with
`PBWMonomialLe d k → R`. -/
def pbwFilteredEquiv {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d) (k : ℕ) :
    pbwFilteredSubmod L k ≃ₗ[R] (PBWMonomialLe d k → R) where
  toFun x w := pbwCoeff L (pbwLeMon w) x.val
  map_add' _ _ := funext fun w => map_add (pbwCoeff L (pbwLeMon w)) _ _
  map_smul' r _ := funext fun w => map_smul (pbwCoeff L (pbwLeMon w)) r _
  invFun g := ⟨pbwMk L k g, fun w hw => by
    change pbwCoeffFun L w (pbwMk L k g) = 0
    rw [pbwCoeffFun_mk]
    have hnot : ¬ (pbwList w).length ≤ k := not_le_of_gt hw
    simp only [hnot, ↓reduceDIte]⟩
  left_inv x := Subtype.ext (pbwEnvAlg_ext fun w => by
    change pbwCoeffFun L w (pbwMk L k fun u => pbwCoeff L (pbwLeMon u) x.val) =
      pbwCoeffFun L w x.val
    rw [pbwCoeffFun_mk]
    split_ifs with h
    · rfl
    · exact (x.property w (lt_of_not_ge h)).symm)
  right_inv g := funext fun w => by
    change pbwCoeffFun L (pbwLeMon w) (pbwMk L k g) = g w
    rw [pbwCoeffFun_mk]
    have hw : (pbwList (pbwLeMon w)).length ≤ k := pbwLeProp w
    simp only [hw, ↓reduceDIte]
    rfl

/-- Computable `R`-linear isomorphism identifying the `(r + 1)`-th associated graded piece
`U_{≤ r + 1}(L) / U_{≤ r}(L)` with `PBWMonomialDeg d (r + 1) → R`. -/
def pbwGradedSuccEquiv {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d) (r : ℕ) :
    (pbwFilteredSubmod L (r + 1) ⧸
      (pbwFilteredSubmod L r).comap (pbwFilteredSubmod L (r + 1)).subtype) ≃ₗ[R]
      (PBWMonomialDeg d (r + 1) → R) :=
  let toLin : pbwFilteredSubmod L (r + 1) →ₗ[R] (PBWMonomialDeg d (r + 1) → R) :=
    { toFun := fun x w => pbwCoeff L (pbwDegMon w) x.val
      map_add' := fun _ _ => funext fun w => map_add (pbwCoeff L (pbwDegMon w)) _ _
      map_smul' := fun c _ => funext fun w => map_smul (pbwCoeff L (pbwDegMon w)) c _ }
  let fwd := Submodule.liftQ
    ((pbwFilteredSubmod L r).comap (pbwFilteredSubmod L (r + 1)).subtype) toLin
    (fun x hx => by
      rw [LinearMap.mem_ker]
      funext w
      exact hx (pbwDegMon w) (by rw [pbwDegProp w]; exact Nat.lt_succ_self r))
  { toLinearMap := fwd
    invFun := fun g =>
      Submodule.Quotient.mk ⟨pbwMk L (r + 1) fun u =>
          if hu : (pbwList (pbwLeMon u)).length = r + 1 then
            g (pbwMkDeg (pbwLeMon u) hu)
          else 0,
        fun w hw => by
          change pbwCoeffFun L w (pbwMk L (r + 1) _) = 0
          rw [pbwCoeffFun_mk]
          have hnot : ¬ (pbwList w).length ≤ r + 1 := not_le_of_gt hw
          simp only [hnot, ↓reduceDIte]⟩
    left_inv := fun q => Quotient.inductionOn q fun x => by
      symm
      change Submodule.Quotient.mk x = Submodule.Quotient.mk _
      rw [Submodule.Quotient.eq]
      intro w hw
      change pbwCoeff L w (x.val - pbwMk L (r + 1) _) = 0
      rw [map_sub]
      change pbwCoeff L w x.val - pbwCoeffFun L w (pbwMk L (r + 1) _) = 0
      rw [pbwCoeffFun_mk]
      by_cases hw1 : (pbwList w).length ≤ r + 1
      · have hweq : (pbwList w).length = r + 1 := by omega
        simp only [hw1, ↓reduceDIte]
        change pbwCoeff L w x.val -
          (if hu : (pbwList w).length = r + 1 then pbwCoeff L w x.val else 0) = 0
        simp only [hweq, ↓reduceDIte, sub_self]
      · simp only [hw1, ↓reduceDIte, x.property w (lt_of_not_ge hw1), sub_zero]
    right_inv := fun g => funext fun w => by
      change pbwCoeffFun L (pbwDegMon w) (pbwMk L (r + 1) _) = g w
      rw [pbwCoeffFun_mk]
      have hw1 : (pbwList (pbwDegMon w)).length ≤ r + 1 := le_of_eq (pbwDegProp w)
      have hweq : (pbwList (pbwDegMon w)).length = r + 1 := pbwDegProp w
      simp only [hw1, ↓reduceDIte]
      change (if hu : (pbwList (pbwDegMon w)).length = r + 1 then
          g (pbwMkDeg (pbwDegMon w) hu) else 0) = g w
      simp only [hweq, ↓reduceDIte]
      rfl }

private theorem pbwFiltered_eq_mk {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    {k : ℕ} {a : PBWEnvAlg L} (ha : a ∈ pbwFilteredSubmod L k) :
    a = pbwMk L k (fun u => pbwCoeff L (pbwLeMon u) a) :=
  pbwEnvAlg_ext fun w => by
    change pbwCoeff L w a = pbwCoeffFun L w (pbwMk L k _)
    rw [pbwCoeffFun_mk]
    split_ifs with h
    · rfl
    · exact ha w (lt_of_not_ge h)

private theorem pbwFiltered_mul_mem {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d)
    {p q : ℕ} {a b : PBWEnvAlg L} (ha : a ∈ pbwFilteredSubmod L p)
    (hb : b ∈ pbwFilteredSubmod L q) :
    a * b ∈ pbwFilteredSubmod L (p + q) := by
  have ha_eq : a = ∑ u : PBWMonomialLe d p, pbwCoeff L (pbwLeMon u) a •
      pbwMonomialElem L (pbwLeMon u) :=
    (pbwFiltered_eq_mk L ha).trans (pbwEnvAlg_eq_sum_monomial_alg L p _)
  have hrho_mem : ∀ (k : ℕ) (x : Fin d) (c : PBWEnvAlg L),
      c ∈ pbwFilteredSubmod L k → pbwGen L x * c ∈ pbwFilteredSubmod L (k + 1) := by
    intro k x c hc
    rw [pbwGen_mul_eq_rhoGen, pbwFiltered_eq_mk L hc]
    intro w hw
    change pbwCoeffFun L w (pbwMk L (k + 1) _) = 0
    rw [pbwCoeffFun_mk]
    simp only [not_le_of_gt hw, ↓reduceDIte]
  have hlist_mem : ∀ (u : List (Fin d)) (c : PBWEnvAlg L),
      c ∈ pbwFilteredSubmod L q →
        (u.map (pbwGen L)).prod * c ∈ pbwFilteredSubmod L (u.length + q) := by
    intro u
    induction u with
    | nil => intro c hc; simpa only [List.map_nil, List.prod_nil, one_mul, List.length_nil,
        zero_add] using hc
    | cons x tl ih =>
      intro c hc
      rw [List.map_cons, List.prod_cons, mul_assoc, List.length_cons, Nat.succ_add]
      exact hrho_mem (tl.length + q) x _ (ih c hc)
  have hmono : ∀ {m n : ℕ}, m ≤ n → pbwFilteredSubmod L m ≤ pbwFilteredSubmod L n :=
    fun hmn _ hc w hw => hc w (lt_of_le_of_lt hmn hw)
  rw [ha_eq, Finset.sum_mul]
  exact Submodule.sum_mem _ fun u _ => by
    rw [Algebra.smul_mul_assoc, pbwMonomialElem_eq_list_prod]
    exact Submodule.smul_mem _ _
      (hmono (Nat.add_le_add_right (pbwLeProp u) q) (hlist_mem (pbwList (pbwLeMon u)) b hb))

private theorem pbwFiltered_comm_mem {R : Type u} [CommRing R] {d : ℕ} (L : FreeLieStruct R d) :
    ∀ {p q : ℕ} {a b : PBWEnvAlg L},
      a ∈ pbwFilteredSubmod L p → b ∈ pbwFilteredSubmod L q →
      a * b - b * a ∈ pbwFilteredSubmod L (p + q - 1) := by
  have hmono : ∀ {m n : ℕ}, m ≤ n → pbwFilteredSubmod L m ≤ pbwFilteredSubmod L n :=
    fun hmn _ hc w hw => hc w (lt_of_le_of_lt hmn hw)
  have hmon_mem (u : PBWMonomial d) :
      pbwMonomialElem L u ∈ pbwFilteredSubmod L (pbwList u).length := fun w hw => by
    change pbwCoeffFun L w (pbwMonomialElem L u) = 0
    rw [pbwCoeffFun_monomialElem]
    have hne : u ≠ w := fun h => lt_irrefl _ (h ▸ hw)
    simp only [hne, ↓reduceIte]
  have hgen_mem (i : Fin d) : pbwGen L i ∈ pbwFilteredSubmod L 1 :=
    pbwGen_eq_monomialElem L i ▸ hmon_mem (pbwSingleMon i)
  have hnil_comm (c : PBWEnvAlg L) (k : ℕ) :
      pbwMonomialElem L (pbwNilMon d) * c - c * pbwMonomialElem L (pbwNilMon d) ∈
        pbwFilteredSubmod L k := by
    have h1 : pbwMonomialElem L (pbwNilMon d) = 1 := (pbwOne_eq_monomialElem_nil L).symm
    rw [h1, one_mul, mul_one, sub_self]
    exact Submodule.zero_mem _
  have hcons_eq (x : Fin d) (rest : List (Fin d)) (h : (x :: rest).Pairwise (· ≤ ·)) :
      pbwMonomialElem L (pbwMkMon (x :: rest) h) =
        pbwGen L x * pbwMonomialElem L (pbwMkMon rest (List.pairwise_cons.mp h).right) := by
    rw [pbwMonomialElem_eq_list_prod, pbwMonomialElem_eq_list_prod]
    exact List.prod_cons
  have hcomm_mul (x y z : PBWEnvAlg L) :
      x * (y * z) - (y * z) * x = (x * y - y * x) * z + y * (x * z - z * x) := by
    simp only [sub_mul, mul_sub, mul_assoc]; abel
  have hgen_comm_mon (x : Fin d) (v : PBWMonomial d) :
      pbwGen L x * pbwMonomialElem L v - pbwMonomialElem L v * pbwGen L x ∈
        pbwFilteredSubmod L (pbwList v).length := by
    rcases v with ⟨vl, hvl⟩
    induction vl with
    | nil =>
      rw [← neg_mem_iff, neg_sub]
      exact hnil_comm (pbwGen L x) _
    | cons y rest ih =>
      have hrest : rest.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hvl).right
      change pbwGen L x * pbwMonomialElem L (pbwMkMon (y :: rest) hvl) -
          pbwMonomialElem L (pbwMkMon (y :: rest) hvl) * pbwGen L x ∈
        pbwFilteredSubmod L (y :: rest).length
      rw [hcons_eq y rest hvl, hcomm_mul, List.length_cons, Nat.add_comm rest.length 1]
      refine Submodule.add_mem _ ?_ (pbwFiltered_mul_mem L (hgen_mem y) (ih hrest))
      have hembed_mem : ∀ u : Fin d → R, pbwEmbed L u ∈ pbwFilteredSubmod L 1 := fun u => by
        rw [pbwEmbed_apply]
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (pbwGen_eq_monomialElem L i ▸ hgen_mem i)
      dsimp only [pbwGen]
      rw [← pbwEmbed_lieBracketVec L]
      exact pbwFiltered_mul_mem L (hembed_mem _) (hmon_mem (pbwMkMon rest hrest))
  have hgen_comm (x : Fin d) {q : ℕ} {b : PBWEnvAlg L} (hb : b ∈ pbwFilteredSubmod L q) :
      pbwGen L x * b - b * pbwGen L x ∈ pbwFilteredSubmod L q := by
    have hb_eq : b = ∑ v : PBWMonomialLe d q,
        pbwCoeff L (pbwLeMon v) b • pbwMonomialElem L (pbwLeMon v) :=
      (pbwFiltered_eq_mk L hb).trans (pbwEnvAlg_eq_sum_monomial_alg L q _)
    rw [hb_eq, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun v _ => ?_
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub]
    exact Submodule.smul_mem _ _ (hmono (pbwLeProp v) (hgen_comm_mon x (pbwLeMon v)))
  have hmon_comm : ∀ (ul : List (Fin d)) (hul : ul.Pairwise (· ≤ ·)) {q : ℕ} {b : PBWEnvAlg L},
      b ∈ pbwFilteredSubmod L q → 1 ≤ ul.length + q →
        pbwMonomialElem L (pbwMkMon ul hul) * b - b * pbwMonomialElem L (pbwMkMon ul hul) ∈
          pbwFilteredSubmod L (ul.length + q - 1) := by
    intro ul
    induction ul with
    | nil => intro _ _ b _ _; exact hnil_comm b _
    | cons x rest ih =>
      intro hul q b hb _
      have hrest : rest.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hul).right
      have hcomm_l : (pbwGen L x * pbwMonomialElem L (pbwMkMon rest hrest)) * b -
          b * (pbwGen L x * pbwMonomialElem L (pbwMkMon rest hrest)) =
          pbwGen L x * (pbwMonomialElem L (pbwMkMon rest hrest) * b -
            b * pbwMonomialElem L (pbwMkMon rest hrest)) +
          (pbwGen L x * b - b * pbwGen L x) * pbwMonomialElem L (pbwMkMon rest hrest) := by
        simp only [sub_mul, mul_sub, mul_assoc]; abel
      rw [hcons_eq x rest hul, hcomm_l,
        show (x :: rest).length + q - 1 = rest.length + q by rw [List.length_cons]; omega]
      refine Submodule.add_mem _ ?_ (hmono (by rw [pbwList_mkMon]; omega)
        (pbwFiltered_mul_mem L (hgen_comm x hb) (hmon_mem (pbwMkMon rest hrest))))
      rcases Nat.eq_zero_or_pos (rest.length + q) with hz | hpos
      · have hr0 : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hr0
        have h1 : pbwMonomialElem L (pbwMkMon [] hrest) = 1 :=
          (pbwOne_eq_monomialElem_nil L).symm
        rw [h1, one_mul, mul_one, sub_self, mul_zero]
        exact Submodule.zero_mem _
      · exact hmono (by omega) (pbwFiltered_mul_mem L (hgen_mem x) (ih hrest hb hpos))
  intro p q a b ha hb
  have ha_eq : a = ∑ u : PBWMonomialLe d p,
      pbwCoeff L (pbwLeMon u) a • pbwMonomialElem L (pbwLeMon u) :=
    (pbwFiltered_eq_mk L ha).trans (pbwEnvAlg_eq_sum_monomial_alg L p _)
  rw [ha_eq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun u _ => ?_
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_sub]
  rcases Nat.eq_zero_or_pos ((pbwList (pbwLeMon u)).length + q) with hz | hpos
  · have hu0 : pbwLeMon u = pbwNilMon d :=
      pbwMon_ext (List.eq_nil_of_length_eq_zero (by omega))
    rw [hu0]
    exact Submodule.smul_mem _ _ (hnil_comm b _)
  · exact Submodule.smul_mem _ _
      (hmono (by have := pbwLeProp u; omega)
        (hmon_comm (pbwList (pbwLeMon u)) (pbwPairwise (pbwLeMon u)) hb hpos))

/-- Membership characterization of the degree-`≤ k` PBW filtration submodule `U_{≤ k}(L)`. -/
@[simp] theorem mem_pbwFilteredSubmod_iff {R : Type u} [CommRing R] {d : ℕ}
    (L : FreeLieStruct R d) (k : ℕ) (a : PBWEnvAlg L) :
    a ∈ pbwFilteredSubmod L k ↔ ∀ w : PBWMonomial d, k < w.val.length → pbwCoeff L w a = 0 :=
  Iff.rfl

/-- Evaluation of `pbwFilteredEquiv L k` extracts PBW coefficients. -/
@[simp] theorem pbwFilteredEquiv_apply {R : Type u} [CommRing R] {d : ℕ}
    (L : FreeLieStruct R d) (k : ℕ) (x : pbwFilteredSubmod L k) (w : PBWMonomialLe d k) :
    pbwFilteredEquiv L k x w = pbwCoeff L w.val x.val := by
  rfl

/-- Evaluation of `pbwGradedSuccEquiv L k` on a coset extracts homogeneous degree-`(k + 1)`
PBW coefficients. -/
@[simp] theorem pbwGradedSuccEquiv_mk_apply {R : Type u} [CommRing R] {d : ℕ}
    (L : FreeLieStruct R d) (k : ℕ) (x : pbwFilteredSubmod L (k + 1))
    (w : PBWMonomialDeg d (k + 1)) :
    pbwGradedSuccEquiv L k (Submodule.Quotient.mk x) w = pbwCoeff L w.val x.val := by
  rfl

/-- Every standard generator `pbwGen L i` lies in the degree-`≤ 1` PBW filtration piece. -/
theorem pbwGen_mem_pbwFilteredSubmod {R : Type u} [CommRing R] {d : ℕ}
    (L : FreeLieStruct R d) (i : Fin d) :
    pbwGen L i ∈ pbwFilteredSubmod L 1 := by
  rw [mem_pbwFilteredSubmod_iff, pbwGen_eq_monomialElem]
  intro w hw
  rw [pbwCoeff_pbwMonomialElem]
  have hne : pbwSingleMon i ≠ w := fun h => by
    rw [← h] at hw
    simp [pbwSingleMon] at hw
  simp [hne]

/-- Filtered multiplication law `U_{≤ p}(L) · U_{≤ q}(L) ⊆ U_{≤ p + q}(L)`. -/
theorem pbwFilteredSubmod_mul_mem {R : Type u} [CommRing R] {d : ℕ} {L : FreeLieStruct R d}
    {p q : ℕ} {a b : PBWEnvAlg L} (ha : a ∈ pbwFilteredSubmod L p)
    (hb : b ∈ pbwFilteredSubmod L q) :
    a * b ∈ pbwFilteredSubmod L (p + q) :=
  pbwFiltered_mul_mem L ha hb

/-- Commutator degree drop `[U_{≤ p}(L), U_{≤ q}(L)] ⊆ U_{≤ p + q - 1}(L)` (commutativity of the
associated graded algebra `gr U(L)`, valid for all `p, q : ℕ` including `p = q = 0`). -/
theorem pbwFilteredSubmod_comm_mem {R : Type u} [CommRing R] {d : ℕ} {L : FreeLieStruct R d}
    {p q : ℕ} {a b : PBWEnvAlg L} (ha : a ∈ pbwFilteredSubmod L p)
    (hb : b ∈ pbwFilteredSubmod L q) :
    a * b - b * a ∈ pbwFilteredSubmod L (p + q - 1) :=
  pbwFiltered_comm_mem L ha hb

/-! #### Concrete `3`-dimensional Heisenberg and `sl_2(R)` realizations -/

/-- Computable `3`-dimensional Heisenberg Lie algebra `heis_3(R)` on `e_0 = x, e_1 = y, e_2 = z`
with `[x, y] = z`, `[y, x] = -z`, and `z` central, over any `[CommRing R]`. -/
@[expose] def heisenbergLieStruct (R : Type u) [CommRing R] : FreeLieStruct R 3 where
  structConst i j k :=
    if i = 0 ∧ j = 1 ∧ k = 2 then 1
    else if i = 1 ∧ j = 0 ∧ k = 2 then -1
    else 0
  alt i k := by fin_cases i <;> fin_cases k <;> simp
  skew i j k := by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp
  jacobi i j k r := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases r <;> simp

/-- Structure-constant defining equation for `heisenbergLieStruct R`. -/
@[simp] theorem heisenbergLieStruct_structConst (R : Type u) [CommRing R] (i j k : Fin 3) :
    (heisenbergLieStruct R).structConst i j k =
      if i = 0 ∧ j = 1 ∧ k = 2 then 1
      else if i = 1 ∧ j = 0 ∧ k = 2 then -1
      else 0 :=
  rfl

/-- Computable `3`-dimensional Chevalley-basis `sl_2(R)` Lie algebra on `e_0 = e, e_1 = h, e_2 = f`
with `[h, e] = 2 e`, `[h, f] = -2 f`, and `[e, f] = h`, over any `[CommRing R]`. -/
@[expose] def sl2LieStruct (R : Type u) [CommRing R] : FreeLieStruct R 3 where
  structConst i j k :=
    if i = 1 ∧ j = 0 ∧ k = 0 then 2
    else if i = 0 ∧ j = 1 ∧ k = 0 then -2
    else if i = 1 ∧ j = 2 ∧ k = 2 then -2
    else if i = 2 ∧ j = 1 ∧ k = 2 then 2
    else if i = 0 ∧ j = 2 ∧ k = 1 then 1
    else if i = 2 ∧ j = 0 ∧ k = 1 then -1
    else 0
  alt i k := by fin_cases i <;> fin_cases k <;> simp
  skew i j k := by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp
  jacobi i j k r := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases r <;> simp

/-- Structure-constant defining equation for `sl2LieStruct R`. -/
@[simp] theorem sl2LieStruct_structConst (R : Type u) [CommRing R] (i j k : Fin 3) :
    (sl2LieStruct R).structConst i j k =
      if i = 1 ∧ j = 0 ∧ k = 0 then 2
      else if i = 0 ∧ j = 1 ∧ k = 0 then -2
      else if i = 1 ∧ j = 2 ∧ k = 2 then -2
      else if i = 2 ∧ j = 1 ∧ k = 2 then 2
      else if i = 0 ∧ j = 2 ∧ k = 1 then 1
      else if i = 2 ∧ j = 0 ∧ k = 1 then -1
      else 0 :=
  rfl

/-- Integral quadratic Casimir element `C = 2 (e f + f e) + h ^ 2 ∈ U(sl_2(R))` (no `1 / 2`). -/
@[expose] def sl2IntegralCasimir (R : Type u) [CommRing R] : PBWEnvAlg (sl2LieStruct R) :=
  let e := pbwGen (sl2LieStruct R) 0
  let h := pbwGen (sl2LieStruct R) 1
  let f := pbwGen (sl2LieStruct R) 2
  2 • (e * f + f * e) + h ^ 2

private theorem pbw_central_of_comm_gens {R : Type u} [CommRing R] {d : ℕ}
    (L : FreeLieStruct R d) (c : PBWEnvAlg L) (hc : ∀ i : Fin d, c * pbwGen L i = pbwGen L i * c)
    (a : PBWEnvAlg L) : c * a = a * c :=
  pbwEnvAlg_ind_gen L (fun x => c * x = x * c)
    (by rw [mul_zero, zero_mul]) (by rw [mul_one, one_mul])
    (fun _ _ ha hb => by rw [mul_add, add_mul, ha, hb])
    (fun _ _ ha => by rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ha])
    (fun i _ ha => by rw [← mul_assoc, hc i, mul_assoc, ha, mul_assoc]) a

private theorem pbwGen_comm_fin3 {R : Type u} [CommRing R] (L : FreeLieStruct R 3) (i j : Fin 3) :
    pbwGen L i * pbwGen L j - pbwGen L j * pbwGen L i =
      L.structConst i j 0 • pbwGen L 0 + L.structConst i j 1 • pbwGen L 1 +
        L.structConst i j 2 • pbwGen L 2 := by
  have h1 := pbwEmbed_lieBracketVec L
    (fun r => if r = i then 1 else 0) (fun r => if r = j then 1 else 0)
  change pbwEmbed L (fun r => if r = i then 1 else 0) *
      pbwEmbed L (fun r => if r = j then 1 else 0) -
    pbwEmbed L (fun r => if r = j then 1 else 0) *
      pbwEmbed L (fun r => if r = i then 1 else 0) = _
  rw [← h1, pbwEmbed_apply, Fin.sum_univ_three]
  have hcoeff (k : Fin 3) :
      lieBracketVec L (fun r => if r = i then 1 else 0) (fun r => if r = j then 1 else 0) k =
        L.structConst i j k := by
    simp only [lieBracketVec]
    rw [Fintype.sum_eq_single i fun a ha =>
          Finset.sum_eq_zero fun _ _ => by simp only [ha, ↓reduceIte, zero_mul],
      Fintype.sum_eq_single j fun b hb => by simp only [hb, ↓reduceIte, mul_zero, zero_mul]]
    simp only [↓reduceIte, one_mul]
  simp only [hcoeff, ← pbwGen_eq_monomialElem]

/-- Heisenberg commutation relation `x * y - y * x = z` in `U(heis_3(R))`. -/
theorem heisenberg_pbw_comm (R : Type u) [CommRing R] :
    pbwGen (heisenbergLieStruct R) 0 * pbwGen (heisenbergLieStruct R) 1 -
      pbwGen (heisenbergLieStruct R) 1 * pbwGen (heisenbergLieStruct R) 0 =
        pbwGen (heisenbergLieStruct R) 2 := by
  have h0 := pbwGen_comm_fin3 (heisenbergLieStruct R) 0 1
  simp only [heisenbergLieStruct_structConst, true_and, ↓reduceIte,
    Fin.reduceEq, and_false, zero_smul, one_smul, zero_add] at h0
  exact h0

/-- Centrality of `z` in `U(heis_3(R))` over every commutative ring `R`. -/
theorem heisenberg_pbw_center (R : Type u) [CommRing R] (a : PBWEnvAlg (heisenbergLieStruct R)) :
    pbwGen (heisenbergLieStruct R) 2 * a = a * pbwGen (heisenbergLieStruct R) 2 := by
  refine pbw_central_of_comm_gens (heisenbergLieStruct R) (pbwGen (heisenbergLieStruct R) 2)
    (fun i => ?_) a
  fin_cases i
  · have h0 := pbwGen_comm_fin3 (heisenbergLieStruct R) 2 0
    simp only [heisenbergLieStruct_structConst, Fin.isValue, Fin.reduceEq, false_and, ↓reduceIte,
      zero_smul, add_zero] at h0
    exact sub_eq_zero.mp h0
  · have h0 := pbwGen_comm_fin3 (heisenbergLieStruct R) 2 1
    simp only [heisenbergLieStruct_structConst, Fin.isValue, Fin.reduceEq, false_and, ↓reduceIte,
      zero_smul, add_zero] at h0
    exact sub_eq_zero.mp h0
  · rfl

/-- Chevalley relation `h * e - e * h = 2 • e` in `U(sl_2(R))`. -/
theorem sl2_pbw_he (R : Type u) [CommRing R] :
    pbwGen (sl2LieStruct R) 1 * pbwGen (sl2LieStruct R) 0 -
      pbwGen (sl2LieStruct R) 0 * pbwGen (sl2LieStruct R) 1 =
        2 • pbwGen (sl2LieStruct R) 0 := by
  have h0 := pbwGen_comm_fin3 (sl2LieStruct R) 1 0
  simp only [sl2LieStruct_structConst, Fin.isValue, true_and, ↓reduceIte,
    Fin.reduceEq, and_false, false_and, zero_smul, add_zero] at h0
  rw [h0, two_smul, two_smul]

/-- Chevalley relation `h * f - f * h = -(2 • f)` in `U(sl_2(R))`. -/
theorem sl2_pbw_hf (R : Type u) [CommRing R] :
    pbwGen (sl2LieStruct R) 1 * pbwGen (sl2LieStruct R) 2 -
      pbwGen (sl2LieStruct R) 2 * pbwGen (sl2LieStruct R) 1 =
        -(2 • pbwGen (sl2LieStruct R) 2) := by
  have h0 := pbwGen_comm_fin3 (sl2LieStruct R) 1 2
  simp only [sl2LieStruct_structConst, Fin.isValue, true_and, ↓reduceIte,
    Fin.reduceEq, and_false, false_and, zero_smul, zero_add] at h0
  rw [h0, neg_smul, two_smul, two_smul]

/-- Chevalley relation `e * f - f * e = h` in `U(sl_2(R))`. -/
theorem sl2_pbw_ef (R : Type u) [CommRing R] :
    pbwGen (sl2LieStruct R) 0 * pbwGen (sl2LieStruct R) 2 -
      pbwGen (sl2LieStruct R) 2 * pbwGen (sl2LieStruct R) 0 =
        pbwGen (sl2LieStruct R) 1 := by
  have h0 := pbwGen_comm_fin3 (sl2LieStruct R) 0 2
  simp only [sl2LieStruct_structConst, Fin.isValue, true_and, ↓reduceIte,
    Fin.reduceEq, and_false, false_and, zero_smul, one_smul, zero_add, add_zero] at h0
  exact h0

/-- Universal centrality of the integral Casimir `2 • (e * f + f * e) + h ^ 2` in `U(sl_2(R))`
over every commutative ring `R` (including `char 2` and `ZMod 4`). -/
theorem sl2IntegralCasimir_comm (R : Type u) [CommRing R] (b : PBWEnvAlg (sl2LieStruct R)) :
    sl2IntegralCasimir R * b = b * sl2IntegralCasimir R := by
  let e := pbwGen (sl2LieStruct R) 0
  let h := pbwGen (sl2LieStruct R) 1
  let f := pbwGen (sl2LieStruct R) 2
  have hhe : h * e - e * h = 2 • e := sl2_pbw_he R
  have hhf : h * f - f * h = -(2 • f) := sl2_pbw_hf R
  have hef : e * f - f * e = h := sl2_pbw_ef R
  have hcomm_mul (x y z : PBWEnvAlg (sl2LieStruct R)) :
      (x * y) * z - z * (x * y) = x * (y * z - z * y) + (x * z - z * x) * y := by
    simp only [mul_sub, sub_mul, mul_assoc]; abel
  have hcas_comm (x : PBWEnvAlg (sl2LieStruct R)) :
      sl2IntegralCasimir R * x - x * sl2IntegralCasimir R =
        2 • (((e * f) * x - x * (e * f)) + ((f * e) * x - x * (f * e))) +
          ((h * h) * x - x * (h * h)) := by
    dsimp only [sl2IntegralCasimir]
    rw [sq]
    simp only [two_smul, add_mul, mul_add]
    abel
  have hCe : sl2IntegralCasimir R * e = e * sl2IntegralCasimir R := by
    refine sub_eq_zero.mp ?_
    rw [hcas_comm, hcomm_mul e f e, hcomm_mul f e e, hcomm_mul h h e,
      sub_self, mul_zero, zero_mul, add_zero, zero_add, ← neg_sub (e * f), hef, hhe]
    simp only [two_smul, mul_neg, neg_mul, mul_add, add_mul]
    abel
  have hCh : sl2IntegralCasimir R * h = h * sl2IntegralCasimir R := by
    refine sub_eq_zero.mp ?_
    rw [hcas_comm, hcomm_mul e f h, hcomm_mul f e h, hcomm_mul h h h, sub_self, mul_zero,
      zero_mul, add_zero, add_zero, ← neg_sub (h * f), ← neg_sub (h * e), hhf, hhe, neg_neg]
    simp only [two_smul, mul_neg, neg_mul, mul_add, add_mul]
    abel
  have hCf : sl2IntegralCasimir R * f = f * sl2IntegralCasimir R := by
    refine sub_eq_zero.mp ?_
    rw [hcas_comm, hcomm_mul e f f, hcomm_mul f e f, hcomm_mul h h f,
      sub_self, mul_zero, zero_mul, add_zero, zero_add, hef, hhf]
    simp only [two_smul, mul_neg, neg_mul, mul_add, add_mul]
    abel
  refine pbw_central_of_comm_gens (sl2LieStruct R) (sl2IntegralCasimir R) (fun i => ?_) b
  match i with
  | ⟨0, _⟩ => exact hCe
  | ⟨1, _⟩ => exact hCh
  | ⟨2, _⟩ => exact hCf

/-! ### 2. Odd alternating determinants & Grassmann–Sylvester–Plücker quadratic relations (`iff`) -/

/-- Every odd-size alternating matrix (`Aᵀ = -A` and `∀ i, A i i = 0`) over any commutative ring
`R` (including characteristic `2` and `ZMod 4`) has determinant `0`. -/
theorem altMatrix_odd_det_eq_zero {R : Type u} [CommRing R] {m : ℕ}
    {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) R}
    (hA : Aᵀ = -A) (hdiag : ∀ i, A i i = 0) :
    A.det = 0 := by
  have hskew : ∀ i j : Fin (2 * m + 1), A j i = -A i j := fun i j => by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hA i) j
  let Upper := {ij : Fin (2 * m + 1) × Fin (2 * m + 1) // ij.fst < ij.snd}
  let U : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) (MvPolynomial Upper ℤ) :=
    Matrix.of fun i j =>
      if h : i < j then MvPolynomial.X ⟨(i, j), h⟩
      else if h' : j < i then -MvPolynomial.X ⟨(j, i), h'⟩
      else 0
  have hUt : U.transpose = -U := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, U, Matrix.of_apply]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hnot : ¬ j < i := not_lt_of_gt hlt
      simp only [hlt, hnot, ↓reduceDIte]
    · simp only [lt_irrefl, ↓reduceDIte, neg_zero]
    · have hnot : ¬ i < j := not_lt_of_gt hgt
      simp only [hgt, hnot, ↓reduceDIte, neg_neg]
  have hUdet_neg : U.det = -U.det := by
    calc U.det = U.transpose.det := (Matrix.det_transpose U).symm
      _ = (-U).det := by rw [hUt]
      _ = (-1 : MvPolynomial Upper ℤ) ^ (2 * m + 1) * U.det := by
        rw [Matrix.det_neg, Fintype.card_fin]
      _ = -U.det := by
        rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul]
  have h2U : (2 : MvPolynomial Upper ℤ) * U.det = 0 := by
    calc (2 : MvPolynomial Upper ℤ) * U.det = U.det + U.det := two_mul U.det
      _ = U.det + -U.det := by conv_rhs => rw [← hUdet_neg]
      _ = 0 := add_neg_cancel _
  have h2ne : (2 : MvPolynomial Upper ℤ) ≠ 0 := by
    intro h0
    have h2' : MvPolynomial.C (2 : ℤ) = (0 : MvPolynomial Upper ℤ) := by
      simpa only [map_ofNat] using h0
    have h2z : (2 : ℤ) = 0 := MvPolynomial.C_eq_zero.mp h2'
    exact absurd h2z (by decide)
  have hUdet : U.det = 0 := (mul_eq_zero.mp h2U).resolve_left h2ne
  let φ : MvPolynomial Upper ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) (fun ij => A ij.val.fst ij.val.snd)
  have hmap : φ.mapMatrix U = A := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, U, Matrix.of_apply]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp only [hlt, ↓reduceDIte, φ, MvPolynomial.eval₂Hom_X']
    · simp only [lt_irrefl, ↓reduceDIte, map_zero, hdiag]
    · have hnot : ¬ i < j := not_lt_of_gt hgt
      simp only [hnot, hgt, ↓reduceDIte, map_neg, φ, MvPolynomial.eval₂Hom_X']
      rw [hskew j i]
  rw [← hmap, ← φ.map_det U, hUdet, map_zero]

/-- Strictly increasing `k`-element index tuples in `Fin n`, indexing Grassmann–Plücker
coordinates of `G(k, n)` (`Fintype.card = Nat.choose n k`). -/
@[expose] def PlueckerIdx (n k : ℕ) : Type :=
  {I : Fin k → Fin n // StrictMono I}

/-- Computable `DecidableEq` on `PlueckerIdx n k`. -/
instance instDecidableEqPlueckerIdx (n k : ℕ) : DecidableEq (PlueckerIdx n k) :=
  fun I J => decidable_of_iff (I.val = J.val) Subtype.ext_iff.symm

private def plueckerFun {n k : ℕ} (I : PlueckerIdx n k) : Fin k → Fin n := I.val
private theorem plueckerStrictMono {n k : ℕ} (I : PlueckerIdx n k) : StrictMono (plueckerFun I) :=
  I.property
private def plueckerMk {n k : ℕ} (f : Fin k → Fin n) (hf : StrictMono f) : PlueckerIdx n k :=
  ⟨f, hf⟩
private theorem plueckerFun_mk {n k : ℕ} (f : Fin k → Fin n) (hf : StrictMono f) :
    plueckerFun (plueckerMk f hf) = f := rfl
private theorem plueckerIdx_ext {n k : ℕ} {I J : PlueckerIdx n k}
    (h : plueckerFun I = plueckerFun J) : I = J :=
  Subtype.ext h

private def plueckerIdxEquivPowerset (n k : ℕ) :
    PlueckerIdx n k ≃ Finset.powersetCard k (Finset.univ : Finset (Fin n)) where
  toFun I :=
    ⟨Finset.univ.image (plueckerFun I), Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by
        rw [Finset.card_image_of_injective _ (plueckerStrictMono I).injective, Finset.card_fin]⟩⟩
  invFun s :=
    let hs : s.val.card = k := (Finset.mem_powersetCard.mp s.property).right
    let iso : Fin k ≃o s.val := s.val.orderIsoOfFin hs
    plueckerMk (fun r => (iso r).val) (fun _ _ h => iso.strictMono h)
  left_inv I := by
    apply plueckerIdx_ext
    funext r
    let s : Finset (Fin n) := Finset.univ.image (plueckerFun I)
    have hs : s.card = k := by
      rw [Finset.card_image_of_injective _ (plueckerStrictMono I).injective, Finset.card_fin]
    let iso1 : Fin k ≃o s := s.orderIsoOfFin hs
    let g : Fin k → s := fun i =>
      ⟨plueckerFun I i, Finset.mem_image_of_mem (plueckerFun I) (Finset.mem_univ i)⟩
    have hg : StrictMono g := fun _ _ h => plueckerStrictMono I h
    have hsurj : Function.Surjective g := by
      rintro ⟨x, hx⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨i, rfl⟩
    have heq : iso1 = hg.orderIsoOfSurjective g hsurj := Subsingleton.elim _ _
    change (iso1 r).val = plueckerFun I r
    rw [heq]; rfl
  right_inv s := by
    apply Subtype.ext
    let hs : s.val.card = k := (Finset.mem_powersetCard.mp s.property).right
    let iso : Fin k ≃o s.val := s.val.orderIsoOfFin hs
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, rfl⟩; exact (iso r).property
    · intro hx
      refine ⟨iso.symm ⟨x, hx⟩, ?_⟩
      change (iso (iso.symm ⟨x, hx⟩)).val = x
      exact congrArg Subtype.val (iso.apply_symm_apply _)

/-- Computable `Fintype` on `PlueckerIdx n k`. -/
@[no_expose] instance instFintypePlueckerIdx (n k : ℕ) : Fintype (PlueckerIdx n k) :=
  Fintype.ofEquiv (Finset.powersetCard k (Finset.univ : Finset (Fin n)))
    (plueckerIdxEquivPowerset n k).symm

/-- Computable `k × k` maximal-minor Plücker coordinate vector of `M : Matrix (Fin k) (Fin n) R`. -/
@[expose] def plueckerMinorVec {R : Type u} [CommRing R] {n k : ℕ}
    (M : Matrix (Fin k) (Fin n) R) (I : PlueckerIdx n k) : R :=
  (M.submatrix id I.val).det

private instance instDecidableInjectiveFin {k n : ℕ} (f : Fin k → Fin n) :
    Decidable (Function.Injective f) :=
  decidable_of_iff (∀ a b : Fin k, f a = f b → a = b) Iff.rfl

/-- Computable alternating extension of a Plücker vector `p : PlueckerIdx n k → R` to all
`k`-tuples `f : Fin k → Fin n`. -/
def plueckerAltEval {R : Type u} [CommRing R] {n k : ℕ} (p : PlueckerIdx n k → R)
    (f : Fin k → Fin n) : R :=
  if h : Function.Injective f then
    ((Equiv.Perm.sign (Tuple.sort f) : ℤˣ) : R) *
      p (plueckerMk (f ∘ Tuple.sort f)
        ((Tuple.monotone_sort f).strictMono_of_injective (h.comp (Tuple.sort f).injective)))
  else 0

private theorem plueckerAltEval_of_injective {R : Type u} [CommRing R] {n k : ℕ}
    (p : PlueckerIdx n k → R) {f : Fin k → Fin n} (h : Function.Injective f) :
    plueckerAltEval p f =
      ((Equiv.Perm.sign (Tuple.sort f) : ℤˣ) : R) *
        p (plueckerMk (f ∘ Tuple.sort f)
          ((Tuple.monotone_sort f).strictMono_of_injective (h.comp (Tuple.sort f).injective))) := by
  dsimp only [plueckerAltEval]
  simp only [h, ↓reduceDIte]

/-- `plueckerAltEval p f = 0` whenever `f` is not injective. -/
theorem plueckerAltEval_of_not_injective {R : Type u} [CommRing R] {n k : ℕ}
    (p : PlueckerIdx n k → R) {f : Fin k → Fin n} (h : ¬ Function.Injective f) :
    plueckerAltEval p f = 0 := by
  dsimp only [plueckerAltEval]
  simp only [h, ↓reduceDIte]

/-- Cardinality `|PlueckerIdx n k| = Nat.choose n k` for all `n, k : ℕ`. -/
theorem card_plueckerIdx (n k : ℕ) : Fintype.card (PlueckerIdx n k) = Nat.choose n k := by
  rw [Fintype.card_congr (plueckerIdxEquivPowerset n k), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_fin]

/-- `plueckerAltEval p` agrees with `p` on sorted `PlueckerIdx` tuples. -/
@[simp] theorem plueckerAltEval_sorted {R : Type u} [CommRing R] {n k : ℕ}
    (p : PlueckerIdx n k → R) (I : PlueckerIdx n k) :
    plueckerAltEval p I.val = p I := by
  have hinj : Function.Injective (plueckerFun I) := (plueckerStrictMono I).injective
  change plueckerAltEval p (plueckerFun I) = p I
  rw [plueckerAltEval_of_injective p hinj]
  have hsort : Tuple.sort (plueckerFun I) = 1 :=
    Tuple.sort_eq_refl_iff_monotone.mpr (plueckerStrictMono I).monotone
  have hidx : plueckerMk (plueckerFun I ∘ Tuple.sort (plueckerFun I))
      ((Tuple.monotone_sort (plueckerFun I)).strictMono_of_injective
        (hinj.comp (Tuple.sort (plueckerFun I)).injective)) = I := by
    apply plueckerIdx_ext
    rw [plueckerFun_mk, hsort]
    rfl
  rw [hidx, hsort, map_one, Units.val_one, Int.cast_one, one_mul]

/-- Permutation equivariance of `plueckerAltEval`. -/
theorem plueckerAltEval_comp_perm {R : Type u} [CommRing R] {n k : ℕ}
    (p : PlueckerIdx n k → R) (f : Fin k → Fin n) (σ : Equiv.Perm (Fin k)) :
    plueckerAltEval p (f ∘ σ) = ((Equiv.Perm.sign σ : ℤˣ) : R) * plueckerAltEval p f := by
  by_cases hf : Function.Injective f
  · have hfσ : Function.Injective (f ∘ σ) := hf.comp σ.injective
    rw [plueckerAltEval_of_injective p hfσ, plueckerAltEval_of_injective p hf]
    have hcomp : (f ∘ σ) ∘ Tuple.sort (f ∘ σ) = f ∘ Tuple.sort f :=
      Tuple.comp_perm_comp_sort_eq_comp_sort
    have hidx : plueckerMk ((f ∘ σ) ∘ Tuple.sort (f ∘ σ))
        ((Tuple.monotone_sort (f ∘ σ)).strictMono_of_injective
          (hfσ.comp (Tuple.sort (f ∘ σ)).injective)) =
        plueckerMk (f ∘ Tuple.sort f)
          ((Tuple.monotone_sort f).strictMono_of_injective (hf.comp (Tuple.sort f).injective)) :=
      plueckerIdx_ext hcomp
    have htau : σ * Tuple.sort (f ∘ σ) = Tuple.sort f :=
      Equiv.ext fun i => hf (congrFun hcomp i)
    have hsign : Equiv.Perm.sign (Tuple.sort (f ∘ σ)) =
        Equiv.Perm.sign σ * Equiv.Perm.sign (Tuple.sort f) := by
      have h1 := congrArg Equiv.Perm.sign htau
      rw [map_mul] at h1
      have hsq : Equiv.Perm.sign σ * Equiv.Perm.sign σ = 1 := Int.units_mul_self _
      calc Equiv.Perm.sign (Tuple.sort (f ∘ σ))
          = (Equiv.Perm.sign σ * Equiv.Perm.sign σ) * Equiv.Perm.sign (Tuple.sort (f ∘ σ)) := by
            rw [hsq, one_mul]
        _ = Equiv.Perm.sign σ * (Equiv.Perm.sign σ * Equiv.Perm.sign (Tuple.sort (f ∘ σ))) := by
            rw [mul_assoc]
        _ = Equiv.Perm.sign σ * Equiv.Perm.sign (Tuple.sort f) := by rw [h1]
    rw [hidx, hsign, Units.val_mul, Int.cast_mul, mul_assoc]
  · have hfσ : ¬ Function.Injective (f ∘ σ) := fun h => by
      apply hf
      intro a b hab
      have h1 : σ (σ.symm a) = σ (σ.symm b) := by
        have h2 : (f ∘ σ) (σ.symm a) = (f ∘ σ) (σ.symm b) := by simp [hab]
        exact congrArg σ (h h2)
      simpa using h1
    rw [plueckerAltEval_of_not_injective p hfσ, plueckerAltEval_of_not_injective p hf, mul_zero]

/-- `plueckerAltEval` of a matrix's maximal minors recovers the `k × k` submatrix determinant. -/
@[simp] theorem plueckerAltEval_plueckerMinorVec {R : Type u} [CommRing R] {n k : ℕ}
    (M : Matrix (Fin k) (Fin n) R) (f : Fin k → Fin n) :
    plueckerAltEval (plueckerMinorVec M) f = (M.submatrix id f).det := by
  by_cases hf : Function.Injective f
  · rw [plueckerAltEval_of_injective _ hf]
    dsimp only [plueckerMinorVec, plueckerMk]
    have hsub : M.submatrix id (f ∘ Tuple.sort f) =
        (M.submatrix id f).submatrix id (Tuple.sort f) := rfl
    rw [hsub, Matrix.det_permute', ← mul_assoc]
    have hsq : ((Equiv.Perm.sign (Tuple.sort f) : ℤˣ) : R) *
        ((Equiv.Perm.sign (Tuple.sort f) : ℤˣ) : R) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    rw [hsq, one_mul]
  · rw [plueckerAltEval_of_not_injective _ hf]
    symm
    have hex : ∃ i j : Fin k, i ≠ j ∧ f i = f j := by
      by_contra hnone
      push Not at hnone
      exact hf fun i j hij => by_contra fun hne => hnone i j hne hij
    obtain ⟨i, j, hij, hfij⟩ := hex
    exact Matrix.det_zero_of_column_eq hij fun r => by simp [hfij]

/-- Full J. J. Sylvester–J. Plücker quadratic exchange predicate on `p : PlueckerIdx n k → R`. -/
@[expose] def SatisfiesSylvesterPluecker {R : Type u} [CommRing R] {n k : ℕ}
    (p : PlueckerIdx n k → R) : Prop :=
  ∀ (r : ℕ) (hk : k = r + 1) (α : Fin r → Fin n) (β : Fin (r + 2) → Fin n),
    let p' : PlueckerIdx n (r + 1) → R := hk ▸ p
    ∑ t : Fin (r + 2),
      (-1 : R) ^ t.val * plueckerAltEval p' (Fin.snoc α (β t)) *
        plueckerAltEval p' (β ∘ t.succAbove) = 0

/-- Single-swap quadratic Plücker predicate: for every pair of sorted `k`-subsets `I, J` and every
slot `u : Fin k`, swapping `I u` against `J` gives zero alternating quadratic sum. -/
@[expose] def SatisfiesSingleSwapPluecker {R : Type u} [CommRing R] {n k : ℕ}
    (p : PlueckerIdx n k → R) : Prop :=
  ∀ (r : ℕ) (hk : k = r + 1) (I J : PlueckerIdx n (r + 1)) (u : Fin (r + 1)),
    let p' : PlueckerIdx n (r + 1) → R := hk ▸ p
    let β : Fin (r + 2) → Fin n := Fin.cons (I.val u) J.val
    ∑ t : Fin (r + 2),
      (-1 : R) ^ t.val * plueckerAltEval p' (Fin.snoc (I.val ∘ u.succAbove) (β t)) *
        plueckerAltEval p' (β ∘ t.succAbove) = 0

private theorem det_updateCol_finset_sum {R : Type u} [CommRing R] {n : ℕ} {ι : Type}
    (A : Matrix (Fin n) (Fin n) R) (j : Fin n) (s : Finset ι) (c : ι → R)
    (v : ι → Fin n → R) :
    (A.updateCol j (fun i => ∑ t ∈ s, c t * v t i)).det =
      ∑ t ∈ s, c t * (A.updateCol j (v t)).det := by
  let B : Fin n → Fin n → R := fun r col => A col r
  have htr : ∀ w : Fin n → R, (A.updateCol j w)ᵀ = Matrix.of (Function.update B j w) := fun w => by
    ext r col
    by_cases hr : r = j <;> simp [B, hr]
  have hvec : (fun i => ∑ t ∈ s, c t * v t i) = ∑ t ∈ s, c t • v t := by
    funext i; simp [Finset.sum_apply, smul_eq_mul]
  rw [hvec, ← Matrix.det_transpose, htr]
  change Matrix.detRowAlternating (Function.update B j (∑ t ∈ s, c t • v t)) = _
  rw [Matrix.detRowAlternating.map_update_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.detRowAlternating.map_update_smul, smul_eq_mul]
  congr 1
  change (Matrix.of (Function.update B j (v t))).det = (A.updateCol j (v t)).det
  rw [← htr, Matrix.det_transpose]

/-- Universal Sylvester–Plücker quadratic exchange identity (1851/1868, all commutative rings,
all `n, k : ℕ`). -/
theorem sylvester_pluecker_exchange {R : Type u} [CommRing R] {n k : ℕ}
    (M : Matrix (Fin k) (Fin n) R) :
    SatisfiesSylvesterPluecker (plueckerMinorVec M) := by
  intro r hk α' β'
  cases hk
  have hcol_zero : ∀ i : Fin (r + 1),
      ∑ t : Fin (r + 2),
        ((-1 : R) ^ t.val * (M.submatrix id (β' ∘ t.succAbove)).det) * M i (β' t) = 0 := by
    intro i
    let C : Matrix (Fin (r + 2)) (Fin (r + 2)) R :=
      Matrix.of fun row t => Fin.cases (M i (β' t)) (fun s => M s (β' t)) row
    have hC0 : C.det = 0 := Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i).symm (by
      funext t; simp [C])
    have hexp := Matrix.det_succ_row_zero C
    rw [hC0] at hexp
    symm
    rw [hexp]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hsub : C.submatrix Fin.succ t.succAbove = M.submatrix id (β' ∘ t.succAbove) := by
      ext s j; simp [C]
    rw [hsub]
    simp only [C, Matrix.of_apply, Fin.cases_zero]
    ring
  let A : Matrix (Fin (r + 1)) (Fin (r + 1)) R := M.submatrix id (Fin.snoc α' (β' 0))
  have hdet0 : (A.updateCol (Fin.last r) (fun i =>
      ∑ t : Fin (r + 2),
        ((-1 : R) ^ t.val * (M.submatrix id (β' ∘ t.succAbove)).det) * M i (β' t))).det = 0 := by
    rw [← Matrix.det_transpose]
    refine Matrix.det_eq_zero_of_row_eq_zero (Fin.last r) fun i => ?_
    simp [hcol_zero i]
  rw [det_updateCol_finset_sum] at hdet0
  rw [← hdet0]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hupd : A.updateCol (Fin.last r) (fun i => M i (β' t)) =
      M.submatrix id (Fin.snoc α' (β' t)) := by
    ext i j
    refine Fin.lastCases ?_ ?_ j
    · simp
    · intro j'
      simp [A, Fin.castSucc_ne_last]
  rw [hupd, plueckerAltEval_plueckerMinorVec, plueckerAltEval_plueckerMinorVec]
  ring

/-! #### Grassmann–Plücker two-way decomposability (`iff`), `GL_k` uniqueness, & Klein `G(2, 4)` -/

private def shiftToLast {r : ℕ} (u : Fin (r + 1)) : Equiv.Perm (Fin (r + 1)) where
  toFun j :=
    if h : j = Fin.last r then u
    else u.succAbove ⟨j.val, by have := j.isLt; have := Fin.val_ne_of_ne h; simp at this; omega⟩
  invFun j :=
    if h : j = u then Fin.last r
    else
      if hlt : j < u then ⟨j.val, by have := u.isLt; omega⟩
      else ⟨j.val - 1, by have := j.isLt; omega⟩
  left_inv j := by
    by_cases hj : j = Fin.last r
    · subst hj; simp
    · have hjlt : j.val < r := by
        have := j.isLt; have hne := Fin.val_ne_of_ne hj; simp at hne; omega
      simp only [hj, ↓reduceDIte]
      have hne : u.succAbove ⟨j.val, hjlt⟩ ≠ u := Fin.succAbove_ne u _
      simp only [hne, ↓reduceDIte]
      by_cases hju : j.val < u.val
      · have hval : u.succAbove ⟨j.val, hjlt⟩ = ⟨j.val, j.isLt⟩ := by
          rw [Fin.succAbove_of_castSucc_lt u ⟨j.val, hjlt⟩ (Fin.mk_lt_mk.mpr hju)]; rfl
        have hlt : u.succAbove ⟨j.val, hjlt⟩ < u := by rw [hval]; exact Fin.mk_lt_mk.mpr hju
        simp only [hlt, ↓reduceDIte]
        apply Fin.ext
        change (u.succAbove ⟨j.val, hjlt⟩).val = j.val
        rw [hval]
      · have hle : u ≤ (⟨j.val, hjlt⟩ : Fin r).castSucc := Fin.mk_le_mk.mpr (not_lt.mp hju)
        have hval : (u.succAbove ⟨j.val, hjlt⟩).val = j.val + 1 := by
          rw [Fin.succAbove_of_le_castSucc u ⟨j.val, hjlt⟩ hle]; rfl
        have hge : ¬ u.succAbove ⟨j.val, hjlt⟩ < u := by
          intro hlt
          have : (u.succAbove ⟨j.val, hjlt⟩).val < u.val := hlt
          omega
        simp only [hge, ↓reduceDIte]
        apply Fin.ext
        change (u.succAbove ⟨j.val, hjlt⟩).val - 1 = j.val
        omega
  right_inv j := by
    by_cases hj : j = u
    · subst hj; simp
    · simp only [hj, ↓reduceDIte]
      by_cases hlt : j < u
      · simp only [hlt, ↓reduceDIte]
        have hne : (⟨j.val, by have := u.isLt; omega⟩ : Fin (r + 1)) ≠ Fin.last r := by
          intro heq
          have hv := congrArg Fin.val heq
          dsimp only [Fin.val_last] at hv
          have := u.isLt; have : j.val < u.val := hlt; omega
        simp only [hne, ↓reduceDIte]
        rw [Fin.succAbove_of_castSucc_lt u _ (Fin.mk_lt_mk.mpr hlt)]
        exact Fin.ext rfl
      · simp only [hlt, ↓reduceDIte]
        have huj : u.val < j.val := lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne (Ne.symm hj))
        have hne : (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin (r + 1)) ≠ Fin.last r := by
          intro heq
          have hv := congrArg Fin.val heq
          dsimp only [Fin.val_last] at hv
          have := j.isLt; omega
        simp only [hne, ↓reduceDIte]
        have hle : u ≤ (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin r).castSucc :=
          Fin.mk_le_mk.mpr (by dsimp only [Fin.val_castSucc]; omega)
        rw [Fin.succAbove_of_le_castSucc u _ hle]
        apply Fin.ext
        change j.val - 1 + 1 = j.val
        omega

private theorem snoc_succAbove_eq_update_comp {n r : ℕ} (f : Fin (r + 1) → Fin n)
    (u : Fin (r + 1)) (x : Fin n) :
    Fin.snoc (f ∘ u.succAbove) x = Function.update f u x ∘ shiftToLast u := by
  funext j
  refine Fin.lastCases ?_ ?_ j
  · simp [shiftToLast, Fin.snoc_last]
  · intro i
    have hne : i.castSucc ≠ Fin.last r := Fin.castSucc_ne_last i
    have hsucc : shiftToLast u i.castSucc = u.succAbove i := by
      dsimp only [shiftToLast, Equiv.coe_fn_mk]
      simp only [hne, ↓reduceDIte]
      rfl
    simp only [Fin.snoc_castSucc, Function.comp_apply, hsucc,
      Function.update_of_ne (Fin.succAbove_ne u i)]

private theorem plueckerMinorVec_smul_satisfies {K : Type u} [Field K] {n k : ℕ}
    (c : K) (M : Matrix (Fin k) (Fin n) K) :
    SatisfiesSylvesterPluecker (c • plueckerMinorVec M) := by
  intro r hk α β
  cases hk
  have hscale : ∀ f : Fin (r + 1) → Fin n,
      plueckerAltEval (c • plueckerMinorVec M) f = c * plueckerAltEval (plueckerMinorVec M) f := by
    intro f
    by_cases hf : Function.Injective f
    · rw [plueckerAltEval_of_injective _ hf, plueckerAltEval_of_injective _ hf]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    · rw [plueckerAltEval_of_not_injective _ hf, plueckerAltEval_of_not_injective _ hf, mul_zero]
  simp_rw [hscale]
  have hfact :
      (∑ t : Fin (r + 2),
        (-1 : K) ^ t.val * (c * plueckerAltEval (plueckerMinorVec M) (Fin.snoc α (β t))) *
          (c * plueckerAltEval (plueckerMinorVec M) (β ∘ t.succAbove))) =
        (c * c) * ∑ t : Fin (r + 2),
          (-1 : K) ^ t.val * plueckerAltEval (plueckerMinorVec M) (Fin.snoc α (β t)) *
            plueckerAltEval (plueckerMinorVec M) (β ∘ t.succAbove) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by ring
  rw [hfact, sylvester_pluecker_exchange M r rfl α β, mul_zero]

private theorem singleSwap_of_sylvester {R : Type u} [CommRing R] {n k : ℕ}
    {p : PlueckerIdx n k → R} (h : SatisfiesSylvesterPluecker p) :
    SatisfiesSingleSwapPluecker p :=
  fun r hk I J u => h r hk (I.val ∘ u.succAbove) (Fin.cons (I.val u) J.val)

/-- H. Grassmann (1844) and J. Plücker's (1868) complete two-way decomposability theorem (`iff`,
over every field `K`, including `ZMod 2`). -/
theorem grassmann_pluecker_decomposable_iff {K : Type u} [Field K] {n k : ℕ}
    {p : PlueckerIdx n k → K} (hp : p ≠ 0) :
    ((∃ (c : K) (M : Matrix (Fin k) (Fin n) K),
        c ≠ 0 ∧ Function.Injective M.vecMul ∧ p = c • plueckerMinorVec M) ↔
      SatisfiesSingleSwapPluecker p) ∧
      (SatisfiesSingleSwapPluecker p ↔ SatisfiesSylvesterPluecker p) := by
  have hdecom_to_sylv :
      (∃ (c : K) (M : Matrix (Fin k) (Fin n) K),
          c ≠ 0 ∧ Function.Injective M.vecMul ∧ p = c • plueckerMinorVec M) →
        SatisfiesSylvesterPluecker p := by
    rintro ⟨c, M, _, _, rfl⟩
    exact plueckerMinorVec_smul_satisfies c M
  have hss_to_decom :
      SatisfiesSingleSwapPluecker p →
        ∃ (c : K) (M : Matrix (Fin k) (Fin n) K),
          c ≠ 0 ∧ Function.Injective M.vecMul ∧ p = c • plueckerMinorVec M := by
    intro hss
    have hex : ∃ I₀ : PlueckerIdx n k, p I₀ ≠ 0 := by
      by_contra hnone
      push Not at hnone
      exact hp (funext hnone)
    obtain ⟨I₀, hI₀⟩ := hex
    cases k with
    | zero =>
      refine ⟨p I₀, 0, hI₀, fun v w _ => funext fun i => Fin.elim0 i, ?_⟩
      funext J
      have hJI : J = I₀ := plueckerIdx_ext (funext fun i => Fin.elim0 i)
      subst hJI
      simp [plueckerMinorVec]
    | succ r =>
      let c : K := p I₀
      have hc : c ≠ 0 := hI₀
      let M : Matrix (Fin (r + 1)) (Fin n) K :=
        Matrix.of fun u j => c⁻¹ * plueckerAltEval p (Function.update (plueckerFun I₀) u j)
      have hM_pivot : M.submatrix id (plueckerFun I₀) = 1 := by
        ext u v
        simp only [Matrix.submatrix_apply, id_eq, M, Matrix.of_apply, Matrix.one_apply]
        by_cases huv : u = v
        · subst huv
          have hI : plueckerAltEval p (plueckerFun I₀) = p I₀ := plueckerAltEval_sorted p I₀
          rw [Function.update_eq_self, hI]
          simp only [c, inv_mul_cancel₀ hc, ↓reduceIte]
        · have hnotinj :
              ¬ Function.Injective (Function.update (plueckerFun I₀) u (plueckerFun I₀ v)) := by
            intro hinj
            have heq : Function.update (plueckerFun I₀) u (plueckerFun I₀ v) u =
                Function.update (plueckerFun I₀) u (plueckerFun I₀ v) v := by
              rw [Function.update_self, Function.update_of_ne (Ne.symm huv)]
            exact huv (hinj heq)
          rw [plueckerAltEval_of_not_injective p hnotinj, mul_zero]
          simp only [huv, ↓reduceIte]
      have hM_piv_entry (i j : Fin (r + 1)) : M i (plueckerFun I₀ j) = if i = j then 1 else 0 := by
        have h := congrFun (congrFun hM_pivot i) j
        simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply] at h
        exact h
      have hM_inj : Function.Injective M.vecMul := by
        intro v w hvw
        funext u
        have hvec (x : Fin (r + 1) → K) : M.vecMul x (plueckerFun I₀ u) = x u := by
          simp only [Matrix.vecMul, dotProduct]
          rw [Fintype.sum_eq_single u fun i hi => by
            rw [hM_piv_entry i u]; simp only [hi, ↓reduceIte, mul_zero]]
          rw [hM_piv_entry u u]; simp only [↓reduceIte, mul_one]
        rw [← hvec v, ← hvec w]
        exact congrFun hvw (plueckerFun I₀ u)
      have hpl_sorted (I : PlueckerIdx n (r + 1)) : plueckerAltEval p (plueckerFun I) = p I :=
        plueckerAltEval_sorted p I
      let swapDist (J : PlueckerIdx n (r + 1)) : ℕ :=
        ((Finset.univ : Finset (Fin (r + 1))).filter
          fun u => plueckerFun I₀ u ∉ Finset.univ.image (plueckerFun J)).card
      have hminor_eq : ∀ (d : ℕ) (J : PlueckerIdx n (r + 1)), swapDist J ≤ d →
          p J = c * plueckerMinorVec M J := by
        intro d
        induction d with
        | zero =>
          intro J hJ0
          have hemp : ((Finset.univ : Finset (Fin (r + 1))).filter
              fun u => plueckerFun I₀ u ∉ Finset.univ.image (plueckerFun J)) = ∅ :=
            Finset.card_eq_zero.mp (Nat.le_zero.mp hJ0)
          have hsub : Finset.univ.image (plueckerFun I₀) ⊆ Finset.univ.image (plueckerFun J) := by
            intro x hx
            obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hx
            by_contra hnot
            have hmem : u ∈ (Finset.univ.filter
                fun u => plueckerFun I₀ u ∉ Finset.univ.image (plueckerFun J)) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
            rw [hemp] at hmem
            exact Finset.notMem_empty _ hmem
          have heq_img : Finset.univ.image (plueckerFun I₀) = Finset.univ.image (plueckerFun J) :=
            Finset.eq_of_subset_of_card_le hsub (by
              rw [Finset.card_image_of_injective _ (plueckerStrictMono I₀).injective,
                Finset.card_image_of_injective _ (plueckerStrictMono J).injective])
          have hJI : J = I₀ := by
            apply (plueckerIdxEquivPowerset n (r + 1)).injective
            apply Subtype.ext
            exact heq_img.symm
          rw [hJI]
          change c = c * (M.submatrix id (plueckerFun I₀)).det
          rw [hM_pivot, Matrix.det_one, mul_one]
        | succ d ih =>
          intro J hJd
          by_cases hJle : swapDist J ≤ d
          · exact ih J hJle
          · have hpos : 0 < swapDist J := by omega
            obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
            have hu_not : plueckerFun I₀ u ∉ Finset.univ.image (plueckerFun J) :=
              (Finset.mem_filter.mp hu).right
            let β : Fin (r + 2) → Fin n := Fin.cons (plueckerFun I₀ u) (plueckerFun J)
            have hrel :
                ∑ t : Fin (r + 2),
                  (-1 : K) ^ t.val *
                    plueckerAltEval p (Fin.snoc (plueckerFun I₀ ∘ u.succAbove) (β t)) *
                    plueckerAltEval p (β ∘ t.succAbove) = 0 := hss r rfl I₀ J u
            rw [Fin.sum_univ_succ] at hrel
            let σu : Equiv.Perm (Fin (r + 1)) := shiftToLast u
            let ε : K := ((Equiv.Perm.sign σu : ℤˣ) : K)
            have hε : ε ≠ 0 := by
              intro h0
              have hsq : ε * ε = 1 := by
                dsimp only [ε]
                rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self,
                  Units.val_one, Int.cast_one]
              rw [h0, zero_mul] at hsq
              exact zero_ne_one hsq
            have hsnoc (x : Fin n) :
                plueckerAltEval p (Fin.snoc (plueckerFun I₀ ∘ u.succAbove) x) =
                  ε * plueckerAltEval p (Function.update (plueckerFun I₀) u x) := by
              rw [snoc_succAbove_eq_update_comp (plueckerFun I₀) u x]
              exact plueckerAltEval_comp_perm p _ σu
            have ht0 :
                (-1 : K) ^ (0 : Fin (r + 2)).val *
                    plueckerAltEval p (Fin.snoc (plueckerFun I₀ ∘ u.succAbove) (β 0)) *
                    plueckerAltEval p (β ∘ (0 : Fin (r + 2)).succAbove) =
                  ε * c * p J := by
              have hβ0 : β 0 = plueckerFun I₀ u := Fin.cons_zero _ _
              have hβs : β ∘ (0 : Fin (r + 2)).succAbove = plueckerFun J := by
                funext i; simp [β, Fin.succAbove_zero]
              rw [hβ0, hβs, hsnoc, Function.update_eq_self, hpl_sorted I₀, hpl_sorted J]
              simp [c]
            have htv : ∀ v : Fin (r + 1),
                (-1 : K) ^ v.succ.val *
                    plueckerAltEval p (Fin.snoc (plueckerFun I₀ ∘ u.succAbove) (β v.succ)) *
                    plueckerAltEval p (β ∘ v.succ.succAbove) =
                  -(ε * c) * (c * ((-1 : K) ^ (u.val + v.val) * M u (plueckerFun J v) *
                    ((M.submatrix id (plueckerFun J)).submatrix u.succAbove v.succAbove).det)) := by
              intro v
              have hβv : β v.succ = plueckerFun J v := Fin.cons_succ _ _ _
              have hupd_eq :
                  plueckerAltEval p (Function.update (plueckerFun I₀) u (plueckerFun J v)) =
                    c * M u (plueckerFun J v) := by
                simp only [M, Matrix.of_apply, mul_inv_cancel_left₀ hc]
              rw [hβv, hsnoc, hupd_eq]
              by_cases hJv_in : plueckerFun J v ∈ Finset.univ.image (plueckerFun I₀)
              · obtain ⟨w, -, hw⟩ := Finset.mem_image.mp hJv_in
                have hwu : u ≠ w := fun h => hu_not (by
                  rw [h, hw]; exact Finset.mem_image_of_mem _ (Finset.mem_univ v))
                have hM0 : M u (plueckerFun J v) = 0 := by
                  rw [← hw, hM_piv_entry u w]
                  simp only [hwu, ↓reduceIte]
                simp only [hM0, mul_zero, zero_mul]
              · let g : Fin (r + 1) → Fin n := β ∘ v.succ.succAbove
                have hg_eq : g = Fin.cons (plueckerFun I₀ u) (plueckerFun J ∘ v.succAbove) := by
                  funext j
                  refine Fin.cases ?_ ?_ j
                  · simp [g, β]
                  · intro j'
                    simp only [g, β, Function.comp_apply, Fin.cons_succ]
                    rw [Fin.succ_succAbove_succ, Fin.cons_succ]
                have hg_inj : Function.Injective g := by
                  intro a b
                  rw [hg_eq]
                  refine Fin.cases ?_ (fun a' => ?_) a
                  · refine Fin.cases (fun _ => rfl) (fun b' hab => ?_) b
                    rw [Fin.cons_zero, Fin.cons_succ, Function.comp_apply] at hab
                    exact absurd (hab ▸ Finset.mem_image_of_mem (plueckerFun J)
                      (Finset.mem_univ (v.succAbove b'))) hu_not
                  · refine Fin.cases (fun hab => ?_) (fun b' hab => ?_) b
                    · rw [Fin.cons_succ, Fin.cons_zero, Function.comp_apply] at hab
                      exact absurd (hab.symm ▸ Finset.mem_image_of_mem (plueckerFun J)
                        (Finset.mem_univ (v.succAbove a'))) hu_not
                    · rw [Fin.cons_succ, Fin.cons_succ, Function.comp_apply,
                        Function.comp_apply] at hab
                      exact congrArg Fin.succ
                        (Fin.succAbove_right_injective ((plueckerStrictMono J).injective hab))
                let J' : PlueckerIdx n (r + 1) :=
                  plueckerMk (g ∘ Tuple.sort g)
                    ((Tuple.monotone_sort g).strictMono_of_injective
                      (hg_inj.comp (Tuple.sort g).injective))
                have hJ'_img : Finset.univ.image (plueckerFun J') =
                    insert (plueckerFun I₀ u)
                      ((Finset.univ.image (plueckerFun J)).erase (plueckerFun J v)) := by
                  have himg_sort : Finset.univ.image (plueckerFun J') = Finset.univ.image g := by
                    change Finset.univ.image (g ∘ Tuple.sort g) = Finset.univ.image g
                    rw [← Finset.image_image,
                      Finset.image_univ_of_surjective (Tuple.sort g).surjective]
                  rw [himg_sort, hg_eq]
                  ext x
                  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
                    Finset.mem_erase]
                  constructor
                  · rintro ⟨k, rfl⟩
                    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j', rfl⟩
                    · exact Or.inl rfl
                    · exact Or.inr ⟨fun h => Fin.succAbove_ne v j'
                        ((plueckerStrictMono J).injective h), v.succAbove j', rfl⟩
                  · rintro (rfl | ⟨hne, w, rfl⟩)
                    · exact ⟨0, rfl⟩
                    · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq
                        (fun h => hne (congrArg (plueckerFun J) h))
                      exact ⟨j'.succ, rfl⟩
                have hdist_lt : swapDist J' < swapDist J := by
                  refine Finset.card_lt_card ⟨?_, ?_⟩
                  · intro w hw
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
                    intro hmem
                    apply hw
                    rw [hJ'_img, Finset.mem_insert, Finset.mem_erase]
                    refine Or.inr ⟨fun heq => hJv_in ?_, hmem⟩
                    rw [← heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ w)
                  · intro hsub
                    have hmem : u ∈ (Finset.univ.filter
                        fun w => plueckerFun I₀ w ∉ Finset.univ.image (plueckerFun J')) :=
                      hsub hu
                    have hu_not' := (Finset.mem_filter.mp hmem).right
                    rw [hJ'_img] at hu_not'
                    exact hu_not' (Finset.mem_insert_self _ _)
                have hpJ' : p J' = c * plueckerMinorVec M J' := ih J' (by omega)
                have hpg : plueckerAltEval p g = c * (M.submatrix id g).det := by
                  rw [plueckerAltEval_of_injective p hg_inj,
                    ← plueckerAltEval_plueckerMinorVec M g,
                    plueckerAltEval_of_injective (plueckerMinorVec M) hg_inj]
                  dsimp only [J'] at hpJ'
                  rw [hpJ', mul_left_comm]
                have hdet_g : (M.submatrix id g).det =
                    (-1 : K) ^ u.val *
                      ((M.submatrix id (plueckerFun J)).submatrix u.succAbove v.succAbove).det := by
                  rw [Matrix.det_succ_column_zero (M.submatrix id g)]
                  rw [Fintype.sum_eq_single u]
                  · have hu0 : M u (g 0) = 1 := by
                      rw [hg_eq, Fin.cons_zero, hM_piv_entry u u]
                      simp only [↓reduceIte]
                    have hsub : (M.submatrix id g).submatrix u.succAbove Fin.succ =
                        (M.submatrix id (plueckerFun J)).submatrix u.succAbove v.succAbove := by
                      ext i j
                      simp only [Matrix.submatrix_apply, id_eq, hg_eq, Fin.cons_succ,
                        Function.comp_apply]
                    simp only [Matrix.submatrix_apply, id_eq, hu0, mul_one, hsub]
                  · intro i hi
                    have hi0 : M i (g 0) = 0 := by
                      rw [hg_eq, Fin.cons_zero, hM_piv_entry i u]
                      simp only [hi, ↓reduceIte]
                    simp only [Matrix.submatrix_apply, id_eq, hi0, mul_zero, zero_mul]
                change (-1 : K) ^ v.succ.val * (ε * (c * M u (plueckerFun J v))) *
                    plueckerAltEval p g = _
                rw [hpg, hdet_g, Fin.val_succ, pow_succ, pow_add]
                ring
            rw [ht0] at hrel
            simp_rw [htv] at hrel
            have hsum_eq :
                (∑ v : Fin (r + 1),
                  -(ε * c) * (c * ((-1 : K) ^ (u.val + v.val) * M u (plueckerFun J v) *
                    ((M.submatrix id (plueckerFun J)).submatrix u.succAbove v.succAbove).det))) =
                  -(ε * c) * (c * (M.submatrix id (plueckerFun J)).det) := by
              rw [← Finset.mul_sum, ← Finset.mul_sum,
                Matrix.det_succ_row (M.submatrix id (plueckerFun J)) u]
              rfl
            rw [hsum_eq] at hrel
            have hfac : (ε * c) * (p J - c * plueckerMinorVec M J) = 0 := by
              change (ε * c) * (p J - c * (M.submatrix id (plueckerFun J)).det) = 0
              rw [← hrel]
              ring
            have hne : ε * c ≠ 0 := mul_ne_zero hε hc
            exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hne)
      refine ⟨c, M, hc, hM_inj, funext fun J => ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul]
      exact hminor_eq (swapDist J) J le_rfl
  refine ⟨⟨fun h => singleSwap_of_sylvester (hdecom_to_sylv h), hss_to_decom⟩,
    ⟨fun h => hdecom_to_sylv (hss_to_decom h), singleSwap_of_sylvester⟩⟩

/-- Unconditional `GL_k` left-multiplication covariance
`plueckerMinorVec (G * M) = G.det • plueckerMinorVec M` over every commutative ring `R` and all
`n, k : ℕ` (including `k > n`). -/
theorem plueckerMinorVec_mul {R : Type u} [CommRing R] {n k : ℕ}
    (G : Matrix (Fin k) (Fin k) R) (M : Matrix (Fin k) (Fin n) R) :
    plueckerMinorVec (G * M) = G.det • plueckerMinorVec M := by
  funext I
  simp only [plueckerMinorVec, Pi.smul_apply, smul_eq_mul]
  have hsub : (G * M).submatrix id I.val = G * M.submatrix id I.val := by
    ext i j; simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply]
  rw [hsub, Matrix.det_mul]

/-- Projective `GL_k(K)` left-action exact uniqueness (`∃!`) from proportional Plücker vectors. -/
theorem grassmann_pluecker_gl_unique {K : Type v} [Field K] {n k : ℕ}
    {M₁ M₂ : Matrix (Fin k) (Fin n) K} (hM₁ : plueckerMinorVec M₁ ≠ 0) {c : K} (hc : c ≠ 0)
    (hprop : plueckerMinorVec M₂ = c • plueckerMinorVec M₁) :
    ∃! H : Matrix (Fin k) (Fin k) K, M₂ = H * M₁ ∧ IsUnit H ∧ H.det = c := by
  have hex : ∃ I₀ : PlueckerIdx n k, plueckerMinorVec M₁ I₀ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hM₁ (funext hnone)
  obtain ⟨I₀, hI₀⟩ := hex
  let P₁ : Matrix (Fin k) (Fin k) K := M₁.submatrix id (plueckerFun I₀)
  let P₂ : Matrix (Fin k) (Fin k) K := M₂.submatrix id (plueckerFun I₀)
  have hP₁_det : P₁.det ≠ 0 := hI₀
  have hP₂_det_eq : P₂.det = c * P₁.det := by
    have h := congrFun hprop I₀
    exact h
  have hP₂_det : P₂.det ≠ 0 := by rw [hP₂_det_eq]; exact mul_ne_zero hc hP₁_det
  have hP₁_unit : IsUnit P₁.det := Ne.isUnit hP₁_det
  have hP₂_unit : IsUnit P₂.det := Ne.isUnit hP₂_det
  let H : Matrix (Fin k) (Fin k) K := P₂ * P₁⁻¹
  have hH_det : H.det = c := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hP₂_det_eq,
      mul_assoc, mul_inv_cancel₀ hP₁_det, mul_one]
  have hH_unit : IsUnit H := (Matrix.isUnit_iff_isUnit_det H).mpr (hH_det ▸ Ne.isUnit hc)
  have hH_mul : M₂ = H * M₁ := by
    let N₁ : Matrix (Fin k) (Fin n) K := P₁⁻¹ * M₁
    let N₂ : Matrix (Fin k) (Fin n) K := P₂⁻¹ * M₂
    have hpiv (M : Matrix (Fin k) (Fin n) K)
        (hP : IsUnit (M.submatrix id (plueckerFun I₀)).det) :
        ((M.submatrix id (plueckerFun I₀))⁻¹ * M).submatrix id (plueckerFun I₀) = 1 := by
      have hsub : ((M.submatrix id (plueckerFun I₀))⁻¹ * M).submatrix id (plueckerFun I₀) =
          (M.submatrix id (plueckerFun I₀))⁻¹ * M.submatrix id (plueckerFun I₀) := by
        ext i j; simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply]
      rw [hsub, Matrix.nonsing_inv_mul _ hP]
    have hN₁_piv : N₁.submatrix id (plueckerFun I₀) = 1 := hpiv M₁ hP₁_unit
    have hN₂_piv : N₂.submatrix id (plueckerFun I₀) = 1 := hpiv M₂ hP₂_unit
    have hN_pl : plueckerMinorVec N₁ = plueckerMinorVec N₂ := by
      dsimp only [N₁, N₂]
      rw [plueckerMinorVec_mul, plueckerMinorVec_mul, hprop, smul_smul,
        Matrix.det_nonsing_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
        hP₂_det_eq, mul_inv, mul_right_comm c⁻¹ P₁.det⁻¹ c, inv_mul_cancel₀ hc, one_mul]
    have hN_eq : N₁ = N₂ := by
      ext u j
      have hentry (N : Matrix (Fin k) (Fin n) K) (hpiv : N.submatrix id (plueckerFun I₀) = 1) :
          N u j = (N.submatrix id (Function.update (plueckerFun I₀) u j)).det := by
        cases k with
        | zero => exact Fin.elim0 u
        | succ r =>
          rw [Matrix.det_succ_column (N.submatrix id (Function.update (plueckerFun I₀) u j)) u]
          rw [Fintype.sum_eq_single u]
          · have hsign : (-1 : K) ^ (u.val + u.val) = 1 := by
              rw [← two_mul, pow_mul, neg_one_sq, one_pow]
            have hsub : (N.submatrix id (Function.update (plueckerFun I₀) u j)).submatrix
                u.succAbove u.succAbove = 1 := by
              ext a b
              simp only [Matrix.submatrix_apply, id_eq,
                Function.update_of_ne (Fin.succAbove_ne u b)]
              have := congrFun (congrFun hpiv (u.succAbove a)) (u.succAbove b)
              simpa only [Matrix.submatrix_apply, id_eq, Matrix.one_apply,
                Fin.succAbove_right_injective.eq_iff] using this
            simp only [Matrix.submatrix_apply, id_eq, Function.update_self, hsign, one_mul, hsub,
              Matrix.det_one, mul_one]
          · intro i hi
            have hzero : ((N.submatrix id (Function.update (plueckerFun I₀) u j)).submatrix
                i.succAbove u.succAbove).det = 0 := by
              obtain ⟨u', hu'⟩ := Fin.exists_succAbove_eq hi.symm
              refine Matrix.det_eq_zero_of_row_eq_zero u' fun b => ?_
              simp only [Matrix.submatrix_apply, id_eq, hu',
                Function.update_of_ne (Fin.succAbove_ne u b)]
              have := congrFun (congrFun hpiv u) (u.succAbove b)
              simpa only [Matrix.submatrix_apply, id_eq, Matrix.one_apply,
                (Fin.succAbove_ne u b).symm, ↓reduceIte] using this
            rw [hzero, mul_zero]
      rw [hentry N₁ hN₁_piv, hentry N₂ hN₂_piv,
        ← plueckerAltEval_plueckerMinorVec N₁, ← plueckerAltEval_plueckerMinorVec N₂, hN_pl]
    calc M₂ = P₂ * N₂ := by
          dsimp only [N₂]
          rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv P₂ hP₂_unit, Matrix.one_mul]
      _ = P₂ * N₁ := by rw [hN_eq]
      _ = H * M₁ := by dsimp only [H, N₁]; rw [Matrix.mul_assoc]
  refine ⟨H, ⟨hH_mul, hH_unit, hH_det⟩, fun H' ⟨hH'mul, _, _⟩ => ?_⟩
  have hP₂' : P₂ = H' * P₁ := by
    ext i j
    have h := congrFun (congrFun hH'mul i) (plueckerFun I₀ j)
    simpa only [P₁, P₂, Matrix.submatrix_apply, id_eq, Matrix.mul_apply] using h
  calc H' = H' * (P₁ * P₁⁻¹) := by rw [Matrix.mul_nonsing_inv P₁ hP₁_unit, mul_one]
    _ = (H' * P₁) * P₁⁻¹ := by rw [Matrix.mul_assoc]
    _ = H := by rw [← hP₂']

/-- Helper constructor for strictly ordered pairs `(i, j)` in `PlueckerIdx 4 2`. -/
@[expose] def plueckerPair4 (i j : Fin 4) (hij : i < j) : PlueckerIdx 4 2 :=
  ⟨![i, j], fun a b hab => by
    fin_cases a <;> fin_cases b
    · exact absurd hab (lt_irrefl _)
    · exact hij
    · exact absurd hab (by decide)
    · exact absurd hab (lt_irrefl _)⟩

/-- Underlying pair tuple of `plueckerPair4 i j hij`. -/
@[simp] theorem plueckerPair4_val (i j : Fin 4) (hij : i < j) :
    (plueckerPair4 i j hij).val = ![i, j] := rfl

private theorem klein_quadric_alt_of_canonical {K : Type v} [Field K] (p : PlueckerIdx 4 2 → K)
    (hklein :
      let i01 := plueckerPair4 0 1 (by decide)
      let i02 := plueckerPair4 0 2 (by decide)
      let i03 := plueckerPair4 0 3 (by decide)
      let i12 := plueckerPair4 1 2 (by decide)
      let i13 := plueckerPair4 1 3 (by decide)
      let i23 := plueckerPair4 2 3 (by decide)
      p i01 * p i23 - p i02 * p i13 + p i03 * p i12 = 0) :
    ∀ a b c d : Fin 4,
      plueckerAltEval p ![a, b] * plueckerAltEval p ![c, d] -
        plueckerAltEval p ![a, c] * plueckerAltEval p ![b, d] +
        plueckerAltEval p ![a, d] * plueckerAltEval p ![b, c] = 0 := by
  let q (x y : Fin 4) : K := plueckerAltEval p ![x, y]
  have hdiag : ∀ x : Fin 4, q x x = 0 := fun x =>
    plueckerAltEval_of_not_injective p fun hinj =>
      absurd (hinj (show (![x, x] : Fin 2 → Fin 4) 0 = ![x, x] 1 from rfl)) (by decide)
  have hskew : ∀ x y : Fin 4, q y x = -q x y := fun x y => by
    have hcomp : ![y, x] = ![x, y] ∘ Equiv.swap (0 : Fin 2) 1 :=
      funext fun i => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    have h := plueckerAltEval_comp_perm p ![x, y] (Equiv.swap (0 : Fin 2) 1)
    rw [← hcomp, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)] at h
    simpa only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] using h
  have hval (x y : Fin 4) (hxy : x < y) : q x y = p (plueckerPair4 x y hxy) :=
    plueckerAltEval_sorted p (plueckerPair4 x y hxy)
  let Q (a b c d : Fin 4) : K := q a b * q c d - q a c * q b d + q a d * q b c
  have hQ_ab (a b c d : Fin 4) : Q b a c d = -Q a b c d := by dsimp only [Q]; rw [hskew a b]; ring
  have hQ_cd (a b c d : Fin 4) : Q a b d c = -Q a b c d := by dsimp only [Q]; rw [hskew c d]; ring
  have hQ_cd_ab (a b c d : Fin 4) : Q c d a b = Q a b c d := by
    dsimp only [Q]; rw [hskew a c, hskew b d, hskew a d, hskew b c]; ring
  have hQ_ac_bd (a b c d : Fin 4) : Q a c b d = -Q a b c d := by
    dsimp only [Q]; rw [hskew c b]; ring
  have hQ_eq (a b c d : Fin 4) (h : a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d) :
      Q a b c d = 0 := by
    dsimp only [Q]
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hdiag]; ring
    · rw [hdiag, hskew b a]; ring
    · rw [hdiag, hskew c a, hskew b a]; ring
    · rw [hdiag]; ring
    · rw [hdiag, hskew b c]; ring
    · rw [hdiag]; ring
  have hQ_sorted (a b c d : Fin 4) (hab : a < b) (hcd : c < d) : Q a b c d = 0 := by
    by_cases hdisj : a = c ∨ a = d ∨ b = c ∨ b = d
    · rcases hdisj with h | h | h | h <;> exact hQ_eq a b c d (by simp only [h, true_or, or_true])
    · push Not at hdisj
      have h0123 : Q 0 1 2 3 = 0 := by
        dsimp only [Q]
        rw [hval 0 1 (by decide), hval 2 3 (by decide), hval 0 2 (by decide),
          hval 1 3 (by decide), hval 0 3 (by decide), hval 1 2 (by decide)]
        exact hklein
      have hfin4 : (List.finRange 4).all (fun x => (List.finRange 4).all (fun y =>
          (List.finRange 4).all (fun z => (List.finRange 4).all (fun w =>
            !(decide (x < y) && decide (z < w) && decide (x ≠ z) && decide (x ≠ w) &&
              decide (y ≠ z) && decide (y ≠ w)) ||
            ((x == 0 && y == 1 && z == 2 && w == 3) || (x == 2 && y == 3 && z == 0 && w == 1) ||
             (x == 0 && y == 2 && z == 1 && w == 3) || (x == 1 && y == 3 && z == 0 && w == 2) ||
             (x == 0 && y == 3 && z == 1 && w == 2) || (x == 1 && y == 2 && z == 0 && w == 3)))))) =
          true := by decide
      have hbool := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
        (List.all_eq_true.mp hfin4 a (List.mem_finRange a)) b (List.mem_finRange b))
        c (List.mem_finRange c)) d (List.mem_finRange d)
      have hprem : (decide (a < b) && decide (c < d) && decide (a ≠ c) && decide (a ≠ d) &&
          decide (b ≠ c) && decide (b ≠ d)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨⟨⟨hab, hcd⟩, hdisj.1⟩, hdisj.2.1⟩, hdisj.2.2.1⟩, hdisj.2.2.2⟩
      rw [hprem] at hbool
      simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
        beq_iff_eq] at hbool
      have h0312 : Q 0 3 1 2 = 0 := by
        rw [← neg_neg (Q 0 3 1 2), ← hQ_cd 0 3 1 2, hQ_ac_bd 0 2 3 1, hQ_cd 0 2 1 3,
          hQ_ac_bd 0 1 2 3, h0123, neg_zero, neg_zero, neg_zero, neg_zero]
      rcases hbool with ((((⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ | ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩) |
          ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩) | ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩) |
          ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩) | ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
      · exact h0123
      · rw [hQ_cd_ab]; exact h0123
      · rw [hQ_ac_bd, h0123, neg_zero]
      · rw [hQ_cd_ab, hQ_ac_bd, h0123, neg_zero]
      · exact h0312
      · rw [hQ_cd_ab]; exact h0312
  have hQ_ab_lt (a b c d : Fin 4) (hab : a < b) : Q a b c d = 0 := by
    rcases lt_trichotomy c d with hcd | rfl | hdc
    · exact hQ_sorted a b c d hab hcd
    · exact hQ_eq a b c c (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    · rw [← neg_neg (Q a b c d), ← hQ_cd, hQ_sorted a b d c hab hdc, neg_zero]
  intro a b c d
  change Q a b c d = 0
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact hQ_ab_lt a b c d hab
  · exact hQ_eq a a c d (Or.inl rfl)
  · rw [← neg_neg (Q a b c d), ← hQ_ab, hQ_ab_lt b a c d hba, neg_zero]

/-- F. Klein's `G(2, 4)` quadric identity on `2 × 4` minors over any commutative ring `R`. -/
theorem klein_quadric_g24_minor_identity {R : Type u} [CommRing R]
    (M : Matrix (Fin 2) (Fin 4) R) :
    let i01 := plueckerPair4 0 1 (by decide)
    let i02 := plueckerPair4 0 2 (by decide)
    let i03 := plueckerPair4 0 3 (by decide)
    let i12 := plueckerPair4 1 2 (by decide)
    let i13 := plueckerPair4 1 3 (by decide)
    let i23 := plueckerPair4 2 3 (by decide)
    plueckerMinorVec M i01 * plueckerMinorVec M i23 -
      plueckerMinorVec M i02 * plueckerMinorVec M i13 +
      plueckerMinorVec M i03 * plueckerMinorVec M i12 = 0 := by
  simp only [plueckerMinorVec, plueckerPair4_val, Matrix.det_fin_two, Matrix.submatrix_apply,
    id_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- F. Klein's `G(2, 4)` quadric decomposability characterization (`iff`, over every field `K`). -/
theorem klein_quadric_g24_decomposable_iff {K : Type v} [Field K]
    {p : PlueckerIdx 4 2 → K} (hp : p ≠ 0) :
    let i01 := plueckerPair4 0 1 (by decide)
    let i02 := plueckerPair4 0 2 (by decide)
    let i03 := plueckerPair4 0 3 (by decide)
    let i12 := plueckerPair4 1 2 (by decide)
    let i13 := plueckerPair4 1 3 (by decide)
    let i23 := plueckerPair4 2 3 (by decide)
    (∃ (c : K) (M : Matrix (Fin 2) (Fin 4) K),
        c ≠ 0 ∧ Function.Injective M.vecMul ∧ p = c • plueckerMinorVec M) ↔
      p i01 * p i23 - p i02 * p i13 + p i03 * p i12 = 0 := by
  let i01 := plueckerPair4 0 1 (by decide)
  let i02 := plueckerPair4 0 2 (by decide)
  let i03 := plueckerPair4 0 3 (by decide)
  let i12 := plueckerPair4 1 2 (by decide)
  let i13 := plueckerPair4 1 3 (by decide)
  let i23 := plueckerPair4 2 3 (by decide)
  have hsum3 : ∀ (α0 : Fin 1 → Fin 4) (β0 : Fin 3 → Fin 4),
      (∑ t : Fin 3,
        (-1 : K) ^ t.val * plueckerAltEval p (Fin.snoc α0 (β0 t)) *
          plueckerAltEval p (β0 ∘ t.succAbove)) =
      plueckerAltEval p (Fin.snoc (α := fun _ => Fin 4) α0 (β0 0)) *
        plueckerAltEval p (β0 ∘ Fin.succAbove (0 : Fin 3)) -
      plueckerAltEval p (Fin.snoc (α := fun _ => Fin 4) α0 (β0 1)) *
        plueckerAltEval p (β0 ∘ Fin.succAbove (1 : Fin 3)) +
      plueckerAltEval p (Fin.snoc (α := fun _ => Fin 4) α0 (β0 2)) *
        plueckerAltEval p (β0 ∘ Fin.succAbove (2 : Fin 3)) := by
    intro α0 β0
    rw [Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, neg_one_sq,
      one_mul, neg_one_mul]
    ring
  have hfin2 (f g : Fin 2 → Fin 4) (h0 : f 0 = g 0) (h1 : f 1 = g 1) : f = g :=
    funext fun j => match j with | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1
  have hiff :
      SatisfiesSingleSwapPluecker p ↔ p i01 * p i23 - p i02 * p i13 + p i03 * p i12 = 0 := by
    constructor
    · intro hss
      have h := hss 1 rfl i01 i23 (1 : Fin 2)
      dsimp only at h
      let α0 : Fin 1 → Fin 4 := i01.val ∘ Fin.succAbove (1 : Fin 2)
      let β0 : Fin 3 → Fin 4 := Fin.cons (i01.val 1) i23.val
      have hsn0 : Fin.snoc (α := fun _ => Fin 4) α0 (β0 0) = i01.val := hfin2 _ _ rfl rfl
      have hsn1 : Fin.snoc (α := fun _ => Fin 4) α0 (β0 1) = i02.val := hfin2 _ _ rfl rfl
      have hsn2 : Fin.snoc (α := fun _ => Fin 4) α0 (β0 2) = i03.val := hfin2 _ _ rfl rfl
      have hbt0 : β0 ∘ Fin.succAbove (0 : Fin 3) = i23.val := hfin2 _ _ rfl rfl
      have hbt1 : β0 ∘ Fin.succAbove (1 : Fin 3) = i13.val := hfin2 _ _ rfl rfl
      have hbt2 : β0 ∘ Fin.succAbove (2 : Fin 3) = i12.val := hfin2 _ _ rfl rfl
      rw [hsum3 α0 β0, hsn0, hsn1, hsn2, hbt0, hbt1, hbt2,
        plueckerAltEval_sorted, plueckerAltEval_sorted, plueckerAltEval_sorted,
        plueckerAltEval_sorted, plueckerAltEval_sorted, plueckerAltEval_sorted] at h
      exact h
    · intro hklein r hk I J u
      cases hk
      dsimp only
      let α0 : Fin 1 → Fin 4 := I.val ∘ u.succAbove
      let β0 : Fin 3 → Fin 4 := Fin.cons (I.val u) J.val
      let a : Fin 4 := I.val (u.succAbove (0 : Fin 1))
      let b : Fin 4 := I.val u
      let c : Fin 4 := J.val (0 : Fin 2)
      let d : Fin 4 := J.val (1 : Fin 2)
      have hsn0 : Fin.snoc (α := fun _ => Fin 4) α0 (β0 0) = ![a, b] := hfin2 _ _ rfl rfl
      have hsn1 : Fin.snoc (α := fun _ => Fin 4) α0 (β0 1) = ![a, c] := hfin2 _ _ rfl rfl
      have hsn2 : Fin.snoc (α := fun _ => Fin 4) α0 (β0 2) = ![a, d] := hfin2 _ _ rfl rfl
      have hbt0 : β0 ∘ Fin.succAbove (0 : Fin 3) = ![c, d] := hfin2 _ _ rfl rfl
      have hbt1 : β0 ∘ Fin.succAbove (1 : Fin 3) = ![b, d] := hfin2 _ _ rfl rfl
      have hbt2 : β0 ∘ Fin.succAbove (2 : Fin 3) = ![b, c] := hfin2 _ _ rfl rfl
      rw [hsum3 α0 β0, hsn0, hsn1, hsn2, hbt0, hbt1, hbt2]
      exact klein_quadric_alt_of_canonical p hklein a b c d
  exact (grassmann_pluecker_decomposable_iff hp).left.trans hiff

end Cslib.Algebra.PBWAndGrassmannPlucker
