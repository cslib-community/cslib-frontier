/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.MultivariateQuadratic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Pi

/-!
# MAYO whipped multivariate-quadratic map and oil-space linearization

This module formalizes the scheme-specific algebraic core of the Round-3 MAYO signature scheme
([BeullensCamposCeliHessKannwischer2026], Chapter 1, pp. 1–2) directly on top of Mathlib's
`QuadraticMap` and `Cslib.MultivariateQuadraticMap`.

Given a quadratic map `P : QuadraticMap R V W` (in particular, any
`Cslib.MultivariateQuadraticMap R I O`) and public linear mixing operators
`E : Fin k → Fin k → (W →ₗ[R] W')`, MAYO forms the whipped quadratic map
`P* : QuadraticMap R (Fin k → V) W'` defined by

```text
P*(x₀, …, x_{k-1}) = ∑ i, E i i (P (x i)) + ∑ i < j, E i j (P'(x i, x j)),
```

where `P' = QuadraticMap.polar P`. Whenever `P` vanishes on an oil subspace `O ⊆ V`, the whipped
map `P*` vanishes on the product oil subspace `O^k ⊆ V^k` (`oilProductSpace O k`). Adding an
explicit message/salt-dependent linear map `L : (Fin k → V) →ₗ[R] W'` preserves affine
linearization on every coset `v + O^k`: for `o ∈ O^k`,

```text
P*(v + o) + L (v + o) = (P*(v) + L v) + whippedLinearMap P E L v o,
```

valid over any commutative ring `R`, including characteristic two.

This module covers only the algebraic whipped map, product oil-space vanishing, and signing
linearization. It does not formalize `GF(16)` byte encoding, concrete MDS matrices `Z`/`Eᵢⱼ`,
AES/SHAKE expansion, Algorithms 2 and 4–10, signing retries, Lemma 1's rank-failure bound,
OV/MTWMQ assumptions, or ROM/QROM security reductions.

## Main definitions

* `Cslib.Crypto.MAYO.oilProductSpace`: the `k`-fold product oil subspace `O^k` built via
  `Submodule.pi`.
* `Cslib.Crypto.MAYO.whippedMap`: MAYO's whipped quadratic map `P*` as a `QuadraticMap` on
  `Fin k → V`.
* `Cslib.Crypto.MAYO.whippedLinearMap`: the `R`-linear map `(whippedMap P E).polarBilin v + L` in
  the oil variables.

## Main results

* `Cslib.Crypto.MAYO.whippedMap_apply`: exact evaluation of `P*` into diagonal and `i < j` polar
  terms.
* `Cslib.Crypto.MAYO.polar_whippedMap_apply`: exact characteristic-independent polar form of `P*`.
* `Cslib.Crypto.MAYO.vanishesOn_whippedMap`: `P*` vanishes on `O^k` whenever `P` vanishes on `O`.
* `Cslib.Crypto.MAYO.whippedMap_add_linear_of_mem`: affine linearization of `P*(v + o) + L(v + o)`
  for `o ∈ O^k`.
* `Cslib.Crypto.MAYO.whippedMap_add_linear_eq_iff`: equivalence between MAYO's verification
  equation `P*(v + o) + L(v + o) = t` and the linear system in `o ∈ O^k`.

## References

* [Ward Beullens et al., *MAYO: Round 3 Version*][BeullensCamposCeliHessKannwischer2026],
  Chapter 1, printed pp. 1–2; PDF SHA-256
  `1fc7561dc8ffdbe36c101b985266e4d3c8aa88fa580e18ead215a80ac7bb371f`.
-/

public section

namespace Cslib.Crypto.MAYO

variable {R V W W' : Type*} [CommRing R]
variable [AddCommGroup V] [Module R V]
variable [AddCommGroup W] [Module R W]
variable [AddCommGroup W'] [Module R W']

/-- The `k`-fold product oil subspace `O^k ⊆ V^k`, built directly from Mathlib's `Submodule.pi`. -/
@[expose] def oilProductSpace (O : Submodule R V) (k : ℕ) : Submodule R (Fin k → V) :=
  Submodule.pi Set.univ fun _ : Fin k => O

/-- Membership in `oilProductSpace O k` holds componentwise. -/
@[simp]
theorem mem_oilProductSpace {O : Submodule R V} {k : ℕ} {x : Fin k → V} :
    x ∈ oilProductSpace O k ↔ ∀ i : Fin k, x i ∈ O := by
  simp [oilProductSpace, Submodule.mem_pi]

/-- The MAYO whipped quadratic map
`P*(x₀, …, x_{k-1}) = ∑ i, E i i (P (x i)) + ∑ i < j, E i j (P'(x i, x j))`
([BeullensCamposCeliHessKannwischer2026], Chapter 1, pp. 1–2), assembled directly as a
`QuadraticMap` over any commutative ring (including characteristic two). -/
@[expose] def whippedMap {k : ℕ} (P : QuadraticMap R V W)
    (E : Fin k → Fin k → (W →ₗ[R] W')) : QuadraticMap R (Fin k → V) W' :=
  let proj (i : Fin k) : (Fin k → V) →ₗ[R] V := LinearMap.proj (R := R) (φ := fun _ => V) i
  (∑ i : Fin k, (E i i).compQuadraticMap (P.comp (proj i))) +
    ∑ i : Fin k, ∑ j : Fin k with i < j,
      LinearMap.BilinMap.toQuadraticMap
        ((P.polarBilin.compr₂ (E i j)).compl₁₂ (proj i) (proj j))

/-- Exact evaluation of the whipped quadratic map `P*` into its diagonal terms `E i i (P (x i))`
and strictly upper off-diagonal polar terms `E i j (P'(x i, x j))` for `i < j`
([BeullensCamposCeliHessKannwischer2026], Chapter 1, pp. 1–2). -/
@[simp]
theorem whippedMap_apply {k : ℕ} (P : QuadraticMap R V W)
    (E : Fin k → Fin k → (W →ₗ[R] W')) (x : Fin k → V) :
    whippedMap P E x =
      (∑ i : Fin k, E i i (P (x i))) +
        ∑ i : Fin k, ∑ j : Fin k with i < j, E i j (QuadraticMap.polar P (x i) (x j)) := by
  simp only [whippedMap, add_apply, sum_apply, LinearMap.compQuadraticMap_apply,
    QuadraticMap.comp_apply, LinearMap.proj_apply, LinearMap.BilinMap.toQuadraticMap_apply,
    LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, QuadraticMap.polarBilin_apply_apply]

private theorem polar_sum {ι M : Type*} [AddCommGroup M] [Module R M] (s : Finset ι)
    (Q : ι → QuadraticMap R M W') (x y : M) :
    QuadraticMap.polar (⇑(∑ i ∈ s, Q i)) x y = ∑ i ∈ s, QuadraticMap.polar (Q i) x y := by
  simp only [QuadraticMap.polar, sum_apply, Finset.sum_sub_distrib]

/-- Exact bilinear polar form of the whipped quadratic map `P*`, valid in every characteristic. -/
theorem polar_whippedMap_apply {k : ℕ} (P : QuadraticMap R V W)
    (E : Fin k → Fin k → (W →ₗ[R] W')) (x y : Fin k → V) :
    QuadraticMap.polar (whippedMap P E) x y =
      (∑ i : Fin k, E i i (QuadraticMap.polar P (x i) (y i))) +
        ∑ i : Fin k, ∑ j : Fin k with i < j,
          E i j (QuadraticMap.polar P (x i) (y j) + QuadraticMap.polar P (x j) (y i)) := by
  dsimp only [whippedMap]
  rw [FunLike.coe_add, QuadraticMap.polar_add, polar_sum, polar_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [QuadraticMap.polar]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [polar_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.BilinMap.polar_toQuadraticMap]
    simp only [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, LinearMap.proj_apply,
      QuadraticMap.polarBilin_apply_apply, map_add]
    rw [QuadraticMap.polar_comm P (y i) (x j)]

/-- If `P` vanishes on an oil subspace `O`, then the whipped map `P*` vanishes on the product oil
subspace `O^k` ([BeullensCamposCeliHessKannwischer2026], Chapter 1, pp. 1–2). -/
theorem vanishesOn_whippedMap {k : ℕ} {P : QuadraticMap R V W}
    {E : Fin k → Fin k → (W →ₗ[R] W')} {O : Submodule R V}
    (hP : MultivariateQuadraticMap.VanishesOn P O) :
    MultivariateQuadraticMap.VanishesOn (whippedMap P E) (oilProductSpace O k) := by
  intro o ho
  rw [mem_oilProductSpace] at ho
  rw [whippedMap_apply]
  have hdiag : ∀ i : Fin k, E i i (P (o i)) = 0 := fun i => by
    rw [hP (o i) (ho i), map_zero]
  have hoff : ∀ i j : Fin k, E i j (QuadraticMap.polar P (o i) (o j)) = 0 := fun i j => by
    have hpol : QuadraticMap.polar P (o i) (o j) = 0 := hP.polarBilin_eq_zero (ho i) (ho j)
    rw [hpol, map_zero]
  simp [hdiag, hoff]

/-- The `R`-linear map in the oil variables `o ∈ O^k` obtained by fixing vinegar vectors `v` in
MAYO's Round-3 verification map `x ↦ P*(x) + L(x)`, combining `(whippedMap P E).polarBilin v` with
the explicit message/salt-dependent linear map `L`
([BeullensCamposCeliHessKannwischer2026], Chapter 1, pp. 1–2). -/
@[expose] def whippedLinearMap {k : ℕ} (P : QuadraticMap R V W)
    (E : Fin k → Fin k → (W →ₗ[R] W')) (L : (Fin k → V) →ₗ[R] W') (v : Fin k → V) :
    (Fin k → V) →ₗ[R] W' :=
  (whippedMap P E).polarBilin v + L

/-- Explicit diagonal, strictly upper (`i < j`), and linear-term formula for the MAYO signing
linear map `whippedLinearMap P E L v`. -/
theorem whippedLinearMap_apply {k : ℕ} (P : QuadraticMap R V W)
    (E : Fin k → Fin k → (W →ₗ[R] W')) (L : (Fin k → V) →ₗ[R] W') (v o : Fin k → V) :
    whippedLinearMap P E L v o =
      (∑ i : Fin k, E i i (QuadraticMap.polar P (v i) (o i))) +
        (∑ i : Fin k, ∑ j : Fin k with i < j,
          E i j (QuadraticMap.polar P (v i) (o j) + QuadraticMap.polar P (v j) (o i))) +
        L o := by
  simp only [whippedLinearMap, LinearMap.add_apply, QuadraticMap.polarBilin_apply_apply,
    polar_whippedMap_apply]

/-- Affine linearization of MAYO's Round-3 verification map `P*(v + o) + L(v + o)` on `v + O^k`:
whenever `P` vanishes on `O` and `o ∈ O^k`, evaluating at `v + o` equals the fixed value
`P*(v) + L(v)` plus the `R`-linear map `whippedLinearMap P E L v` applied to `o`
([BeullensCamposCeliHessKannwischer2026], Chapter 1, pp. 1–2). -/
theorem whippedMap_add_linear_of_mem {k : ℕ} {P : QuadraticMap R V W}
    {E : Fin k → Fin k → (W →ₗ[R] W')} {O : Submodule R V}
    (hP : MultivariateQuadraticMap.VanishesOn P O) (L : (Fin k → V) →ₗ[R] W')
    (v : Fin k → V) {o : Fin k → V} (ho : o ∈ oilProductSpace O k) :
    whippedMap P E (v + o) + L (v + o) =
      (whippedMap P E v + L v) + whippedLinearMap P E L v o := by
  rw [MultivariateQuadraticMap.map_add_of_mem (vanishesOn_whippedMap hP) v ho, map_add]
  simp only [whippedLinearMap, LinearMap.add_apply]
  abel

/-- For `o ∈ O^k`, `v + o` satisfies MAYO's Round-3 verification equation
`P*(v + o) + L(v + o) = t` if and only if `o` solves the linear system
`whippedLinearMap P E L v o = t - (P*(v) + L(v))`. -/
theorem whippedMap_add_linear_eq_iff {k : ℕ} {P : QuadraticMap R V W}
    {E : Fin k → Fin k → (W →ₗ[R] W')} {O : Submodule R V}
    (hP : MultivariateQuadraticMap.VanishesOn P O) (L : (Fin k → V) →ₗ[R] W')
    (v : Fin k → V) {o : Fin k → V} (ho : o ∈ oilProductSpace O k) (t : W') :
    whippedMap P E (v + o) + L (v + o) = t ↔
      whippedLinearMap P E L v o = t - (whippedMap P E v + L v) := by
  rw [whippedMap_add_linear_of_mem hP L v ho, eq_sub_iff_add_eq']

end Cslib.Crypto.MAYO
