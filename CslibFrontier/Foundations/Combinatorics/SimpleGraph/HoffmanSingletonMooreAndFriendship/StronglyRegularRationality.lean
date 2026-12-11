/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.HoffmanSingletonMooreAndFriendship.MooreBoundsAndStronglyRegular

import CslibFrontier.Tactic.SumRing
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tier 1 Strongly Regular Graph Rationality and Multiplicity Integrality

Pure-`ℚ`/`ℤ` (`assert_not_exists Real`) proof of the Bose (1963) eigenvalue rationality and
multiplicity integrality dichotomy for strongly regular graphs.

## Main results

* `Cslib.Combinatorics.MooreAndFriendship.IsStronglyRegular`
  (`.rationality_and_multiplicity_integrality`):
  every connected non-complete `SRG(v, k, λ, μ)` (`1 ≤ k`, `k + 1 < v`, `1 ≤ μ`) has positive
  discriminant `1 ≤ srgDiscriminant k lam mu`, and either has non-square discriminant with
  conference parameters `(4μ + 1, 2μ, μ - 1, μ)` (`srgTraceOrth = 0`) or has square discriminant
  `d ^ 2` with positive integer multiplicities `mp + mm = v - 1` satisfying
  `d * (mp - mm) = srgTraceOrth v k lam mu`.

## Implementation notes

* The proof avoids `Real` entirely by working with the shifted symmetric operator
  `M = 2 A + (μ - λ) I` over `ℚ` restricted to the zero-sum hyperplane `1^⊥`.
* When `Δ` is not a square in `ℤ` (hence not in `ℚ`), repeated `2`-dimensional Gram–Schmidt
  splitting (`orthComplEquiv` and `symm_involution_split_dim_two`) peels off traceless `2 × 2`
  invariant blocks `span{x, M x}` until `1^⊥` is exhausted, proving `trace(M|_{1^⊥}) = 0`.
* When `Δ = d ^ 2`, rational spectral idempotents `P = (2d)⁻¹ (dI + B)` and
  `Q = (2d)⁻¹ (dI - B)` decompose `ℚ^{v - 1} ≃ range P × range Q`, giving integer multiplicities
  directly via `Module.finrank`.

## References

* R. C. Bose, *Strongly regular graphs, partial geometries and partially balanced designs* (1963).
* C. Godsil and G. Royle, *Algebraic Graph Theory* [GodsilRoyle2001].
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.MooreAndFriendship

open scoped BigOperators Matrix

universe u

/-! ### 1. Pure-`ℚ` symmetric involution and spectral idempotent lemmas -/

private def pair2 (a b : ℚ) : Fin 2 → ℚ :=
  fun i => if i = 0 then a else b

private def orthComplSubmodule {n : ℕ} (U : Submodule ℚ (Fin n → ℚ))
    (x y : Fin n → ℚ) : Submodule ℚ (Fin n → ℚ) where
  carrier := {z | z ∈ U ∧ dotProduct x z = 0 ∧ dotProduct y z = 0}
  add_mem' := fun {a b} ha hb =>
    ⟨U.add_mem ha.left hb.left,
      by rw [dotProduct_add, ha.right.left, hb.right.left, add_zero],
      by rw [dotProduct_add, ha.right.right, hb.right.right, add_zero]⟩
  zero_mem' := ⟨U.zero_mem, dotProduct_zero x, dotProduct_zero y⟩
  smul_mem' := fun r {a} ha =>
    ⟨U.smul_mem r ha.left,
      by rw [dotProduct_smul, ha.right.left, smul_zero],
      by rw [dotProduct_smul, ha.right.right, smul_zero]⟩

private def orthComplProj {n : ℕ} (x y z : Fin n → ℚ) : Fin n → ℚ :=
  z - (dotProduct x z / dotProduct x x) • x - (dotProduct y z / dotProduct y y) • y

private theorem orthComplProj_mem {n : ℕ} (U : Submodule ℚ (Fin n → ℚ))
    {x y : Fin n → ℚ} (hxU : x ∈ U) (hyU : y ∈ U)
    (hα0 : dotProduct x x ≠ 0) (hγ0 : dotProduct y y ≠ 0) (hxy0 : dotProduct x y = 0)
    (u : U) : orthComplProj x y u.val ∈ orthComplSubmodule U x y := by
  refine ⟨U.sub_mem (U.sub_mem u.property (U.smul_mem _ hxU)) (U.smul_mem _ hyU), ?_, ?_⟩
  · rw [orthComplProj, dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul, hxy0,
      smul_eq_mul, smul_eq_mul, mul_zero, sub_zero]
    field_simp [hα0]
    ring
  · have hyx0 : dotProduct y x = 0 := by rwa [dotProduct_comm]
    rw [orthComplProj, dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul, hyx0,
      smul_eq_mul, smul_eq_mul, mul_zero, sub_zero]
    field_simp [hγ0]
    ring

private theorem orthComplProj_add {n : ℕ} (x y a b : Fin n → ℚ) :
    orthComplProj x y (a + b) = orthComplProj x y a + orthComplProj x y b := by
  simp only [orthComplProj, dotProduct_add, add_div, add_smul]
  abel

private theorem orthComplProj_smul {n : ℕ} (x y : Fin n → ℚ) (r : ℚ) (a : Fin n → ℚ) :
    orthComplProj x y (r • a) = r • orthComplProj x y a := by
  simp only [orthComplProj, dotProduct_smul, smul_eq_mul]
  ext j
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem orthComplEquiv_right_inv {n : ℕ} {U : Submodule ℚ (Fin n → ℚ)}
    {x y : Fin n → ℚ} (hα0 : dotProduct x x ≠ 0) (hγ0 : dotProduct y y ≠ 0)
    (hxy0 : dotProduct x y = 0) (p : (Fin 2 → ℚ) × orthComplSubmodule U x y) :
    pair2 (dotProduct x (p.fst 0 • x + p.fst 1 • y + p.snd.val) / dotProduct x x)
        (dotProduct y (p.fst 0 • x + p.fst 1 • y + p.snd.val) / dotProduct y y) = p.fst ∧
      orthComplProj x y (p.fst 0 • x + p.fst 1 • y + p.snd.val) = p.snd.val := by
  have hyx0 : dotProduct y x = 0 := by rwa [dotProduct_comm]
  have hxp : dotProduct x (p.fst 0 • x + p.fst 1 • y + p.snd.val) / dotProduct x x = p.fst 0 := by
    rw [dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, hxy0,
      p.snd.property.right.left, smul_eq_mul, smul_eq_mul, mul_zero, add_zero, add_zero]
    field_simp [hα0]
  have hyp : dotProduct y (p.fst 0 • x + p.fst 1 • y + p.snd.val) / dotProduct y y = p.fst 1 := by
    rw [dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, hyx0,
      p.snd.property.right.right, smul_eq_mul, smul_eq_mul, mul_zero, zero_add, add_zero]
    field_simp [hγ0]
  refine ⟨funext fun i => by
    rw [hxp, hyp]
    fin_cases i <;> simp [pair2], ?_⟩
  rw [orthComplProj, hxp, hyp]
  abel

/-- Orthogonal direct-sum splitting `U ≃ₗ[ℚ] (Fin 2 → ℚ) × U'` along two nonzero orthogonal vectors
`x, y ∈ U`. -/
private noncomputable def orthComplEquiv {n : ℕ} (U : Submodule ℚ (Fin n → ℚ))
    {x y : Fin n → ℚ} (hxU : x ∈ U) (hyU : y ∈ U)
    (hα0 : dotProduct x x ≠ 0) (hγ0 : dotProduct y y ≠ 0) (hxy0 : dotProduct x y = 0) :
    U ≃ₗ[ℚ] ((Fin 2 → ℚ) × orthComplSubmodule U x y) where
  toFun u :=
    (pair2 (dotProduct x u.val / dotProduct x x) (dotProduct y u.val / dotProduct y y),
      ⟨orthComplProj x y u.val, orthComplProj_mem U hxU hyU hα0 hγ0 hxy0 u⟩)
  map_add' u₁ u₂ := Prod.ext
    (funext fun i => by
      simp only [Prod.fst_add, Pi.add_apply, pair2, Submodule.coe_add, dotProduct_add, add_div]
      split_ifs <;> rfl)
    (Subtype.ext (orthComplProj_add x y u₁.val u₂.val))
  map_smul' r u := Prod.ext
    (funext fun i => by
      simp only [RingHom.id_apply, Prod.smul_fst, Pi.smul_apply, pair2, SetLike.val_smul,
        dotProduct_smul, smul_eq_mul, mul_div_assoc]
      split_ifs <;> rfl)
    (Subtype.ext (orthComplProj_smul x y r u.val))
  invFun p := ⟨p.fst 0 • x + p.fst 1 • y + p.snd.val,
    U.add_mem (U.add_mem (U.smul_mem (p.fst 0) hxU) (U.smul_mem (p.fst 1) hyU))
      p.snd.property.left⟩
  left_inv u := Subtype.ext <| by
    simp only [orthComplProj, pair2, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
      OfNat.ofNat_ne_one]
    abel
  right_inv p := Prod.ext
    (orthComplEquiv_right_inv hα0 hγ0 hxy0 p).left
    (Subtype.ext (orthComplEquiv_right_inv hα0 hγ0 hxy0 p).right)

/-- Peeling off a traceless `2`-dimensional invariant subspace `span{x, Bx}` from `U` when
`B² = Δ • I` on `U` with `¬ IsSquare Δ`. -/
private theorem symm_involution_split_dim_two {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℚ} {Δ : ℚ} (hnotSq : ¬ IsSquare Δ)
    (U : Submodule ℚ (Fin n → ℚ))
    (hInvU : ∀ u ∈ U, B.mulVec u ∈ U)
    (hSymmU : ∀ u ∈ U, ∀ w ∈ U, dotProduct (B.mulVec u) w = dotProduct u (B.mulVec w))
    (hSqU : ∀ u ∈ U, B.mulVec (B.mulVec u) = Δ • u)
    {x : Fin n → ℚ} (hxU : x ∈ U) (hx0 : x ≠ 0) :
    ∃ (U' : Submodule ℚ (Fin n → ℚ)) (hInvU' : ∀ z ∈ U', B.mulVec z ∈ U'),
      U' ≤ U ∧ Module.finrank ℚ U' < Module.finrank ℚ U ∧
      LinearMap.trace ℚ U (LinearMap.restrict B.mulVecLin hInvU) =
        LinearMap.trace ℚ U' (LinearMap.restrict B.mulVecLin hInvU') := by
  -- Gram–Schmidt orthogonalize `(x, B x)` to get `y = B x - c • x ∈ U`.
  let α : ℚ := dotProduct x x
  have hα0 : α ≠ 0 := dotProduct_self_eq_zero.not.mpr hx0
  let c : ℚ := dotProduct x (B.mulVec x) / α
  let y : Fin n → ℚ := B.mulVec x - c • x
  have hyU : y ∈ U := U.sub_mem (hInvU x hxU) (U.smul_mem c hxU)
  have hxy0 : dotProduct x y = 0 := by
    dsimp only [y, c]
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    change dotProduct x (B.mulVec x) - (dotProduct x (B.mulVec x) / α) * α = 0
    field_simp [hα0]
    ring
  have hBxBx : dotProduct (B.mulVec x) (B.mulVec x) = Δ * α := by
    rw [hSymmU x hxU (B.mulVec x) (hInvU x hxU), hSqU x hxU, dotProduct_smul,
      smul_eq_mul, mul_comm]
  have hγ_eq : dotProduct y y = (Δ - c ^ 2) * α := by
    have h1 : dotProduct y y = dotProduct (B.mulVec x - c • x) (B.mulVec x - c • x) := rfl
    rw [h1, dotProduct_sub, sub_dotProduct, sub_dotProduct, dotProduct_smul, dotProduct_smul,
      smul_dotProduct, smul_dotProduct, dotProduct_comm (B.mulVec x) x, hBxBx]
    simp only [smul_eq_mul]
    change Δ * α - c * dotProduct x (B.mulVec x) -
      (c * dotProduct x (B.mulVec x) - c * (c * α)) = (Δ - c ^ 2) * α
    dsimp only [c]
    field_simp [hα0]
    ring
  have hγ0 : dotProduct y y ≠ 0 := by
    rw [hγ_eq]
    exact mul_ne_zero (fun h => hnotSq ⟨c, by linear_combination h⟩) hα0
  have hBx : B.mulVec x = c • x + y := by
    dsimp only [y]
    abel
  have hBy : B.mulVec y = (Δ - c ^ 2) • x - c • y := by
    have h1 : B.mulVec y = B.mulVec (B.mulVec x) - c • B.mulVec x := by
      dsimp only [y]
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
    rw [h1, hSqU x hxU, hBx]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  -- Restrict to the `B`-invariant orthogonal complement `U'` of `span{x, y}` inside `U`.
  let U' := orthComplSubmodule U x y
  have hInvU' : ∀ z ∈ U', B.mulVec z ∈ U' := by
    intro z hz
    refine ⟨hInvU z hz.left, ?_, ?_⟩
    · rw [← hSymmU x hxU z hz.left, hBx, add_dotProduct, smul_dotProduct,
        hz.right.left, hz.right.right, smul_zero, add_zero]
    · rw [← hSymmU y hyU z hz.left, hBy, sub_dotProduct, smul_dotProduct,
        smul_dotProduct, hz.right.left, hz.right.right, smul_zero, smul_zero, sub_zero]
  let eSplit := orthComplEquiv U hxU hyU hα0 hγ0 hxy0
  have hfin : Module.finrank ℚ U' < Module.finrank ℚ U := by
    have hfr := LinearEquiv.finrank_eq eSplit
    rw [Module.finrank_prod, Module.finrank_fin_fun] at hfr
    dsimp only [U']
    omega
  -- Conjugate `B|_U` across `eSplit` into the traceless `2 × 2` block `M₂` plus `B|_{U'}`.
  let M₂ : Matrix (Fin 2) (Fin 2) ℚ := fun i j =>
    if i = 0 then (if j = 0 then c else Δ - c ^ 2) else (if j = 0 then 1 else -c)
  let T : U →ₗ[ℚ] U := LinearMap.restrict B.mulVecLin hInvU
  let T' : U' →ₗ[ℚ] U' := LinearMap.restrict B.mulVecLin hInvU'
  have hconj : eSplit.toLinearMap ∘ₗ T ∘ₗ eSplit.symm.toLinearMap =
      LinearMap.prodMap M₂.mulVecLin T' := by
    apply LinearMap.ext
    intro p
    have hval : B.mulVec (eSplit.symm p).val =
        (c * p.fst 0 + (Δ - c ^ 2) * p.fst 1) • x +
          (p.fst 0 - c * p.fst 1) • y + B.mulVec p.snd.val := by
      change B.mulVec (p.fst 0 • x + p.fst 1 • y + p.snd.val) = _
      rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hBx, hBy]
      ext j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have heq : T (eSplit.symm p) =
        eSplit.symm (pair2 (c * p.fst 0 + (Δ - c ^ 2) * p.fst 1) (p.fst 0 - c * p.fst 1),
          T' p.snd) := by
      apply Subtype.ext
      change B.mulVec (eSplit.symm p).val =
        pair2 (c * p.fst 0 + (Δ - c ^ 2) * p.fst 1) (p.fst 0 - c * p.fst 1) 0 • x +
          pair2 (c * p.fst 0 + (Δ - c ^ 2) * p.fst 1) (p.fst 0 - c * p.fst 1) 1 • y +
          B.mulVec p.snd.val
      rw [hval]
      simp [pair2]
    change eSplit (T (eSplit.symm p)) = (M₂.mulVecLin p.fst, T' p.snd)
    rw [heq, eSplit.apply_symm_apply]
    refine Prod.ext ?_ rfl
    ext i
    change pair2 (c * p.fst 0 + (Δ - c ^ 2) * p.fst 1) (p.fst 0 - c * p.fst 1) i =
      (M₂.mulVecLin p.fst) i
    rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    fin_cases i
    · simp [pair2, M₂]
    · simp only [pair2, M₂, Fin.mk_one, Fin.isValue, ↓reduceIte, Fin.reduceEq]
      ring
  have htrM₂ : M₂.trace = 0 := by
    rw [Matrix.trace, Fin.sum_univ_two]
    change M₂ 0 0 + M₂ 1 1 = 0
    simp only [M₂, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
    ring
  refine ⟨U', hInvU', fun _ hz => hz.left, hfin, ?_⟩
  rw [← LinearMap.trace_conj' T eSplit, LinearEquiv.conj_apply, LinearMap.comp_assoc, hconj,
    LinearMap.trace_prodMap', Matrix.trace_mulVecLin_eq, htrM₂, zero_add]

private theorem symm_involution_trace_zero_of_not_isSquare {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℚ} {Δ : ℚ}
    (hnotSq : ¬ IsSquare Δ)
    (U : Submodule ℚ (Fin n → ℚ))
    (hInv : ∀ u ∈ U, B.mulVec u ∈ U)
    (hSymm : ∀ u ∈ U, ∀ w ∈ U, dotProduct (B.mulVec u) w = dotProduct u (B.mulVec w))
    (hSq : ∀ u ∈ U, B.mulVec (B.mulVec u) = Δ • u) :
    LinearMap.trace ℚ U (LinearMap.restrict B.mulVecLin hInv) = 0 := by
  suffices ∀ m : ℕ, ∀ (U : Submodule ℚ (Fin n → ℚ)), Module.finrank ℚ U = m →
      ∀ (hInvU : ∀ u ∈ U, B.mulVec u ∈ U),
      (∀ u ∈ U, ∀ w ∈ U, dotProduct (B.mulVec u) w = dotProduct u (B.mulVec w)) →
      (∀ u ∈ U, B.mulVec (B.mulVec u) = Δ • u) →
      LinearMap.trace ℚ U (LinearMap.restrict B.mulVecLin hInvU) = 0 from
    this (Module.finrank ℚ U) U rfl hInv hSymm hSq
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro U hm hInvU hSymmU hSqU
    by_cases hU0 : ∀ u : U, u = 0
    · have : Subsingleton U := ⟨fun a b => (hU0 a).trans (hU0 b).symm⟩
      have h0 : LinearMap.restrict B.mulVecLin hInvU = 0 := Subsingleton.elim _ _
      rw [h0, map_zero]
    · push Not at hU0
      obtain ⟨⟨x, hxU⟩, hx_ne⟩ := hU0
      have hx0 : x ≠ 0 := fun h => hx_ne (Subtype.ext h)
      obtain ⟨U', hInvU', hle, hfin, htr⟩ :=
        symm_involution_split_dim_two hnotSq U hInvU hSymmU hSqU hxU hx0
      rw [htr]
      exact ih (Module.finrank ℚ U') (hm ▸ hfin) U' rfl hInvU'
        (fun u hu w hw => hSymmU u (hle hu) w (hle hw))
        (fun u hu => hSqU u (hle hu))

private theorem trace_and_mult_of_sq_eq_smul {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℚ) {d : ℕ} (hd : 1 ≤ d)
    (hSq : B * B = ((d : ℚ) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℚ)) :
    ∃ mp mm : ℕ, mp + mm = n ∧
      (d : ℚ) * ((mp : ℚ) - (mm : ℚ)) = B.trace := by
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2d0 : (2 * (d : ℚ)) ≠ 0 := mul_ne_zero two_ne_zero hd0
  -- Construct orthogonal spectral idempotents `P` (eigenvalue `+d`) and `Q` (eigenvalue `-d`).
  let P : Matrix (Fin n) (Fin n) ℚ := (2 * (d : ℚ))⁻¹ • ((d : ℚ) • 1 + B)
  let Q : Matrix (Fin n) (Fin n) ℚ := (2 * (d : ℚ))⁻¹ • ((d : ℚ) • 1 - B)
  have hPQ_add : P + Q = 1 := by
    ext i j
    simp only [P, Q, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [h2d0]
    ring
  have h1B : ((d : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ)) * B = (d : ℚ) • B := by
    rw [smul_mul_assoc, one_mul]
  have hB1 : B * ((d : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ)) = (d : ℚ) • B := by
    rw [mul_smul_comm, mul_one]
  have h11 : ((d : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ)) * ((d : ℚ) • 1) = ((d : ℚ) ^ 2) • 1 := by
    rw [smul_mul_smul_comm, one_mul, sq]
  have hPP : P * P = P := by
    have h1 : ((d : ℚ) • 1 + B) * ((d : ℚ) • 1 + B) = (2 * (d : ℚ)) • ((d : ℚ) • 1 + B) := by
      rw [add_mul, mul_add, mul_add, h11, h1B, hB1, hSq]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    simp only [P, smul_mul_smul_comm, h1, smul_smul]
    congr 1
    field_simp [h2d0]
  have hQQ : Q * Q = Q := by
    have h1 : ((d : ℚ) • 1 - B) * ((d : ℚ) • 1 - B) = (2 * (d : ℚ)) • ((d : ℚ) • 1 - B) := by
      rw [sub_mul, mul_sub, mul_sub, h11, h1B, hB1, hSq]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    simp only [Q, smul_mul_smul_comm, h1, smul_smul]
    congr 1
    field_simp [h2d0]
  have hPQ0 : P * Q = 0 := by
    have h1 : ((d : ℚ) • 1 + B) * ((d : ℚ) • 1 - B) = 0 := by
      rw [add_mul, mul_sub, mul_sub, h11, h1B, hB1, hSq]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
        smul_eq_mul]
      ring
    simp only [P, Q, smul_mul_smul_comm, h1, smul_zero]
  have hQP0 : Q * P = 0 := by
    have h1 : ((d : ℚ) • 1 - B) * ((d : ℚ) • 1 + B) = 0 := by
      rw [sub_mul, mul_add, mul_add, h11, h1B, hB1, hSq]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
        smul_eq_mul]
      ring
    simp only [P, Q, smul_mul_smul_comm, h1, smul_zero]
  have hBP : B * P = (d : ℚ) • P := by
    have h1 : B * ((d : ℚ) • 1 + B) = (d : ℚ) • ((d : ℚ) • 1 + B) := by
      rw [mul_add, hB1, hSq]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    simp only [P]
    rw [mul_smul_comm, h1, smul_comm]
  have hBQ : B * Q = (-(d : ℚ)) • Q := by
    have h1 : B * ((d : ℚ) • 1 - B) = (-(d : ℚ)) • ((d : ℚ) • 1 - B) := by
      rw [mul_sub, hB1, hSq, smul_sub, smul_smul]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    simp only [Q]
    rw [mul_smul_comm, h1, smul_comm]
  -- Split `Fin n → ℚ ≃ₗ[ℚ] range P × range Q` and read off `B.trace`.
  let RP := LinearMap.range P.mulVecLin
  let RQ := LinearMap.range Q.mulVecLin
  let toSum : (Fin n → ℚ) →ₗ[ℚ] (RP × RQ) :=
    LinearMap.prod P.mulVecLin.rangeRestrict Q.mulVecLin.rangeRestrict
  let fromSum : (RP × RQ) →ₗ[ℚ] (Fin n → ℚ) :=
    RP.subtype.coprod RQ.subtype
  let e : (Fin n → ℚ) ≃ₗ[ℚ] (RP × RQ) :=
    LinearEquiv.ofLinearMap toSum fromSum
      (LinearMap.ext fun p => by
        obtain ⟨⟨_, x, rfl⟩, ⟨_, y, rfl⟩⟩ := p
        apply Prod.ext <;> apply Subtype.ext
        · change P.mulVecLin (P.mulVecLin x + Q.mulVecLin y) = P.mulVecLin x
          rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
            ← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul, hPP, hPQ0, Matrix.mulVecLin_zero,
            LinearMap.zero_apply, add_zero]
        · change Q.mulVecLin (P.mulVecLin x + Q.mulVecLin y) = Q.mulVecLin y
          rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
            ← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul, hQP0, hQQ, Matrix.mulVecLin_zero,
            LinearMap.zero_apply, zero_add])
      (LinearMap.ext fun x => by
        change P.mulVecLin x + Q.mulVecLin x = x
        rw [← LinearMap.add_apply, ← Matrix.mulVecLin_add, hPQ_add, Matrix.mulVecLin_one,
          LinearMap.id_apply])
  refine ⟨Module.finrank ℚ RP, Module.finrank ℚ RQ, ?_, ?_⟩
  · have hfr := LinearEquiv.finrank_eq e
    rw [Module.finrank_fin_fun, Module.finrank_prod] at hfr
    exact hfr.symm
  · have hconj : e.toLinearMap ∘ₗ B.mulVecLin ∘ₗ e.symm.toLinearMap =
        LinearMap.prodMap ((d : ℚ) • LinearMap.id) ((-(d : ℚ)) • LinearMap.id) := by
      apply LinearMap.ext
      rintro ⟨⟨_, x, rfl⟩, ⟨_, y, rfl⟩⟩
      have hBx : B.mulVecLin (P.mulVecLin x) = (d : ℚ) • P.mulVecLin x := by
        rw [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, hBP]
        exact Matrix.smul_mulVec (d : ℚ) P x
      have hBy : B.mulVecLin (Q.mulVecLin y) = (-(d : ℚ)) • Q.mulVecLin y := by
        rw [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, hBQ]
        exact Matrix.smul_mulVec (-(d : ℚ)) Q y
      have htot : B.mulVecLin (P.mulVecLin x + Q.mulVecLin y) =
          e.symm (((d : ℚ) • (⟨P.mulVecLin x, ⟨x, rfl⟩⟩ : RP)),
            ((-(d : ℚ)) • (⟨Q.mulVecLin y, ⟨y, rfl⟩⟩ : RQ))) := by
        rw [map_add, hBx, hBy]
        rfl
      change e (B.mulVecLin (P.mulVecLin x + Q.mulVecLin y)) = _
      rw [htot, e.apply_symm_apply]
      rfl
    rw [← Matrix.trace_mulVecLin_eq, ← LinearMap.trace_conj' B.mulVecLin e,
      LinearEquiv.conj_apply, LinearMap.comp_assoc, hconj, LinearMap.trace_prodMap', map_smul,
      map_smul, LinearMap.trace_id, LinearMap.trace_id]
    simp only [smul_eq_mul]
    ring

/-! ### 2. Hyperplane reduction and Bose's (1963) rationality theorem -/

section StronglyRegularRationality

variable {V : Type u} [Fintype V]

private def liftHyperplane {n : ℕ} (y : Fin n → ℚ) : Fin (n + 1) → ℚ :=
  Fin.cases (-∑ j : Fin n, y j) y

private theorem sum_liftHyperplane {n : ℕ} (y : Fin n → ℚ) :
    ∑ i : Fin (n + 1), liftHyperplane y i = 0 := by
  rw [Fin.sum_univ_succ]
  simp [liftHyperplane]

private theorem srgDiscriminant_pos_of_isStronglyRegular
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam mu : ℕ}
    (hG : IsStronglyRegular G v k lam mu) (hk : 1 ≤ k) (hkv : k + 1 < v) :
    1 ≤ srgDiscriminant k lam mu := by
  classical
  obtain ⟨hlam_lt, _, _, _, _⟩ := hG.degree_mul_eq_and_compl hk hkv
  obtain ⟨_, _, hmu_le_k⟩ := hG.exists_adj_and_nonadj hk hkv
  unfold srgDiscriminant
  by_cases hkm : mu = k
  · subst hkm
    have hdiff : ((lam : ℤ) - (mu : ℤ)) ^ 2 ≥ 1 := by nlinarith
    linarith
  · have hkm_lt : mu < k := lt_of_le_of_ne hmu_le_k hkm
    have hsq_nn : 0 ≤ ((lam : ℤ) - (mu : ℤ)) ^ 2 := sq_nonneg _
    omega

/-- Constructs the shifted symmetric matrix `M = 2 A + (μ - λ) I` on `Fin (n + 1)` and its
`n × n` coordinate restriction `B` to the zero-sum hyperplane `1^⊥`. -/
private theorem srg_orth_hyperplane_operator
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k lam mu : ℕ}
    (hG : IsStronglyRegular G (n + 1) k lam mu) :
    ∃ (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) (B : Matrix (Fin n) (Fin n) ℚ),
      Mᵀ = M ∧
      M * M = (srgDiscriminant k lam mu : ℚ) • 1 +
        (4 * (mu : ℚ)) • (Matrix.of fun _ _ : Fin (n + 1) => (1 : ℚ)) ∧
      (∀ x : Fin (n + 1) → ℚ, (∑ i, x i) = 0 → ∑ i, (M.mulVec x) i = 0) ∧
      (∀ y : Fin n → ℚ, M.mulVec (liftHyperplane y) = liftHyperplane (B.mulVec y)) ∧
      B * B = (srgDiscriminant k lam mu : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) ∧
      B.trace = (srgTraceOrth (n + 1) k lam mu : ℚ) := by
  classical
  let eV : V ≃ Fin (n + 1) := Fintype.equivFinOfCardEq hG.card_eq
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ := Matrix.reindex eV eV (G.adjMatrix ℚ)
  let Jv : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ := Matrix.of fun _ _ => (1 : ℚ)
  have hAsymm : Aᵀ = A := by
    ext i j
    simp [A, SimpleGraph.adjMatrix_apply, G.adj_comm]
  have hAdiag : ∀ i : Fin (n + 1), A i i = 0 := fun i => by
    simp [A, SimpleGraph.adjMatrix_apply]
  have hArow : ∀ i : Fin (n + 1), ∑ j : Fin (n + 1), A i j = (k : ℚ) := fun i => by
    have h1 : ∑ j : Fin (n + 1), A i j = ∑ w : V, G.adjMatrix ℚ (eV.symm i) w :=
      Equiv.sum_comp eV.symm (fun w => G.adjMatrix ℚ (eV.symm i) w)
    rw [h1]
    exact MooreAndFriendship.adjMatrix_row_sum hG.regular (eV.symm i)
  have hAsq : A * A = ((k : ℚ) - (mu : ℚ)) • 1 + ((lam : ℚ) - (mu : ℚ)) • A + (mu : ℚ) • Jv := by
    ext i j
    have h0 := congrFun (congrFun (hG.adjMatrix_sq_eq ℚ) (eV.symm i)) (eV.symm j)
    have hmul : (A * A) i j = (G.adjMatrix ℚ * G.adjMatrix ℚ) (eV.symm i) (eV.symm j) := by
      simp only [A, Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact Equiv.sum_comp eV.symm
        (fun w => G.adjMatrix ℚ (eV.symm i) w * G.adjMatrix ℚ w (eV.symm j))
    rw [hmul, h0]
    simp [A, Jv, Matrix.one_apply]
  -- Define `M = 2 A + (μ - λ) I` and verify `M² = Δ I + 4 μ J`.
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ := (2 : ℚ) • A + ((mu : ℚ) - (lam : ℚ)) • 1
  have hMsymm : Mᵀ = M := by
    simp [M, hAsymm]
  have hMsq : M * M = (srgDiscriminant k lam mu : ℚ) • 1 + (4 * (mu : ℚ)) • Jv := by
    have h1A : (((mu : ℚ) - (lam : ℚ)) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ)) *
        ((2 : ℚ) • A) = (2 * ((mu : ℚ) - (lam : ℚ))) • A := by
      rw [smul_mul_smul_comm, one_mul, mul_comm]
    have hA1 : ((2 : ℚ) • A) * (((mu : ℚ) - (lam : ℚ)) •
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ)) = (2 * ((mu : ℚ) - (lam : ℚ))) • A := by
      rw [smul_mul_smul_comm, mul_one]
    have h11 : (((mu : ℚ) - (lam : ℚ)) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ)) *
        (((mu : ℚ) - (lam : ℚ)) • 1) = (((mu : ℚ) - (lam : ℚ)) ^ 2) • 1 := by
      rw [smul_mul_smul_comm, one_mul, sq]
    have hAA : ((2 : ℚ) • A) * ((2 : ℚ) • A) = (4 : ℚ) • (A * A) := by
      rw [smul_mul_smul_comm]
      norm_num
    have h1 : M * M = (4 : ℚ) • (A * A) + (4 * ((mu : ℚ) - (lam : ℚ))) • A +
        (((mu : ℚ) - (lam : ℚ)) ^ 2) • 1 := by
      simp only [M]
      rw [add_mul, mul_add, mul_add, hAA, hA1, h1A, h11]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [h1, hAsq]
    ext i j
    simp only [srgDiscriminant, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  -- Check invariance of `1^⊥` under `M` and compute the coordinate matrix `B`.
  have hM_sum0 : ∀ x : Fin (n + 1) → ℚ, (∑ i, x i) = 0 → ∑ i, (M.mulVec x) i = 0 := by
    intro x hx0
    have hcol : ∀ j : Fin (n + 1),
        ∑ i : Fin (n + 1), M i j = 2 * (k : ℚ) + (mu : ℚ) - (lam : ℚ) := by
      intro j
      have htr : ∑ i : Fin (n + 1), M i j = ∑ i : Fin (n + 1), M j i :=
        Finset.sum_congr rfl fun i _ => congrFun (congrFun hMsymm j) i
      rw [htr]
      simp only [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib]
      rw [← Finset.mul_sum, hArow j]
      simp only [Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        ← Finset.mul_sum]
      ring
    have h1 : ∑ i : Fin (n + 1), (M.mulVec x) i =
        ∑ j : Fin (n + 1), (∑ i : Fin (n + 1), M i j) * x j := by
      sum_ring [Matrix.mulVec, dotProduct]
    rw [h1]
    simp_rw [hcol, ← Finset.mul_sum, hx0, mul_zero]
  let B : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => M i.succ j.succ - M i.succ 0
  have hB_intertwine : ∀ y : Fin n → ℚ,
      M.mulVec (liftHyperplane y) = liftHyperplane (B.mulVec y) := by
    intro y
    have hsucc : ∀ i : Fin n, (M.mulVec (liftHyperplane y)) i.succ = (B.mulVec y) i := fun i => by
      sum_ring [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, liftHyperplane, Fin.cases_zero,
        Fin.cases_succ, B, Matrix.of_apply]
    ext k_idx
    refine Fin.cases ?_ (fun i => by
      simpa only [liftHyperplane, Fin.cases_succ] using hsucc i) k_idx
    have hs := hM_sum0 (liftHyperplane y) (sum_liftHyperplane y)
    rw [Fin.sum_univ_succ] at hs
    simp only [hsucc, liftHyperplane, Fin.cases_zero] at hs ⊢
    linarith
  have hJv_zero : ∀ y : Fin n → ℚ, Jv.mulVec (liftHyperplane y) = 0 := by
    intro y
    ext i
    simp [Jv, Matrix.mulVec, dotProduct, sum_liftHyperplane y]
  have hBsq : B * B = (srgDiscriminant k lam mu : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
    apply Matrix.ext_of_mulVec_single
    intro j
    let y : Fin n → ℚ := Pi.single j (1 : ℚ)
    have h2 : M.mulVec (M.mulVec (liftHyperplane y)) =
        (srgDiscriminant k lam mu : ℚ) • liftHyperplane y := by
      rw [Matrix.mulVec_mulVec, hMsq, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, hJv_zero y, smul_zero, add_zero]
    rw [hB_intertwine y, hB_intertwine (B.mulVec y)] at h2
    ext i
    have hi := congrFun h2 i.succ
    simpa only [Matrix.mulVec_mulVec, liftHyperplane, Fin.cases_succ, Pi.smul_apply,
      Matrix.smul_mulVec, Matrix.one_mulVec] using hi
  have hBtrace : B.trace = (srgTraceOrth (n + 1) k lam mu : ℚ) := by
    have hsumA0 : ∑ i : Fin n, A i.succ 0 = (k : ℚ) := by
      have hr0 := hArow 0
      rw [Fin.sum_univ_succ, hAdiag 0, zero_add] at hr0
      rw [← hr0]
      refine Finset.sum_congr rfl fun i _ => congrFun (congrFun hAsymm 0) i.succ
    have hdiagB : ∀ i : Fin n, B i i = ((mu : ℚ) - (lam : ℚ)) - 2 * A i.succ 0 := fun i => by
      simp [B, M, hAdiag i.succ]
    have htr : B.trace = (n : ℚ) * ((mu : ℚ) - (lam : ℚ)) - 2 * ∑ i : Fin n, A i.succ 0 := by
      sum_ring [Matrix.trace, Matrix.diag, hdiagB, Fintype.card_fin]
    rw [htr, hsumA0]
    push_cast [srgTraceOrth]
    ring
  exact ⟨M, B, hMsymm, hMsq, hM_sum0, hB_intertwine, hBsq, hBtrace⟩

/-- In the rational-discriminant case `d² = Δ`, both restricted eigenvalue multiplicities `mp` and
`mm` are strictly positive. -/
private theorem srg_mult_pos_of_trace_eq {n k lam mu d mp mm : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (hlam_lt : lam + 1 ≤ k) (hmu_le_k : mu ≤ k)
    (hd_ge1 : 1 ≤ d) (hd_sq : (d : ℤ) ^ 2 = srgDiscriminant k lam mu)
    (hmpmm : mp + mm = n)
    (htr_int : (d : ℤ) * ((mp : ℤ) - (mm : ℤ)) = srgTraceOrth (n + 1) k lam mu) :
    1 ≤ mp ∧ 1 ≤ mm := by
  have hd_ge : ((lam : ℤ) - (mu : ℤ)) ^ 2 ≤ (d : ℤ) ^ 2 := by
    rw [hd_sq, srgDiscriminant]
    omega
  have hd1_int : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd_ge1
  have hk_int : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  refine ⟨?_, ?_⟩
  · by_contra hmp0
    have hmpz : mp = 0 := by omega
    rw [hmpz] at hmpmm htr_int
    rw [zero_add] at hmpmm
    subst hmpmm
    have h2k : 2 * (k : ℤ) = (mm : ℤ) * ((mu : ℤ) - (lam : ℤ) + (d : ℤ)) := by
      simp only [srgTraceOrth, Nat.cast_zero, zero_sub, mul_neg, Nat.cast_add,
        Nat.cast_one] at htr_int
      linarith
    have hsum_pos : 1 ≤ (mu : ℤ) - (lam : ℤ) + (d : ℤ) := by
      by_cases hsum0 : (mu : ℤ) - (lam : ℤ) + (d : ℤ) ≤ 0
      · have h1 : (d : ℤ) ≤ (lam : ℤ) - (mu : ℤ) := by omega
        have h2 : (d : ℤ) ^ 2 ≤ ((lam : ℤ) - (mu : ℤ)) ^ 2 := by nlinarith
        have h3 : (k : ℤ) = (mu : ℤ) := by
          have h4 := hd_sq
          unfold srgDiscriminant at h4
          omega
        omega
      · omega
    have hkn_int : (k : ℤ) < (mm : ℤ) := by exact_mod_cast hkn
    by_cases hsum1 : (mu : ℤ) - (lam : ℤ) + (d : ℤ) = 1
    · have hml_eq : (lam : ℤ) - (mu : ℤ) = (d : ℤ) - 1 := by omega
      have hkm_ge : (1 : ℤ) ≤ (k : ℤ) - (mu : ℤ) := by
        by_cases hkm0 : k = mu
        · subst hkm0
          have hlt_int : (lam : ℤ) + 1 ≤ (k : ℤ) := by exact_mod_cast hlam_lt
          omega
        · have hlt : mu < k := lt_of_le_of_ne hmu_le_k (Ne.symm hkm0)
          have hlt_int : (mu : ℤ) < (k : ℤ) := by exact_mod_cast hlt
          omega
      have hd_sq' := hd_sq
      unfold srgDiscriminant at hd_sq'
      rw [hml_eq] at hd_sq'
      nlinarith
    · have hsum_ge2 : 2 ≤ (mu : ℤ) - (lam : ℤ) + (d : ℤ) := by omega
      nlinarith
  · by_contra hmm0
    have hmmz : mm = 0 := by omega
    rw [hmmz] at hmpmm htr_int
    rw [add_zero] at hmpmm
    subst hmpmm
    have h2k : 2 * (k : ℤ) = (mp : ℤ) * ((mu : ℤ) - (lam : ℤ) - (d : ℤ)) := by
      simp only [srgTraceOrth, Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one] at htr_int
      linarith
    have hdiff_le : (mu : ℤ) - (lam : ℤ) - (d : ℤ) ≤ 0 := by nlinarith
    have hmp_nn : (0 : ℤ) ≤ (mp : ℤ) := Nat.cast_nonneg mp
    nlinarith

/-- Vanishing hyperplane trace `srgTraceOrth (n + 1) k lam mu = 0` together with rectangular
counting forces conference parameters `(4μ + 1, 2μ, μ - 1, μ)`. -/
private theorem srg_conference_params_of_trace_zero {n k lam mu : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (hrect : k * (k - lam - 1) = (n + 1 - k - 1) * mu)
    (htr_int0 : srgTraceOrth (n + 1) k lam mu = 0) :
    n + 1 = 4 * mu + 1 ∧ k = 2 * mu ∧ lam + 1 = mu := by
  have htr_exp : (n : ℤ) * ((mu : ℤ) - (lam : ℤ)) = 2 * (k : ℤ) := by
    simp only [srgTraceOrth, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at htr_int0
    linarith
  have hn_gt : (k : ℤ) < (n : ℤ) := by exact_mod_cast hkn
  have hk_int : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  have hn_pos : (1 : ℤ) ≤ (n : ℤ) := by omega
  have hml_pos : 1 ≤ (mu : ℤ) - (lam : ℤ) := by nlinarith
  have hml_lt : (mu : ℤ) - (lam : ℤ) < 2 := by nlinarith
  have hml_eq1 : (mu : ℤ) - (lam : ℤ) = 1 := by omega
  have hn2k : n = 2 * k := by
    rw [hml_eq1, mul_one] at htr_exp
    omega
  have hlam_eq : lam + 1 = mu := by omega
  have hk_eq : k = 2 * mu := by
    have hn_sub : n + 1 - k - 1 = k := by omega
    rw [hn_sub] at hrect
    have hkc : k - lam - 1 = mu := Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) hrect
    omega
  exact ⟨by omega, hk_eq, hlam_eq⟩

/-- **Tier 1 — Pure-`ℚ`/`ℤ` SRG rationality and eigenvalue-multiplicity integrality theorem:**
every connected non-complete `SRG(v, k, λ, μ)` (`1 ≤ k`, `k + 1 < v`, `1 ≤ μ`) satisfies
`1 ≤ srgDiscriminant k lam mu`, and either has irrational discriminant with conference parameters
`v = 4 * mu + 1`, `k = 2 * mu`, `lam + 1 = mu` (`srgTraceOrth = 0`), or has square discriminant
`d ^ 2` with positive integer multiplicities `mp + mm = v - 1`. -/
theorem IsStronglyRegular.rationality_and_multiplicity_integrality
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam mu : ℕ}
    (hG : IsStronglyRegular G v k lam mu) (hk : 1 ≤ k) (hkv : k + 1 < v) (hmu : 1 ≤ mu) :
    1 ≤ srgDiscriminant k lam mu ∧
      ((¬ IsSquare (srgDiscriminant k lam mu) ∧
          srgTraceOrth v k lam mu = 0 ∧ v = 4 * mu + 1 ∧ k = 2 * mu ∧ lam + 1 = mu) ∨
        ∃ d mp mm : ℕ, 1 ≤ d ∧ 1 ≤ mp ∧ 1 ≤ mm ∧
          (d : ℤ) ^ 2 = srgDiscriminant k lam mu ∧
          mp + mm = v - 1 ∧
          (d : ℤ) * ((mp : ℤ) - (mm : ℤ)) = srgTraceOrth v k lam mu) := by
  classical
  have _ := hmu
  obtain ⟨hlam_lt, hrect, _, _, _⟩ := hG.degree_mul_eq_and_compl hk hkv
  obtain ⟨_, _, hmu_le_k⟩ := hG.exists_adj_and_nonadj hk hkv
  have hΔ_pos : 1 ≤ srgDiscriminant k lam mu :=
    srgDiscriminant_pos_of_isStronglyRegular hG hk hkv
  refine ⟨hΔ_pos, ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, v = n + 1 := ⟨v - 1, by omega⟩
  obtain ⟨M, B, hMsymm, hMsq, hM_sum0, hB_intertwine, hBsq, hBtrace⟩ :=
    srg_orth_hyperplane_operator hG
  by_cases hSqΔ : IsSquare (srgDiscriminant k lam mu)
  · -- Case 1: square discriminant `Δ = d²` yields integer multiplicities via spectral idempotents.
    right
    obtain ⟨dℤ, hdℤ⟩ := hSqΔ
    let d : ℕ := dℤ.natAbs
    have hd_sq : (d : ℤ) ^ 2 = srgDiscriminant k lam mu := by
      have habs : (d : ℤ) ^ 2 = dℤ ^ 2 := by
        dsimp only [d]
        rw [Int.natCast_natAbs, sq_abs]
      rw [habs, sq, ← hdℤ]
    have hd_ge1 : 1 ≤ d := by
      by_contra hd0
      have hd_eq0 : d = 0 := by omega
      rw [hd_eq0] at hd_sq
      omega
    have hBsq_d : B * B = ((d : ℚ) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
      have hcast : ((d : ℚ) ^ 2) = (srgDiscriminant k lam mu : ℚ) := by exact_mod_cast hd_sq
      rw [hcast, hBsq]
    obtain ⟨mp, mm, hmpmm, htr_mp⟩ := trace_and_mult_of_sq_eq_smul B hd_ge1 hBsq_d
    rw [hBtrace] at htr_mp
    have htr_int : (d : ℤ) * ((mp : ℤ) - (mm : ℤ)) = srgTraceOrth (n + 1) k lam mu := by
      exact_mod_cast htr_mp
    obtain ⟨hmp_pos, hmm_pos⟩ :=
      srg_mult_pos_of_trace_eq hk (by omega) hlam_lt hmu_le_k hd_ge1 hd_sq hmpmm htr_int
    exact ⟨d, mp, mm, hd_ge1, hmp_pos, hmm_pos, hd_sq, by omega, htr_int⟩
  · -- Case 2: non-square discriminant forces `trace(M|_{1^⊥}) = 0` and conference parameters.
    left
    let W : Submodule ℚ (Fin (n + 1) → ℚ) :=
      { carrier := {x | ∑ i : Fin (n + 1), x i = 0}
        add_mem' := fun {a b} ha hb => by
          change ∑ i, (a i + b i) = 0
          rw [Finset.sum_add_distrib, ha, hb, add_zero]
        zero_mem' := by
          change ∑ _i : Fin (n + 1), (0 : ℚ) = 0
          exact Finset.sum_const_zero
        smul_mem' := fun r {a} ha => by
          change ∑ i, r * a i = 0
          rw [← Finset.mul_sum, ha, mul_zero] }
    have hInvW : ∀ x ∈ W, M.mulVec x ∈ W := fun x hx => hM_sum0 x hx
    have hSymmW : ∀ u ∈ W, ∀ w ∈ W,
        dotProduct (M.mulVec u) w = dotProduct u (M.mulVec w) := by
      intro u _ w _
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMsymm,
        dotProduct_comm]
    have hSqW : ∀ x ∈ W, M.mulVec (M.mulVec x) = (srgDiscriminant k lam mu : ℚ) • x := by
      intro x hx
      rw [Matrix.mulVec_mulVec, hMsq, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec]
      have hJx : (Matrix.of fun _ _ : Fin (n + 1) => (1 : ℚ)).mulVec x = 0 := by
        ext i
        have hx' : ∑ j : Fin (n + 1), x j = 0 := hx
        simp [Matrix.mulVec, dotProduct, hx']
      rw [hJx, smul_zero, add_zero]
    have htrW0 : LinearMap.trace ℚ W (LinearMap.restrict M.mulVecLin hInvW) = 0 :=
      symm_involution_trace_zero_of_not_isSquare
        (Rat.isSquare_intCast_iff.not.mpr hSqΔ) W hInvW hSymmW hSqW
    let eW : (Fin n → ℚ) ≃ₗ[ℚ] W :=
      { toFun := fun y => ⟨liftHyperplane y, sum_liftHyperplane y⟩
        map_add' := fun y₁ y₂ => by
          apply Subtype.ext
          ext i
          refine Fin.cases ?_ (fun j => rfl) i
          simp only [Submodule.coe_add, Pi.add_apply, liftHyperplane, Fin.cases_zero,
            Finset.sum_add_distrib]
          ring
        map_smul' := fun r y => by
          apply Subtype.ext
          ext i
          refine Fin.cases ?_ (fun j => rfl) i
          simp [liftHyperplane, ← Finset.mul_sum]
        invFun := fun x j => x.val j.succ
        left_inv := fun y => by
          ext j
          rfl
        right_inv := fun x => by
          apply Subtype.ext
          ext i
          refine Fin.cases ?_ (fun j => rfl) i
          have hx := x.property
          change ∑ k_idx : Fin (n + 1), x.val k_idx = 0 at hx
          rw [Fin.sum_univ_succ] at hx
          simp only [liftHyperplane, Fin.cases_zero]
          linarith }
    have hconjW : eW.toLinearMap ∘ₗ B.mulVecLin ∘ₗ eW.symm.toLinearMap =
        LinearMap.restrict M.mulVecLin hInvW := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      let y : Fin n → ℚ := eW.symm x
      have hy : eW y = x := eW.apply_symm_apply x
      change (eW (B.mulVec y)).val = M.mulVec x.val
      have hx_val : x.val = liftHyperplane y := congrArg Subtype.val hy.symm
      rw [hx_val]
      exact (hB_intertwine y).symm
    have hBtr0 : B.trace = 0 := by
      rw [← Matrix.trace_mulVecLin_eq, ← LinearMap.trace_conj' B.mulVecLin eW,
        LinearEquiv.conj_apply, LinearMap.comp_assoc, hconjW, htrW0]
    rw [hBtrace] at hBtr0
    have htr_int0 : srgTraceOrth (n + 1) k lam mu = 0 := by exact_mod_cast hBtr0
    obtain ⟨hv_eq, hk_eq, hlam_eq⟩ :=
      srg_conference_params_of_trace_zero hk (by omega) hrect htr_int0
    exact ⟨hSqΔ, htr_int0, hv_eq, hk_eq, hlam_eq⟩

end StronglyRegularRationality

end Cslib.Combinatorics.MooreAndFriendship
