/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.ZModTwo
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import CslibFrontier.Foundations.Data.Finset.CardCover
import CslibFrontier.Foundations.LinearAlgebra.FinrankMap

/-!
# Directional affine dispersers and two-point quadratic affine restrictions over `𝔽₂`

A function `f : (Fin n → ZMod 2) → ZMod 2` has *directional derivative*
`D_h f(x) = f(x) + f(x + h)` (`Cslib.AffineDisperser.directionalDerivative`) in direction
`h : Fin n → ZMod 2`. It is a *`k`-directional affine disperser*
(`Cslib.AffineDisperser.IsDirectionalAffineDisperser`, introduced in
[GryaznovPudlakTalebanfard2022] and used in [BraulovChukhinKulikovLevitskiiLevtsovMihajlinSmal2026],
Section 2, p. 4) if for every nonempty affine subspace `V` of `Fin n → ZMod 2` of dimension at
least `k` and every nonzero direction `h ∈ V.direction`, `D_h f` is nonconstant on `V`.

This module develops the general `𝔽₂`-affine machinery underlying the multiplicative complexity
lower bounds of [BraulovChukhinKulikovLevitskiiLevtsovMihajlinSmal2026] (Sections 2–3, pp. 4–7):

* **Directional derivatives and Boolean bridge:** `directionalDerivative`, `IsAffineOn`,
  `IsAffineScalarOn`, `IsDirectionalAffineDisperser`, and a function-level round-trip bridge
  (`boolFnToZMod2`, `zmod2FnToBool`, `IsBoolDirectionalAffineDisperser`) built directly on
  `Cslib.BitString.bitEquiv`.
* **Structural and invariance theorems:** monotonicity in `k`
  (`isDirectionalAffineDisperser_mono`), impossibility at `k = 1`
  (`not_isDirectionalAffineDisperser_one`), non-affinity on subspaces of dimension at least `k`
  (`not_isAffineOn_of_isDirectionalAffineDisperser`, Corollary 3.2 core), preservation under
  injective affine embeddings (`isDirectionalAffineDisperser_comp_injective_affineMap`) and
  invertible affine equivalences (`isDirectionalAffineDisperser_comp_affineEquiv`), and explicit
  hyperplane substitution (`hyperplaneEmbed`, `range_hyperplaneEmbed`,
  `isDirectionalAffineDisperser_restrictHyperplane`, Corollary 1.2 Step 3).
* **Unconditional `O(log n)` counting existence:** exact half-space pairing bound
  `card_directionalDerivative_const_on_le`, threshold existence
  `exists_isDirectionalAffineDisperser_of_pow_gt`, and explicit logarithmic dimension
  `kLog n := Nat.log 2 ((2 * Nat.log 2 n + 10) * n) + 2`
  (`exists_isDirectionalAffineDisperser_log`, `kLog_le`, `kLog_lt_half`).
* **Two-point-preserving `𝔽₂`-quadratic affine restrictions:** the 4-case single-product
  hyperplane linearization lemma (`exists_affineHyperplane_mem_pair_mul_eq_affine`, Lemma 3.4
  core), the 1-point restriction step (`exists_affineHyperplane_mul_eq_affine`, [BoyarPeralta2008]
  / Lemma 3.1 core), exact-dimension subspace trimming preserving a pair of points
  (`exists_affineSubspace_le_finrank_eq_mem_pair`), abstract and causal `s`-gate quadratic
  elimination (`CausalQuadraticSystem`, `exists_affineSubspace_mem_pair_of_quadSteps`,
  `exists_affineSubspace_mem_pair_of_mulSteps`, `exists_affineSubspace_of_mulSteps`), and the
  pigeonhole bottleneck lower bound for decomposed directional affine dispersers
  (`le_of_isDirectionalAffineDisperser_decomp`, Theorem 1.1 algebraic core).

## Main definitions

* `Cslib.AffineDisperser.directionalDerivative`: directional derivative `x ↦ f x + f (x + h)`.
* `Cslib.AffineDisperser.IsAffineOn`, `Cslib.AffineDisperser.IsAffineScalarOn`: vector-valued and
  scalar affinity on an `𝔽₂`-affine subspace.
* `Cslib.AffineDisperser.IsDirectionalAffineDisperser`: `k`-directional affine dispersers over
  `ZMod 2`.
* `Cslib.AffineDisperser.boolFnToZMod2`, `Cslib.AffineDisperser.zmod2FnToBool`,
  `Cslib.AffineDisperser.IsBoolDirectionalAffineDisperser`: function-level `Bool` / `ZMod 2`
  bridge built on `Cslib.BitString.bitEquiv`.
* `Cslib.AffineDisperser.hyperplaneEmbed`, `Cslib.AffineDisperser.hyperplaneEmbedAffine`:
  affine embedding of `Fin (n - 1) → ZMod 2` onto `{x | dotProduct lam x = 1}`.
* `Cslib.AffineDisperser.kLog`: explicit `O(log n)` dimension parameter for counting existence.
* `Cslib.AffineDisperser.affineEqSubspace`: affine hyperplane `{x | φ x = γ}`.
* `Cslib.AffineDisperser.CausalQuadraticSystem`: causal `s`-gate quadratic system over `𝔽₂`.

## Main results

* `Cslib.AffineDisperser.isDirectionalAffineDisperser_mono`,
  `Cslib.AffineDisperser.not_isDirectionalAffineDisperser_one`,
  `Cslib.AffineDisperser.not_isAffineOn_of_isDirectionalAffineDisperser`.
* `Cslib.AffineDisperser.isDirectionalAffineDisperser_comp_injective_affineMap`,
  `Cslib.AffineDisperser.isDirectionalAffineDisperser_comp_affineEquiv`,
  `Cslib.AffineDisperser.isDirectionalAffineDisperser_restrictHyperplane`.
* `Cslib.AffineDisperser.exists_isDirectionalAffineDisperser_of_pow_gt`,
  `Cslib.AffineDisperser.exists_isDirectionalAffineDisperser_log`,
  `Cslib.AffineDisperser.exists_isBoolDirectionalAffineDisperser_log`.
* `Cslib.AffineDisperser.exists_affineHyperplane_mem_pair_mul_eq_affine`,
  `Cslib.AffineDisperser.exists_affineHyperplane_mul_eq_affine`,
  `Cslib.AffineDisperser.exists_affineSubspace_mem_pair_of_quadSteps`,
  `Cslib.AffineDisperser.exists_affineSubspace_mem_pair_of_mulSteps`,
  `Cslib.AffineDisperser.exists_affineSubspace_of_mulSteps`,
  `Cslib.AffineDisperser.le_of_isDirectionalAffineDisperser_decomp`.

## References

* [G. Braulov, N. Chukhin, A. S. Kulikov, M. Levitskii, G. Levtsov, I. Mihajlin, A. V. Smal,
  *Explicit Lower Bounds on Multiplicative Complexity*, Sections 2–3, pp. 4–7]
  [BraulovChukhinKulikovLevitskiiLevtsovMihajlinSmal2026]
* [S. Gryaznov, P. Pudlák, N. Talebanfard, *Linear Branching Programs and Directional Affine
  Extractors*][GryaznovPudlakTalebanfard2022]
* [J. Boyar, R. Peralta, *Tight Bounds for the Multiplicative Complexity of Symmetric Functions*]
  [BoyarPeralta2008]
-/

@[expose] public section

namespace Cslib.AffineDisperser

open Module

/-! ### Characteristic-2 vector helpers -/

private theorem vec_add_self {n : ℕ} (v : Fin n → ZMod 2) : v + v = 0 := by
  funext i
  exact CharTwo.add_self_eq_zero (v i)

private theorem vec_add_cancel_right {n : ℕ} (u v : Fin n → ZMod 2) : u + v + v = u := by
  rw [add_assoc, vec_add_self, add_zero]

/-! ### Directional derivatives and affinity on `𝔽₂`-affine subspaces -/

section DirectionalDefs

/-- The directional derivative `D_h f(x) = f(x) + f(x + h)` of a function
`f : (Fin n → ZMod 2) → ZMod 2` in direction `h : Fin n → ZMod 2`
([BraulovChukhinKulikovLevitskiiLevtsovMihajlinSmal2026], Section 2, p. 4). -/
def directionalDerivative {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (h : Fin n → ZMod 2) (x : Fin n → ZMod 2) : ZMod 2 :=
  f x + f (x + h)

/-- Unfolding equation for `directionalDerivative`. -/
theorem directionalDerivative_apply {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (h x : Fin n → ZMod 2) : directionalDerivative f h x = f x + f (x + h) :=
  rfl

/-- The directional derivative in direction `0` vanishes identically over `𝔽₂`. -/
@[simp, scoped grind =]
theorem directionalDerivative_zero {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (x : Fin n → ZMod 2) : directionalDerivative f 0 x = 0 := by
  simp only [directionalDerivative, add_zero]
  exact CharTwo.add_self_eq_zero (f x)

/-- The directional derivative of a constant function vanishes identically over `𝔽₂`. -/
@[simp]
theorem directionalDerivative_const {n : ℕ} (c : ZMod 2) (h x : Fin n → ZMod 2) :
    directionalDerivative (fun _ => c) h x = 0 :=
  CharTwo.add_self_eq_zero c

/-- The directional derivative is additive in the function. -/
@[simp]
theorem directionalDerivative_add {n : ℕ} (f g : (Fin n → ZMod 2) → ZMod 2)
    (h x : Fin n → ZMod 2) :
    directionalDerivative (fun y => f y + g y) h x =
      directionalDerivative f h x + directionalDerivative g h x := by
  simp only [directionalDerivative]
  ring

/-- Shifting the evaluation point by the direction `h` leaves `D_h f` unchanged over `𝔽₂`. -/
@[simp, scoped grind =]
theorem directionalDerivative_shift {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (h x : Fin n → ZMod 2) :
    directionalDerivative f h (x + h) = directionalDerivative f h x := by
  rw [directionalDerivative, vec_add_cancel_right, add_comm, directionalDerivative]

/-- The directional derivative of an affine functional `y ↦ L y + c` in direction `h` is the
constant `L h`. -/
theorem directionalDerivative_linear_add_const {n : ℕ}
    (L : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) (c : ZMod 2) (h x : Fin n → ZMod 2) :
    directionalDerivative (fun y => L y + c) h x = L h := by
  simp only [directionalDerivative, map_add]
  have h1 : L x + L x = 0 := CharTwo.add_self_eq_zero (L x)
  have h2 : c + c = 0 := CharTwo.add_self_eq_zero c
  calc L x + c + (L x + L h + c) = (L x + L x) + (c + c) + L h := by ring
    _ = L h := by rw [h1, h2, zero_add, zero_add]

/-- Over `𝔽₂`, the sum of two points in an affine subspace lies in its direction. -/
theorem add_mem_direction_of_mem {n : ℕ} {V : AffineSubspace (ZMod 2) (Fin n → ZMod 2)}
    {a b : Fin n → ZMod 2} (ha : a ∈ V) (hb : b ∈ V) : a + b ∈ V.direction := by
  have h := AffineSubspace.vsub_mem_direction ha hb
  have hsub : a - b = a + b := funext fun i => CharTwo.sub_eq_add (a i) (b i)
  rwa [vsub_eq_sub, hsub] at h

/-- Over `𝔽₂`, translating a point of an affine subspace by a vector in its direction stays in the
subspace. -/
theorem add_mem_of_mem_direction {n : ℕ} {V : AffineSubspace (ZMod 2) (Fin n → ZMod 2)}
    {x h : Fin n → ZMod 2} (hx : x ∈ V) (hh : h ∈ V.direction) : x + h ∈ V := by
  have hv := AffineSubspace.vadd_mem_of_mem_direction hh hx
  rwa [vadd_eq_add, add_comm] at hv

/-- A map `T : (Fin n → ZMod 2) → (Fin m → ZMod 2)` is affine on an affine subspace `V` if it
agrees on `V` with `x ↦ M x + u` for some linear map `M` and offset `u`. -/
def IsAffineOn {n m : ℕ} (T : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (V : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) : Prop :=
  ∃ (M : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2)) (u : Fin m → ZMod 2),
    ∀ x ∈ V, T x = M x + u

/-- A scalar function `f : (Fin n → ZMod 2) → ZMod 2` is affine on an affine subspace `V` if it
agrees on `V` with `x ↦ L x + c` for some linear functional `L` and constant `c`. -/
def IsAffineScalarOn {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (V : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) : Prop :=
  ∃ (L : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) (c : ZMod 2), ∀ x ∈ V, f x = L x + c

/-- A vector-valued map is affine on `V` if and only if each coordinate function is affine on `V`.
-/
theorem isAffineOn_iff_forall_coord {n m : ℕ} (T : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (V : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) :
    IsAffineOn T V ↔ ∀ j : Fin m, IsAffineScalarOn (fun x => T x j) V := by
  constructor
  · rintro ⟨M, u, hMu⟩ j
    exact ⟨(LinearMap.proj j).comp M, u j, fun x hx => by
      simp only [LinearMap.comp_apply, LinearMap.proj_apply, hMu x hx, Pi.add_apply]⟩
  · intro hcoord
    choose L c hLc using hcoord
    refine ⟨LinearMap.pi L, c, fun x hx => ?_⟩
    funext j
    simp only [LinearMap.pi_apply, Pi.add_apply, hLc j x hx]

/-- Vector affinity restricts to any smaller affine subspace. -/
theorem IsAffineOn.mono {n m : ℕ} {T : (Fin n → ZMod 2) → (Fin m → ZMod 2)}
    {V W : AffineSubspace (ZMod 2) (Fin n → ZMod 2)} (hWV : W ≤ V) (hT : IsAffineOn T V) :
    IsAffineOn T W := by
  obtain ⟨M, u, hMu⟩ := hT
  exact ⟨M, u, fun x hx => hMu x (hWV hx)⟩

/-- Scalar affinity restricts to any smaller affine subspace. -/
theorem IsAffineScalarOn.mono {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    {V W : AffineSubspace (ZMod 2) (Fin n → ZMod 2)} (hWV : W ≤ V) (hf : IsAffineScalarOn f V) :
    IsAffineScalarOn f W := by
  obtain ⟨L, c, hLc⟩ := hf
  exact ⟨L, c, fun x hx => hLc x (hWV hx)⟩

/-- Constant scalar functions are affine on every affine subspace. -/
theorem IsAffineScalarOn.const {n : ℕ} (c : ZMod 2)
    (V : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) :
    IsAffineScalarOn (fun _ => c) V :=
  ⟨0, c, fun _ _ => by simp only [LinearMap.zero_apply, zero_add]⟩

/-- Any linear functional is affine on every affine subspace. -/
theorem IsAffineScalarOn.linear {n : ℕ} (L : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (V : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) :
    IsAffineScalarOn (fun x => L x) V :=
  ⟨L, 0, fun _ _ => by simp only [add_zero]⟩

/-- The dot product with a fixed vector is affine on every affine subspace. -/
theorem IsAffineScalarOn.dotProduct {n : ℕ} (w : Fin n → ZMod 2)
    (V : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) :
    IsAffineScalarOn (fun x => _root_.dotProduct w x) V := by
  refine ⟨{ toFun := fun x => _root_.dotProduct w x
            map_add' := fun x y => dotProduct_add w x y
            map_smul' := fun r x => by simp only [dotProduct_smul, smul_eq_mul, RingHom.id_apply] },
    0, fun _ _ => by simp only [LinearMap.coe_mk, AddHom.coe_mk, add_zero]⟩

/-- Pointwise sums of scalar functions affine on `V` are affine on `V`. -/
theorem IsAffineScalarOn.add {n : ℕ} {f g : (Fin n → ZMod 2) → ZMod 2}
    {V : AffineSubspace (ZMod 2) (Fin n → ZMod 2)}
    (hf : IsAffineScalarOn f V) (hg : IsAffineScalarOn g V) :
    IsAffineScalarOn (fun x => f x + g x) V := by
  obtain ⟨L₁, c₁, h₁⟩ := hf
  obtain ⟨L₂, c₂, h₂⟩ := hg
  refine ⟨L₁ + L₂, c₁ + c₂, fun x hx => ?_⟩
  simp only [h₁ x hx, h₂ x hx, LinearMap.add_apply]
  ring

/-- Scalar multiples of scalar functions affine on `V` are affine on `V`. -/
theorem IsAffineScalarOn.smul {n : ℕ} (r : ZMod 2) {f : (Fin n → ZMod 2) → ZMod 2}
    {V : AffineSubspace (ZMod 2) (Fin n → ZMod 2)} (hf : IsAffineScalarOn f V) :
    IsAffineScalarOn (fun x => r * f x) V := by
  obtain ⟨L, c, hLc⟩ := hf
  refine ⟨r • L, r * c, fun x hx => ?_⟩
  simp only [hLc x hx, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Finite sums of scalar functions affine on `V` are affine on `V`. -/
theorem IsAffineScalarOn.sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → (Fin n → ZMod 2) → ZMod 2) {V : AffineSubspace (ZMod 2) (Fin n → ZMod 2)}
    (hF : ∀ i ∈ s, IsAffineScalarOn (F i) V) :
    IsAffineScalarOn (fun x => ∑ i ∈ s, F i x) V := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using IsAffineScalarOn.const 0 V
  | @insert j t hjt ih =>
    have h1 : IsAffineScalarOn (F j) V := hF j (Finset.mem_insert_self j t)
    have h2 : IsAffineScalarOn (fun x => ∑ i ∈ t, F i x) V :=
      ih fun i hi => hF i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.sum_insert hjt] using h1.add h2

/-- If `T` is affine on `V` and agrees at `a, b ∈ V`, then shifting any point of `V` by `a + b`
leaves `T` invariant. -/
theorem IsAffineOn.apply_add_eq_of_eq {n m : ℕ} {T : (Fin n → ZMod 2) → (Fin m → ZMod 2)}
    {V : AffineSubspace (ZMod 2) (Fin n → ZMod 2)} (hT : IsAffineOn T V)
    {a b x : Fin n → ZMod 2} (ha : a ∈ V) (hb : b ∈ V) (hx : x ∈ V) (hab : T a = T b) :
    T (x + (a + b)) = T x := by
  obtain ⟨M, u, hMu⟩ := hT
  have hxh : x + (a + b) ∈ V := add_mem_of_mem_direction hx (add_mem_direction_of_mem ha hb)
  have hMab : M (a + b) = 0 := by
    have hEq : M a + u = M b + u := by rw [← hMu a ha, ← hMu b hb, hab]
    have hMaMb : M a = M b := add_right_cancel hEq
    rw [map_add, hMaMb, vec_add_self]
  rw [hMu _ hxh, map_add, hMab, add_zero, hMu x hx]

/-- If a scalar function `f` is affine on `V`, its directional derivative along any
`h ∈ V.direction` is constant on `V`. -/
theorem IsAffineScalarOn.directionalDerivative_eq {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    {V : AffineSubspace (ZMod 2) (Fin n → ZMod 2)} (hf : IsAffineScalarOn f V)
    {h x y : Fin n → ZMod 2} (hh : h ∈ V.direction) (hx : x ∈ V) (hy : y ∈ V) :
    directionalDerivative f h x = directionalDerivative f h y := by
  obtain ⟨L, c, hLc⟩ := hf
  have hxh : x + h ∈ V := add_mem_of_mem_direction hx hh
  have hyh : y + h ∈ V := add_mem_of_mem_direction hy hh
  have hd : ∀ z ∈ V, z + h ∈ V → directionalDerivative f h z = L h := fun z hz hzh => by
    rw [directionalDerivative_apply, hLc z hz, hLc (z + h) hzh]
    exact directionalDerivative_linear_add_const L c h z
  rw [hd x hx hxh, hd y hy hyh]

/-- A function `f : (Fin n → ZMod 2) → ZMod 2` is a *`k`-directional affine disperser*
([GryaznovPudlakTalebanfard2022]; [BraulovChukhinKulikovLevitskiiLevtsovMihajlinSmal2026],
Section 2, p. 4) if for every nonempty affine subspace `V` of dimension at least `k` and every
nonzero direction `h ∈ V.direction`, `directionalDerivative f h` is nonconstant on `V`. -/
def IsDirectionalAffineDisperser {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (k : ℕ) : Prop :=
  ∀ (V : AffineSubspace (ZMod 2) (Fin n → ZMod 2)),
    (V : Set (Fin n → ZMod 2)).Nonempty →
    k ≤ Module.finrank (ZMod 2) V.direction →
    ∀ h ∈ V.direction, h ≠ 0 →
      ∃ x ∈ V, ∃ y ∈ V, directionalDerivative f h x ≠ directionalDerivative f h y

/-! ### Boolean bridge (`Bool ↔ ZMod 2`) -/

/-- Converts a Boolean function `(Fin n → Bool) → Bool` into a function
`(Fin n → ZMod 2) → ZMod 2` via `Cslib.BitString.bitEquiv`. -/
def boolFnToZMod2 {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → ZMod 2) : ZMod 2 :=
  Cslib.BitString.bitEquiv.symm (f fun i => Cslib.BitString.bitEquiv (x i))

/-- Converts a function `(Fin n → ZMod 2) → ZMod 2` into a Boolean function
`(Fin n → Bool) → Bool` via `Cslib.BitString.bitEquiv`. -/
def zmod2FnToBool {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (x : Fin n → Bool) : Bool :=
  Cslib.BitString.bitEquiv (f fun i => Cslib.BitString.bitEquiv.symm (x i))

/-- Round-trip identity `boolFnToZMod2 (zmod2FnToBool f) = f`. -/
@[simp, scoped grind =]
theorem boolFnToZMod2_zmod2FnToBool {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    boolFnToZMod2 (zmod2FnToBool f) = f := by
  funext x
  simp only [boolFnToZMod2, zmod2FnToBool, RingEquiv.symm_apply_apply]

/-- Round-trip identity `zmod2FnToBool (boolFnToZMod2 f) = f`. -/
@[simp, scoped grind =]
theorem zmod2FnToBool_boolFnToZMod2 {n : ℕ} (f : (Fin n → Bool) → Bool) :
    zmod2FnToBool (boolFnToZMod2 f) = f := by
  funext x
  simp only [boolFnToZMod2, zmod2FnToBool, RingEquiv.apply_symm_apply]

/-- `boolFnToZMod2` lifts a coordinate projection `y ↦ y i` to `x ↦ x i`. -/
@[simp]
theorem boolFnToZMod2_coord {n : ℕ} (i : Fin n) (x : Fin n → ZMod 2) :
    boolFnToZMod2 (fun y => y i) x = x i :=
  Cslib.BitString.bitEquiv.symm_apply_apply (x i)

/-- `boolFnToZMod2` turns pointwise Boolean `xor` into pointwise addition in `ZMod 2`. -/
@[simp]
theorem boolFnToZMod2_xor {n : ℕ} (f g : (Fin n → Bool) → Bool) (x : Fin n → ZMod 2) :
    boolFnToZMod2 (fun y => f y ^^ g y) x = boolFnToZMod2 f x + boolFnToZMod2 g x :=
  map_add Cslib.BitString.bitEquiv.symm _ _

/-- `boolFnToZMod2` turns pointwise Boolean `and` into pointwise multiplication in `ZMod 2`. -/
@[simp]
theorem boolFnToZMod2_and {n : ℕ} (f g : (Fin n → Bool) → Bool) (x : Fin n → ZMod 2) :
    boolFnToZMod2 (fun y => f y && g y) x = boolFnToZMod2 f x * boolFnToZMod2 g x :=
  map_mul Cslib.BitString.bitEquiv.symm _ _

/-- A Boolean function `f : (Fin n → Bool) → Bool` is a `k`-directional affine disperser if its
`ZMod 2` lift `boolFnToZMod2 f` is a `k`-directional affine disperser. -/
def IsBoolDirectionalAffineDisperser {n : ℕ} (f : (Fin n → Bool) → Bool) (k : ℕ) : Prop :=
  IsDirectionalAffineDisperser (boolFnToZMod2 f) k

end DirectionalDefs

/-! ### Core structural and closure theorems -/

section Structural

/-- Directional affine dispersers are monotone in the dimension parameter `k`. -/
theorem isDirectionalAffineDisperser_mono {n k₁ k₂ : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (hk : k₁ ≤ k₂) (hf : IsDirectionalAffineDisperser f k₁) :
    IsDirectionalAffineDisperser f k₂ :=
  fun V hV hdim => hf V hV (hk.trans hdim)

/-- No function on `n ≥ 1` variables is a `1`-directional affine disperser, because `D_h f` is
invariant under `x ↦ x + h` and hence constant on every `1`-dimensional affine line `{x, x + h}`.
-/
theorem not_isDirectionalAffineDisperser_one {n : ℕ} (hn : 1 ≤ n)
    (f : (Fin n → ZMod 2) → ZMod 2) : ¬ IsDirectionalAffineDisperser f 1 := by
  intro hf
  let h : Fin n → ZMod 2 := Pi.single ⟨0, hn⟩ 1
  have hh0 : h ≠ 0 := fun h0 => by
    have := congrFun h0 ⟨0, hn⟩
    simp only [h, Pi.single_eq_same, Pi.zero_apply] at this
    exact one_ne_zero this
  let W : Submodule (ZMod 2) (Fin n → ZMod 2) := Submodule.span (ZMod 2) {h}
  let V : AffineSubspace (ZMod 2) (Fin n → ZMod 2) := AffineSubspace.mk' 0 W
  have hdim : Module.finrank (ZMod 2) V.direction = 1 := by
    rw [AffineSubspace.direction_mk']
    exact finrank_span_singleton hh0
  obtain ⟨x, hx, y, hy, hne⟩ := hf V ⟨0, AffineSubspace.self_mem_mk' 0 W⟩ (le_of_eq hdim.symm)
    h (by rw [AffineSubspace.direction_mk']; exact Submodule.subset_span rfl) hh0
  have hmem : ∀ z ∈ V, z = 0 ∨ z = h := fun z hz => by
    rw [AffineSubspace.mem_mk', vsub_eq_sub, sub_zero, Submodule.mem_span_singleton] at hz
    obtain ⟨a, rfl⟩ := hz
    fin_cases a
    · exact Or.inl (zero_smul (ZMod 2) h)
    · exact Or.inr (one_smul (ZMod 2) h)
  have hdh : directionalDerivative f h h = directionalDerivative f h 0 := by
    simpa only [zero_add] using directionalDerivative_shift f h 0
  rcases hmem x hx with rfl | rfl <;> rcases hmem y hy with rfl | rfl
  · exact hne rfl
  · exact hne hdh.symm
  · exact hne hdh
  · exact hne rfl

/-- A `k`-directional affine disperser with `1 ≤ k` cannot be affine on any affine subspace of
dimension at least `k` (core step of Corollary 3.2, p. 5 of
[BraulovChukhinKulikovLevitskiiLevtsovMihajlinSmal2026]). -/
theorem not_isAffineOn_of_isDirectionalAffineDisperser {n k : ℕ}
    {f : (Fin n → ZMod 2) → ZMod 2} (hf : IsDirectionalAffineDisperser f k) (hk : 1 ≤ k)
    {V : AffineSubspace (ZMod 2) (Fin n → ZMod 2)}
    (hdim : k ≤ Module.finrank (ZMod 2) V.direction) : ¬ IsAffineScalarOn f V := by
  intro haff
  have hpos : 0 < Module.finrank (ZMod 2) V.direction := lt_of_lt_of_le hk hdim
  have hVne : (V : Set (Fin n → ZMod 2)).Nonempty := by
    rw [AffineSubspace.nonempty_iff_ne_bot]
    rintro rfl
    rw [AffineSubspace.direction_bot, finrank_bot] at hpos
    exact Nat.lt_irrefl 0 hpos
  have hdir : V.direction ≠ ⊥ := fun hbot => by
    rw [hbot, finrank_bot] at hpos
    exact Nat.lt_irrefl 0 hpos
  obtain ⟨h, hh, hh0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdir
  obtain ⟨x, hx, y, hy, hne⟩ := hf V hVne hdim h hh hh0
  exact hne (haff.directionalDerivative_eq hh hx hy)

/-- Pulling back a `k`-directional affine disperser along any injective affine map yields a
`k`-directional affine disperser. -/
theorem isDirectionalAffineDisperser_comp_injective_affineMap {m n k : ℕ}
    {f : (Fin n → ZMod 2) → ZMod 2}
    (φ : (Fin m → ZMod 2) →ᵃ[ZMod 2] (Fin n → ZMod 2)) (hφ : Function.Injective φ)
    (hf : IsDirectionalAffineDisperser f k) :
    IsDirectionalAffineDisperser (f ∘ φ) k := by
  have hlin_inj : Function.Injective φ.linear := fun v w hvw => by
    have h1 : φ (v +ᵥ (0 : Fin m → ZMod 2)) = φ (w +ᵥ (0 : Fin m → ZMod 2)) := by
      rw [φ.map_vadd, φ.map_vadd, hvw]
    simpa only [vadd_eq_add, add_zero] using hφ h1
  intro V hVne hdim h hh hh0
  let W : AffineSubspace (ZMod 2) (Fin n → ZMod 2) := V.map φ
  have hWne : (W : Set (Fin n → ZMod 2)).Nonempty := hVne.image φ
  have hWdim : Module.finrank (ZMod 2) W.direction = Module.finrank (ZMod 2) V.direction := by
    rw [AffineSubspace.map_direction]
    have h1 := (LinearEquiv.ofInjective (φ.linear.domRestrict V.direction)
      (hlin_inj.comp Subtype.val_injective)).finrank_eq
    rw [LinearMap.range_domRestrict] at h1
    exact h1.symm
  have hh' : φ.linear h ∈ W.direction := by
    rw [AffineSubspace.map_direction]
    exact Submodule.mem_map_of_mem hh
  have hh'0 : φ.linear h ≠ 0 := fun h0 => hh0 (hlin_inj (h0.trans (map_zero φ.linear).symm))
  obtain ⟨x', hx', y', hy', hne⟩ := hf W hWne (hWdim ▸ hdim) (φ.linear h) hh' hh'0
  obtain ⟨x, hx, rfl⟩ := AffineSubspace.mem_map.mp hx'
  obtain ⟨y, hy, rfl⟩ := AffineSubspace.mem_map.mp hy'
  have hcomp : ∀ z, directionalDerivative (f ∘ φ) h z =
      directionalDerivative f (φ.linear h) (φ z) := fun z => by
    have hstep : φ (z + h) = φ z + φ.linear h := by
      simpa only [vadd_eq_add, add_comm] using φ.map_vadd z h
    simp only [directionalDerivative, Function.comp_apply, hstep]
  exact ⟨x, hx, y, hy, by rw [hcomp x, hcomp y]; exact hne⟩

/-- Directional affine dispersers are invariant under invertible affine transformations. -/
theorem isDirectionalAffineDisperser_comp_affineEquiv {n k : ℕ}
    {f : (Fin n → ZMod 2) → ZMod 2}
    (e : (Fin n → ZMod 2) ≃ᵃ[ZMod 2] (Fin n → ZMod 2))
    (hf : IsDirectionalAffineDisperser f k) :
    IsDirectionalAffineDisperser (f ∘ e) k :=
  isDirectionalAffineDisperser_comp_injective_affineMap e.toAffineMap e.injective hf

/-! ### Hyperplane substitution and restriction -/

/-- The coordinate index equivalence `Fin n ≃ Fin (n - 1 + 1)` available whenever `Fin n` is
inhabited by a pivot coordinate `i : Fin n`. -/
def pivotCongr {n : ℕ} (i : Fin n) : Fin n ≃ Fin (n - 1 + 1) :=
  finCongr (Nat.sub_add_cancel (Fin.pos i)).symm

/-- Affine hyperplane embedding substituting `x i = 1 + ∑_{j ≠ i} lam j * x j` for a coordinate
`i : Fin n`, mapping `Fin (n - 1) → ZMod 2` into `{x : Fin n → ZMod 2 | dotProduct lam x = 1}`
whenever `lam i = 1` ([BraulovChukhinKulikovLevitskiiLevtsovMihajlinSmal2026], Corollary 1.2,
Step 3, p. 7). -/
def hyperplaneEmbed {n : ℕ} (lam : Fin n → ZMod 2) (i : Fin n)
    (y : Fin (n - 1) → ZMod 2) : Fin n → ZMod 2 :=
  let e := pivotCongr i
  let i' := e i
  let pivotVal : ZMod 2 := 1 + ∑ j : Fin (n - 1), lam (e.symm (i'.succAbove j)) * y j
  fun k => Fin.insertNth (α := fun _ => ZMod 2) i' pivotVal y (e k)

/-- Value of `hyperplaneEmbed lam i y` at the pivot coordinate `i`. -/
theorem hyperplaneEmbed_apply_self {n : ℕ} (lam : Fin n → ZMod 2) (i : Fin n)
    (y : Fin (n - 1) → ZMod 2) :
    hyperplaneEmbed lam i y i =
      1 + ∑ j : Fin (n - 1), lam ((pivotCongr i).symm ((pivotCongr i i).succAbove j)) * y j := by
  simp only [hyperplaneEmbed, Fin.insertNth_apply_same]

/-- Value of `hyperplaneEmbed lam i y` at each non-pivot coordinate. -/
theorem hyperplaneEmbed_apply_succAbove {n : ℕ} (lam : Fin n → ZMod 2) (i : Fin n)
    (y : Fin (n - 1) → ZMod 2) (j : Fin (n - 1)) :
    hyperplaneEmbed lam i y ((pivotCongr i).symm ((pivotCongr i i).succAbove j)) = y j := by
  simp only [hyperplaneEmbed, Equiv.apply_symm_apply, Fin.insertNth_apply_succAbove]

/-- The hyperplane embedding `hyperplaneEmbed lam i` is injective. -/
theorem hyperplaneEmbed_injective {n : ℕ} (lam : Fin n → ZMod 2) (i : Fin n) :
    Function.Injective (hyperplaneEmbed lam i) := by
  intro y₁ y₂ hEq
  funext j
  have h := congrFun hEq ((pivotCongr i).symm ((pivotCongr i i).succAbove j))
  rwa [hyperplaneEmbed_apply_succAbove, hyperplaneEmbed_apply_succAbove] at h

/-- Linear part of `hyperplaneEmbed lam i`, setting the pivot coordinate `i` to
`∑_{j ≠ i} lam j * y j`. -/
def hyperplaneEmbedLinear {n : ℕ} (lam : Fin n → ZMod 2) (i : Fin n) :
    (Fin (n - 1) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun y k :=
    Fin.insertNth (α := fun _ => ZMod 2) (pivotCongr i i)
      (∑ j : Fin (n - 1), lam ((pivotCongr i).symm ((pivotCongr i i).succAbove j)) * y j) y
      (pivotCongr i k)
  map_add' y₁ y₂ := by
    funext k
    simp only [Pi.add_apply]
    generalize pivotCongr i k = k'
    refine Fin.succAboveCases (pivotCongr i i) ?_ (fun j => ?_) k'
    · simp only [Fin.insertNth_apply_same, mul_add, Finset.sum_add_distrib]
    · simp only [Fin.insertNth_apply_succAbove, Pi.add_apply]
  map_smul' r y := by
    funext k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    generalize pivotCongr i k = k'
    refine Fin.succAboveCases (pivotCongr i i) ?_ (fun j => ?_) k'
    · simp only [Fin.insertNth_apply_same, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    · simp only [Fin.insertNth_apply_succAbove, Pi.smul_apply, smul_eq_mul]

/-- The hyperplane substitution `hyperplaneEmbed lam i` packaged as a Mathlib `AffineMap`. -/
def hyperplaneEmbedAffine {n : ℕ} (lam : Fin n → ZMod 2) (i : Fin n) :
    (Fin (n - 1) → ZMod 2) →ᵃ[ZMod 2] (Fin n → ZMod 2) where
  toFun := hyperplaneEmbed lam i
  linear := hyperplaneEmbedLinear lam i
  map_vadd' p v := by
    funext k
    simp only [vadd_eq_add, Pi.add_apply, hyperplaneEmbed, hyperplaneEmbedLinear,
      LinearMap.coe_mk, AddHom.coe_mk]
    generalize pivotCongr i k = k'
    refine Fin.succAboveCases (pivotCongr i i) ?_ (fun j => ?_) k'
    · simp only [Fin.insertNth_apply_same, mul_add, Finset.sum_add_distrib]
      ring
    · simp only [Fin.insertNth_apply_succAbove, Pi.add_apply]

/-- Evaluating `hyperplaneEmbedAffine lam i` at `y` yields `hyperplaneEmbed lam i y`. -/
@[simp, scoped grind =]
theorem hyperplaneEmbedAffine_apply {n : ℕ} (lam : Fin n → ZMod 2) (i : Fin n)
    (y : Fin (n - 1) → ZMod 2) :
    hyperplaneEmbedAffine lam i y = hyperplaneEmbed lam i y :=
  rfl

/-- Every point in the image of `hyperplaneEmbed lam i` lies on `{x | dotProduct lam x = 1}`
whenever `lam i = 1`. -/
@[scoped grind =]
theorem dotProduct_hyperplaneEmbed {n : ℕ} (lam : Fin n → ZMod 2) (i : Fin n)
    (hi : lam i = 1) (y : Fin (n - 1) → ZMod 2) :
    dotProduct lam (hyperplaneEmbed lam i y) = 1 := by
  let e := pivotCongr i
  let i' := e i
  have hsum : dotProduct lam (hyperplaneEmbed lam i y) =
      ∑ k' : Fin (n - 1 + 1), lam (e.symm k') * hyperplaneEmbed lam i y (e.symm k') := by
    simpa only [dotProduct] using (Fintype.sum_equiv e.symm _ _ fun _ => rfl).symm
  rw [hsum, Fin.sum_univ_succAbove _ i']
  simp only [e, i', Equiv.symm_apply_apply, hi, one_mul, hyperplaneEmbed_apply_self,
    hyperplaneEmbed_apply_succAbove]
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- The range of `hyperplaneEmbed lam i` is exactly the affine hyperplane
`{x : Fin n → ZMod 2 | dotProduct lam x = 1}` whenever `lam i = 1`. -/
theorem range_hyperplaneEmbed {n : ℕ} (lam : Fin n → ZMod 2) (i : Fin n) (hi : lam i = 1) :
    Set.range (hyperplaneEmbed lam i) = {x : Fin n → ZMod 2 | dotProduct lam x = 1} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact dotProduct_hyperplaneEmbed lam i hi y
  · intro hx
    let e := pivotCongr i
    let i' := e i
    let y : Fin (n - 1) → ZMod 2 := fun j => x (e.symm (i'.succAbove j))
    refine ⟨y, ?_⟩
    have hsplit : dotProduct lam x =
        x i + ∑ j : Fin (n - 1), lam (e.symm (i'.succAbove j)) * y j := by
      have h1 : dotProduct lam x =
          ∑ k' : Fin (n - 1 + 1), lam (e.symm k') * x (e.symm k') := by
        simpa only [dotProduct] using (Fintype.sum_equiv e.symm _ _ fun _ => rfl).symm
      rw [h1, Fin.sum_univ_succAbove _ i']
      simp only [i', Equiv.symm_apply_apply, hi, one_mul, y]
    funext k
    have hke : k = e.symm (e k) := (e.symm_apply_apply k).symm
    rw [hke]
    refine Fin.succAboveCases i' ?_ (fun j => ?_) (e k)
    · simp only [i', Equiv.symm_apply_apply, hyperplaneEmbed_apply_self]
      have h1 : 1 = x i + ∑ j : Fin (n - 1), lam (e.symm (i'.succAbove j)) * y j :=
        hx.symm.trans hsplit
      rw [h1, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · exact hyperplaneEmbed_apply_succAbove lam i y j

/-- The image of the whole space under `hyperplaneEmbedAffine lam i` is an `(n - 1)`-dimensional
affine subspace. -/
theorem finrank_direction_map_hyperplaneEmbed {n : ℕ} (lam : Fin n → ZMod 2) (i : Fin n) :
    Module.finrank (ZMod 2)
      ((⊤ : AffineSubspace (ZMod 2) (Fin (n - 1) → ZMod 2)).map
        (hyperplaneEmbedAffine lam i)).direction = n - 1 := by
  have hlin_inj : Function.Injective (hyperplaneEmbedAffine lam i).linear := fun v w hvw => by
    have h1 : hyperplaneEmbedAffine lam i (v +ᵥ (0 : Fin (n - 1) → ZMod 2)) =
        hyperplaneEmbedAffine lam i (w +ᵥ (0 : Fin (n - 1) → ZMod 2)) := by
      rw [(hyperplaneEmbedAffine lam i).map_vadd, (hyperplaneEmbedAffine lam i).map_vadd, hvw]
    simpa only [vadd_eq_add, add_zero] using hyperplaneEmbed_injective lam i h1
  rw [AffineSubspace.map_direction, AffineSubspace.direction_top]
  have h1 := (LinearEquiv.ofInjective
    ((hyperplaneEmbedAffine lam i).linear.domRestrict (⊤ : Submodule (ZMod 2) _))
    (hlin_inj.comp Subtype.val_injective)).finrank_eq
  rw [LinearMap.range_domRestrict] at h1
  rw [← h1, finrank_top, Module.finrank_fin_fun]

/-- Restricting a `k`-directional affine disperser to an affine hyperplane via `hyperplaneEmbed`
yields a `k`-directional affine disperser on `n - 1` variables
([BraulovChukhinKulikovLevitskiiLevtsovMihajlinSmal2026], Corollary 1.2, Step 3, p. 7). -/
theorem isDirectionalAffineDisperser_restrictHyperplane {n k : ℕ}
    {f : (Fin n → ZMod 2) → ZMod 2} (lam : Fin n → ZMod 2) (i : Fin n)
    (hf : IsDirectionalAffineDisperser f k) :
    IsDirectionalAffineDisperser (f ∘ hyperplaneEmbed lam i) k :=
  isDirectionalAffineDisperser_comp_injective_affineMap
    (hyperplaneEmbedAffine lam i) (hyperplaneEmbed_injective lam i) hf

end Structural

/-! ### Subspace trimming and affine hyperplanes -/

section SubspaceGeometry

/-- Relative complement inside a submodule `W` of a finite-dimensional `ZMod 2`-vector space. -/
private theorem exists_submodule_compl_in {n : ℕ}
    {L W : Submodule (ZMod 2) (Fin n → ZMod 2)} (hLW : L ≤ W) :
    ∃ U : Submodule (ZMod 2) (Fin n → ZMod 2), U ≤ W ∧ U ⊓ L = ⊥ ∧ U ⊔ L = W := by
  obtain ⟨U', hU'⟩ := Submodule.exists_isCompl (L.comap W.subtype)
  refine ⟨U'.map W.subtype, Submodule.map_subtype_le W U', ?_, ?_⟩
  · rw [eq_bot_iff]
    rintro y ⟨hyU, hyL⟩
    obtain ⟨⟨w, hwW⟩, hwU, rfl⟩ := Submodule.mem_map.mp hyU
    have hmem : (⟨w, hwW⟩ : W) ∈ L.comap W.subtype ⊓ U' := ⟨hyL, hwU⟩
    rw [hU'.inf_eq_bot, Submodule.mem_bot] at hmem
    exact congrArg Subtype.val hmem
  · refine le_antisymm (sup_le (Submodule.map_subtype_le W U') hLW) fun w hw => ?_
    have htop : (⟨w, hw⟩ : W) ∈ L.comap W.subtype ⊔ U' := by
      rw [hU'.sup_eq_top]
      trivial
    obtain ⟨l, hl, u, hu, hlu⟩ := Submodule.mem_sup.mp htop
    rw [sup_comm]
    exact Submodule.mem_sup.mpr
      ⟨l.val, hl, u.val, Submodule.mem_map.mpr ⟨u, hu, rfl⟩, congrArg Subtype.val hlu⟩

/-- Every submodule `U` of `Fin n → ZMod 2` of dimension at least `r` contains a submodule of exact
dimension `r`. -/
theorem exists_submodule_le_finrank_eq {n r : ℕ}
    {U : Submodule (ZMod 2) (Fin n → ZMod 2)} (hr : r ≤ Module.finrank (ZMod 2) U) :
    ∃ U₀ : Submodule (ZMod 2) (Fin n → ZMod 2), U₀ ≤ U ∧ Module.finrank (ZMod 2) U₀ = r := by
  let b := Module.finBasis (ZMod 2) U
  let emb : Fin r → Fin (Module.finrank (ZMod 2) U) := Fin.castLE hr
  have hemb : Function.Injective emb := Fin.castLE_injective hr
  let v : Fin r → Fin n → ZMod 2 := fun j => (b (emb j)).val
  have hv_lin : LinearIndependent (ZMod 2) v := by
    have h1 : LinearIndependent (ZMod 2) (fun j : Fin r => b (emb j)) :=
      b.linearIndependent.comp emb hemb
    exact h1.map' U.subtype U.ker_subtype
  refine ⟨Submodule.span (ZMod 2) (Set.range v), ?_, ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact (b (emb j)).property
  · rw [finrank_span_eq_card hv_lin, Fintype.card_fin]

/-- Any affine subspace `V` containing a point `v₀` and a direction vector `h ∈ V.direction` with
`1 ≤ k ≤ dim V` contains a `k`-dimensional affine subspace `W ≤ V` still containing `v₀` and
having `h ∈ W.direction`. -/
theorem exists_affineSubspace_le_finrank_eq_mem_direction {n k : ℕ}
    {V : AffineSubspace (ZMod 2) (Fin n → ZMod 2)} {v₀ h : Fin n → ZMod 2}
    (hv₀ : v₀ ∈ V) (hh : h ∈ V.direction) (hk : 1 ≤ k)
    (hdim : k ≤ Module.finrank (ZMod 2) V.direction) :
    ∃ W : AffineSubspace (ZMod 2) (Fin n → ZMod 2),
      W ≤ V ∧ v₀ ∈ W ∧ h ∈ W.direction ∧ Module.finrank (ZMod 2) W.direction = k := by
  by_cases hh0 : h = 0
  · obtain ⟨D, hDV, hDdim⟩ := exists_submodule_le_finrank_eq hdim
    refine ⟨AffineSubspace.mk' v₀ D, ?_, AffineSubspace.self_mem_mk' v₀ D, ?_, ?_⟩
    · intro x hx
      rw [AffineSubspace.mem_mk'] at hx
      have := AffineSubspace.vadd_mem_of_mem_direction (hDV hx) hv₀
      rwa [vsub_vadd] at this
    · rw [AffineSubspace.direction_mk', hh0]
      exact Submodule.zero_mem D
    · rwa [AffineSubspace.direction_mk']
  · let L : Submodule (ZMod 2) (Fin n → ZMod 2) := Submodule.span (ZMod 2) {h}
    have hLV : L ≤ V.direction := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hh)
    have hLdim : Module.finrank (ZMod 2) L = 1 := finrank_span_singleton hh0
    obtain ⟨U, hUV, hUL, hUsup⟩ := exists_submodule_compl_in hLV
    have hUdim : Module.finrank (ZMod 2) U + 1 = Module.finrank (ZMod 2) V.direction := by
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq U L
      rw [hUsup, hUL, finrank_bot, add_zero, hLdim] at hmod
      exact hmod.symm
    obtain ⟨U₀, hU₀U, hU₀dim⟩ := exists_submodule_le_finrank_eq (U := U) (r := k - 1) (by omega)
    let D : Submodule (ZMod 2) (Fin n → ZMod 2) := U₀ ⊔ L
    have hDV : D ≤ V.direction := sup_le (hU₀U.trans hUV) hLV
    have hU₀L : U₀ ⊓ L = ⊥ := eq_bot_iff.mpr ((inf_le_inf_right L hU₀U).trans hUL.le)
    have hDdim : Module.finrank (ZMod 2) D = k := by
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq U₀ L
      rw [hU₀L, finrank_bot, add_zero, hU₀dim, hLdim] at hmod
      change Module.finrank (ZMod 2) ↥(U₀ ⊔ L) = k
      omega
    refine ⟨AffineSubspace.mk' v₀ D, ?_, AffineSubspace.self_mem_mk' v₀ D, ?_, ?_⟩
    · intro x hx
      rw [AffineSubspace.mem_mk'] at hx
      have := AffineSubspace.vadd_mem_of_mem_direction (hDV hx) hv₀
      rwa [vsub_vadd] at this
    · rw [AffineSubspace.direction_mk']
      exact Submodule.mem_sup_right (Submodule.subset_span rfl)
    · rwa [AffineSubspace.direction_mk']

/-- Any affine subspace `V` containing points `a` and `b` with `1 ≤ k ≤ dim V` contains a
`k`-dimensional affine subspace `W ≤ V` still containing both `a` and `b`. -/
theorem exists_affineSubspace_le_finrank_eq_mem_pair {n k : ℕ}
    {V : AffineSubspace (ZMod 2) (Fin n → ZMod 2)} {a b : Fin n → ZMod 2}
    (ha : a ∈ V) (hb : b ∈ V) (hk : 1 ≤ k)
    (hdim : k ≤ Module.finrank (ZMod 2) V.direction) :
    ∃ W : AffineSubspace (ZMod 2) (Fin n → ZMod 2),
      W ≤ V ∧ a ∈ W ∧ b ∈ W ∧ Module.finrank (ZMod 2) W.direction = k := by
  obtain ⟨W, hWV, haW, habW, hWdim⟩ :=
    exists_affineSubspace_le_finrank_eq_mem_direction ha (add_mem_direction_of_mem ha hb) hk hdim
  have hbW : b ∈ W := by
    have := add_mem_of_mem_direction haW habW
    rwa [← add_assoc, vec_add_self, zero_add] at this
  exact ⟨W, hWV, haW, hbW, hWdim⟩

/-- The affine subspace `{x : Fin n → ZMod 2 | φ x = γ}` cut out by a single affine equation. -/
def affineEqSubspace {n : ℕ} (φ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) (γ : ZMod 2) :
    AffineSubspace (ZMod 2) (Fin n → ZMod 2) where
  carrier := {x | φ x = γ}
  smul_vsub_vadd_mem' c p₁ p₂ p₃ hp₁ hp₂ hp₃ := by
    simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, map_add, map_smul, map_sub] at *
    rw [hp₁, hp₂, hp₃, sub_self, smul_zero, zero_add]

/-- Membership characterization of `affineEqSubspace φ γ`. -/
@[simp, scoped grind =]
theorem mem_affineEqSubspace {n : ℕ} (φ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (γ : ZMod 2) (x : Fin n → ZMod 2) :
    x ∈ affineEqSubspace φ γ ↔ φ x = γ :=
  Iff.rfl

/-- Whenever `V` contains a point satisfying `φ a = γ`, intersecting `V` with
`affineEqSubspace φ γ` decreases the dimension by at most `1`. -/
theorem finrank_direction_inf_affineEqSubspace_ge {n : ℕ}
    (V : AffineSubspace (ZMod 2) (Fin n → ZMod 2))
    (φ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) (γ : ZMod 2)
    {a : Fin n → ZMod 2} (haV : a ∈ V) (haH : φ a = γ) :
    Module.finrank (ZMod 2) V.direction ≤
      Module.finrank (ZMod 2) (V ⊓ affineEqSubspace φ γ).direction + 1 := by
  have haInf : a ∈ V ⊓ affineEqSubspace φ γ := ⟨haV, haH⟩
  have hdir : (V ⊓ affineEqSubspace φ γ).direction = V.direction ⊓ LinearMap.ker φ := by
    ext v
    rw [← AffineSubspace.vadd_mem_iff_mem_direction v haInf]
    change v +ᵥ a ∈ V ∧ φ (v +ᵥ a) = γ ↔ v ∈ V.direction ∧ φ v = 0
    rw [AffineSubspace.vadd_mem_iff_mem_direction v haV, vadd_eq_add, map_add, haH,
      add_eq_right]
  rw [hdir]
  have hrn := Cslib.ForMathlib.LinearMap.finrank_map_add_finrank_inf_ker φ V.direction
  have hle : Module.finrank (ZMod 2) (V.direction.map φ) ≤ 1 := by
    calc Module.finrank (ZMod 2) (V.direction.map φ)
        ≤ Module.finrank (ZMod 2) (ZMod 2) := Submodule.finrank_le _
      _ = 1 := Module.finrank_self (ZMod 2)
  omega

end SubspaceGeometry

/-! ### Unconditional `O(log n)` counting existence -/

section CountingExistence

open Classical in
/-- For any nonempty `k`-dimensional affine subspace `V` (`1 ≤ k`) and nonzero direction
`h ∈ V.direction`, at most `2 * 2 ^ (2 ^ n - 2 ^ (k - 1))` functions on `Fin n → ZMod 2` have
constant directional derivative `D_h f` on `V`. -/
theorem card_directionalDerivative_const_on_le {n k : ℕ}
    {V : AffineSubspace (ZMod 2) (Fin n → ZMod 2)}
    (hVne : (V : Set (Fin n → ZMod 2)).Nonempty)
    (hdim : Module.finrank (ZMod 2) V.direction = k)
    {h : Fin n → ZMod 2} (hh : h ∈ V.direction) (hh0 : h ≠ 0) :
    (Finset.univ.filter fun f : (Fin n → ZMod 2) → ZMod 2 =>
      ∀ x ∈ V, ∀ y ∈ V, directionalDerivative f h x = directionalDerivative f h y).card ≤
        2 * 2 ^ (2 ^ n - 2 ^ (k - 1)) := by
  obtain ⟨v₀, hv₀⟩ := hVne
  let L : Submodule (ZMod 2) (Fin n → ZMod 2) := Submodule.span (ZMod 2) {h}
  have hLV : L ≤ V.direction := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hh)
  have hLdim : Module.finrank (ZMod 2) L = 1 := finrank_span_singleton hh0
  obtain ⟨U, hUV, hUL, hUsup⟩ := exists_submodule_compl_in hLV
  have hUdim : Module.finrank (ZMod 2) U = k - 1 := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq U L
    rw [hUsup, hUL, finrank_bot, add_zero, hdim, hLdim] at hmod
    omega
  let B : Set (Fin n → ZMod 2) := Set.range fun u : U => v₀ + u.val + h
  have hB_card : Fintype.card B = 2 ^ (k - 1) := by
    have hinj : Function.Injective (fun u : U => v₀ + u.val + h) := fun u₁ u₂ hEq =>
      Subtype.ext (add_left_cancel (add_right_cancel hEq))
    rw [Set.card_range_of_injective hinj, Module.card_eq_pow_finrank (K := ZMod 2),
      ZMod.card, hUdim]
  have hshift_notMem : ∀ z ∈ B, z + h ∉ B ∧ z + h ∈ V := by
    rintro _ ⟨u, rfl⟩
    rw [vec_add_cancel_right]
    refine ⟨?_, add_mem_of_mem_direction hv₀ (hUV u.property)⟩
    rintro ⟨u', hu'⟩
    have h1 : u'.val + h = u.val := add_left_cancel (by simpa only [add_assoc] using hu')
    have hhu : h = u.val + u'.val := by
      have h2 := congrArg (· + u'.val) h1
      rw [add_comm u'.val h, vec_add_cancel_right] at h2
      exact h2
    have hmem : h ∈ U ⊓ L := ⟨hhu ▸ U.add_mem u.property u'.property, Submodule.subset_span rfl⟩
    rw [hUL, Submodule.mem_bot] at hmem
    exact hh0 hmem
  let enc : ((Fin n → ZMod 2) → ZMod 2) →
      ZMod 2 × ({x : Fin n → ZMod 2 // x ∉ B} → ZMod 2) :=
    fun f => (directionalDerivative f h v₀, fun x => f x.val)
  calc _ ≤ (Finset.univ : Finset (ZMod 2 × ({x : Fin n → ZMod 2 // x ∉ B} → ZMod 2))).card := by
        refine Finset.card_le_card_of_injOn enc (fun _ _ => Finset.mem_univ _) ?_
        intro f hf g hg hEq
        simp only [enc, Prod.mk.injEq] at hEq
        funext z
        by_cases hz : z ∈ B
        · obtain ⟨hnotB, hmemV⟩ := hshift_notMem z hz
          have hzh_eq : f (z + h) = g (z + h) := congrFun hEq.2 ⟨z + h, hnotB⟩
          have hdf : directionalDerivative f h (z + h) = directionalDerivative f h v₀ :=
            (Finset.mem_filter.mp hf).2 (z + h) hmemV v₀ hv₀
          have hdg : directionalDerivative g h (z + h) = directionalDerivative g h v₀ :=
            (Finset.mem_filter.mp hg).2 (z + h) hmemV v₀ hv₀
          have hsum : f (z + h) + f z = g (z + h) + g z := by
            simpa only [directionalDerivative, vec_add_cancel_right] using
              hdf.trans (hEq.1.trans hdg.symm)
          rw [hzh_eq] at hsum
          exact add_left_cancel hsum
        · exact congrFun hEq.2 ⟨z, hz⟩
    _ = 2 * 2 ^ (2 ^ n - 2 ^ (k - 1)) := by
      rw [Finset.card_univ, Fintype.card_prod, ZMod.card, Fintype.card_fun, ZMod.card,
        Fintype.card_subtype_compl, hB_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Unconditional counting existence of `k`-directional affine dispersers: whenever
`(k + 2) * n + 1 < 2 ^ (k - 1)`, there exists a `k`-directional affine disperser on `n` bits. -/
theorem exists_isDirectionalAffineDisperser_of_pow_gt {n k : ℕ}
    (h : (k + 2) * n + 1 < 2 ^ (k - 1)) :
    ∃ f : (Fin n → ZMod 2) → ZMod 2, IsDirectionalAffineDisperser f k := by
  classical
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have : k = 0 := by omega
    subst this
    simp at h
  by_cases hkn : k ≤ n
  · by_contra hno
    push Not at hno
    let Param := (Fin n → ZMod 2) × (Fin k → Fin n → ZMod 2) × (Fin n → ZMod 2)
    let subOf : Param → AffineSubspace (ZMod 2) (Fin n → ZMod 2) :=
      fun p => AffineSubspace.mk' p.1 (Submodule.span (ZMod 2) (Set.range p.2.1))
    let Good : Finset Param := Finset.univ.filter fun p =>
      Module.finrank (ZMod 2) (subOf p).direction = k ∧
        p.2.2 ∈ (subOf p).direction ∧ p.2.2 ≠ 0
    have hcard : (Finset.univ : Finset ((Fin n → ZMod 2) → ZMod 2)).card ≤
        Good.card * (2 * 2 ^ (2 ^ n - 2 ^ (k - 1))) := by
      refine Finset.card_le_card_mul_of_forall_exists (t := Good)
        (fun p => Finset.univ.filter fun f : (Fin n → ZMod 2) → ZMod 2 =>
          ∀ x ∈ subOf p, ∀ y ∈ subOf p,
            directionalDerivative f p.2.2 x = directionalDerivative f p.2.2 y) ?_ ?_
      · intro f _
        have hbad := hno f
        unfold IsDirectionalAffineDisperser at hbad
        push Not at hbad
        obtain ⟨V, ⟨v₀, hv₀⟩, hVdim, hdir, hhV, hh0, hconst⟩ := hbad
        obtain ⟨W, hWV, hv₀W, hhW, hWdim⟩ :=
          exists_affineSubspace_le_finrank_eq_mem_direction hv₀ hhV hk1 hVdim
        let b := Module.finBasisOfFinrankEq (ZMod 2) W.direction hWdim
        let p : Param := (v₀, fun j => (b j).val, hdir)
        have hspan : Submodule.span (ZMod 2) (Set.range p.2.1) = W.direction := by
          have h1 : Set.range p.2.1 = W.direction.subtype '' Set.range b := by
            ext z; simp [p]
          rw [h1, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
        have hsub : subOf p = W := by
          ext x
          rw [AffineSubspace.mem_mk', hspan]
          exact ⟨fun hx => by
              have := AffineSubspace.vadd_mem_of_mem_direction hx hv₀W
              rwa [vsub_vadd] at this,
            fun hx => AffineSubspace.vsub_mem_direction hx hv₀W⟩
        refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, hh0⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx y hy =>
            hconst x (hWV (hsub ▸ hx)) y (hWV (hsub ▸ hy))⟩⟩
        · rw [hsub, hWdim]
        · rw [hsub]; exact hhW
      · intro p hp
        obtain ⟨_, hdim, hh, hh0⟩ := Finset.mem_filter.mp hp
        exact card_directionalDerivative_const_on_le ⟨p.1, AffineSubspace.self_mem_mk' _ _⟩
          hdim hh hh0
    have hGood_le : Good.card ≤ 2 ^ ((k + 2) * n) := by
      calc Good.card ≤ Fintype.card Param := Finset.card_le_univ Good
        _ = 2 ^ ((k + 2) * n) := by
          simp only [Param, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
          rw [← pow_mul, ← pow_add, ← pow_add]
          congr 1
          ring
    have hpow_le : 2 ^ (k - 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hlt : Good.card * (2 * 2 ^ (2 ^ n - 2 ^ (k - 1))) < 2 ^ 2 ^ n :=
      calc Good.card * (2 * 2 ^ (2 ^ n - 2 ^ (k - 1)))
          ≤ 2 ^ ((k + 2) * n) * (2 * 2 ^ (2 ^ n - 2 ^ (k - 1))) :=
            Nat.mul_le_mul_right _ hGood_le
        _ = 2 ^ ((k + 2) * n + 1 + (2 ^ n - 2 ^ (k - 1))) := by
            rw [pow_add, pow_add, pow_one]; ring
        _ < 2 ^ 2 ^ n := Nat.pow_lt_pow_right (by norm_num) (by omega)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hcard
    omega
  · refine ⟨fun _ => 0, fun V _ hdim => ?_⟩
    have hle : Module.finrank (ZMod 2) V.direction ≤ n := by
      simpa only [Module.finrank_fin_fun] using Submodule.finrank_le V.direction
    omega

/-- Explicit `O(log n)` dimension parameter guaranteeing existence of a `kLog n`-directional
affine disperser on `n` bits for every `n ≥ 1`. -/
def kLog (n : ℕ) : ℕ :=
  Nat.log 2 ((2 * Nat.log 2 n + 10) * n) + 2

/-- Upper bound `kLog n ≤ 2 * Nat.log 2 n + 6` for every `n ≥ 1`. -/
theorem kLog_le (n : ℕ) (hn : 1 ≤ n) : kLog n ≤ 2 * Nat.log 2 n + 6 := by
  have hlin : ∀ L : ℕ, 2 * L + 10 < 2 ^ (L + 4) := by
    intro L
    induction L with
    | zero => norm_num
    | succ L ih =>
      rw [show L + 1 + 4 = (L + 4) + 1 by omega, pow_succ]
      omega
  have hn_lt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hprod : (2 * Nat.log 2 n + 10) * n < 2 ^ (2 * Nat.log 2 n + 5) := by
    calc (2 * Nat.log 2 n + 10) * n
        < 2 ^ (Nat.log 2 n + 4) * 2 ^ (Nat.log 2 n + 1) :=
          Nat.mul_lt_mul_of_lt_of_lt (hlin (Nat.log 2 n)) hn_lt
      _ = 2 ^ (2 * Nat.log 2 n + 5) := by rw [← pow_add]; congr 1; omega
  have hlog : Nat.log 2 ((2 * Nat.log 2 n + 10) * n) < 2 * Nat.log 2 n + 5 :=
    Nat.log_lt_of_lt_pow (by positivity) hprod
  unfold kLog
  omega

scoped grind_pattern kLog_le => kLog n

/-- The explicit parameter `kLog n` satisfies the counting threshold for every `n ≥ 1`. -/
theorem pow_gt_of_kLog (n : ℕ) (hn : 1 ≤ n) : (kLog n + 2) * n + 1 < 2 ^ (kLog n - 1) := by
  have hle : kLog n ≤ 2 * Nat.log 2 n + 6 := kLog_le n hn
  have hmul : (kLog n + 2) * n + 1 ≤ (2 * Nat.log 2 n + 10) * n := by
    have h1 : (kLog n + 2) * n ≤ (2 * Nat.log 2 n + 8) * n :=
      Nat.mul_le_mul_right n (by omega)
    nlinarith
  have hlt : (2 * Nat.log 2 n + 10) * n < 2 ^ (Nat.log 2 ((2 * Nat.log 2 n + 10) * n) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) _
  have hexp : kLog n - 1 = Nat.log 2 ((2 * Nat.log 2 n + 10) * n) + 1 := by
    unfold kLog; omega
  rw [hexp]
  exact lt_of_le_of_lt hmul hlt

/-- For all `n ≥ 64`, `2 * kLog n < n` (so `kLog n < n / 2` and `(3 / 2) * n - kLog n > n`). -/
theorem kLog_lt_half (n : ℕ) (hn : 64 ≤ n) : 2 * kLog n < n := by
  have hlog6 : 6 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hbase : ∀ L : ℕ, 6 ≤ L → 4 * L + 12 < 2 ^ L := by
    intro L hL
    induction L with
    | zero => omega
    | succ L ih =>
      by_cases h6 : 6 ≤ L
      · have := ih h6
        rw [pow_succ]
        omega
      · have : L = 5 := by omega
        subst this
        norm_num
  have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hle : kLog n ≤ 2 * Nat.log 2 n + 6 := kLog_le n (by omega)
  have := hbase (Nat.log 2 n) hlog6
  omega

scoped grind_pattern kLog_lt_half => kLog n

/-- Unconditional existence of an `O(log n)`-directional affine disperser over `ZMod 2` for every
`n ≥ 1`. -/
theorem exists_isDirectionalAffineDisperser_log (n : ℕ) (hn : 1 ≤ n) :
    ∃ f : (Fin n → ZMod 2) → ZMod 2, IsDirectionalAffineDisperser f (kLog n) :=
  exists_isDirectionalAffineDisperser_of_pow_gt (pow_gt_of_kLog n hn)

/-- Unconditional existence of an `O(log n)`-directional affine disperser as a Boolean function for
every `n ≥ 1`. -/
theorem exists_isBoolDirectionalAffineDisperser_log (n : ℕ) (hn : 1 ≤ n) :
    ∃ f : (Fin n → Bool) → Bool, IsBoolDirectionalAffineDisperser f (kLog n) := by
  obtain ⟨f, hf⟩ := exists_isDirectionalAffineDisperser_log n hn
  exact ⟨zmod2FnToBool f, by simpa only [IsBoolDirectionalAffineDisperser,
    boolFnToZMod2_zmod2FnToBool] using hf⟩

end CountingExistence

/-! ### Two-point-preserving `𝔽₂`-quadratic affine restrictions -/

section QuadraticRestriction

/-- **Single-step two-point quadratic linearization** (4-case core of Lemma 3.4, p. 6 of
[BraulovChukhinKulikovLevitskiiLevtsovMihajlinSmal2026]): for any two affine scalar functions
`x ↦ L_A x + c_A` and `x ↦ L_B x + c_B` over `𝔽₂` and any two points `a, b : Fin n → ZMod 2`,
there exists a single affine equation `φ x = γ` satisfied by both `a` and `b` on which the product
`(L_A x + c_A) * (L_B x + c_B)` coincides with an affine function `L x + c`. -/
theorem exists_affineHyperplane_mem_pair_mul_eq_affine {n : ℕ}
    (L_A L_B : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) (c_A c_B : ZMod 2) (a b : Fin n → ZMod 2) :
    ∃ (φ L : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) (γ c : ZMod 2),
      a ∈ affineEqSubspace φ γ ∧ b ∈ affineEqSubspace φ γ ∧
      ∀ x ∈ affineEqSubspace φ γ, (L_A x + c_A) * (L_B x + c_B) = L x + c := by
  let A : (Fin n → ZMod 2) → ZMod 2 := fun x => L_A x + c_A
  let B : (Fin n → ZMod 2) → ZMod 2 := fun x => L_B x + c_B
  by_cases hA : A a = A b
  · refine ⟨L_A, A a • L_B, L_A a, A a * c_B, rfl, add_right_cancel hA.symm, fun x hx => ?_⟩
    rw [mem_affineEqSubspace] at hx
    simp only [hx, LinearMap.smul_apply, smul_eq_mul, A]
    ring
  · by_cases hB : B a = B b
    · refine ⟨L_B, B a • L_A, L_B a, B a * c_A, rfl, add_right_cancel hB.symm, fun x hx => ?_⟩
      rw [mem_affineEqSubspace] at hx
      simp only [hx, LinearMap.smul_apply, smul_eq_mul, B]
      ring
    · by_cases hAB : A a = B a ∧ A b = B b
      · have hiff : ∀ u v c₁ c₂ : ZMod 2, u + c₁ = v + c₂ ↔ u + v = c₁ + c₂ := by decide
        have hmul : ∀ u v c₁ c₂ : ZMod 2, u + v = c₁ + c₂ → (u + c₁) * (v + c₂) = u + c₁ := by
          decide
        refine ⟨L_A + L_B, L_A, c_A + c_B, c_A,
          (hiff _ _ _ _).mp hAB.1, (hiff _ _ _ _).mp hAB.2, fun x hx => hmul _ _ _ _ hx⟩
      · have hsum1 : A a + B a = 1 ∧ A b + B b = 1 := by
          have hcase : ∀ p q r s : ZMod 2,
              p ≠ q → r ≠ s → ¬ (p = r ∧ q = s) → p + r = 1 ∧ q + s = 1 := by decide
          exact hcase (A a) (A b) (B a) (B b) hA hB hAB
        have hiff : ∀ u v c₁ c₂ : ZMod 2,
            (u + c₁) + (v + c₂) = 1 ↔ u + v = 1 + c₁ + c₂ := by decide
        have hmul : ∀ u v c₁ c₂ : ZMod 2,
            u + v = 1 + c₁ + c₂ → (u + c₁) * (v + c₂) = 0 := by decide
        refine ⟨L_A + L_B, 0, 1 + c_A + c_B, 0,
          (hiff _ _ _ _).mp hsum1.1, (hiff _ _ _ _).mp hsum1.2, fun x hx => ?_⟩
        rw [LinearMap.zero_apply, add_zero]
        exact hmul _ _ _ _ hx

/-- **Standard single-step quadratic elimination** ([BoyarPeralta2008]; Lemma 3.1 core, p. 5 of
[BraulovChukhinKulikovLevitskiiLevtsovMihajlinSmal2026]): on any nonempty affine subspace `V`,
intersecting with a single affine equation `φ x = γ` (reducing dimension by at most `1`) turns the
product `(L_A x + c_A) * (L_B x + c_B)` into an affine function on `V ⊓ affineEqSubspace φ γ`. -/
theorem exists_affineHyperplane_mul_eq_affine {n : ℕ}
    (V : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) (hVne : (V : Set (Fin n → ZMod 2)).Nonempty)
    (L_A L_B : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) (c_A c_B : ZMod 2) :
    ∃ (φ L : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) (γ c : ZMod 2),
      ((V ⊓ affineEqSubspace φ γ : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) :
          Set (Fin n → ZMod 2)).Nonempty ∧
      Module.finrank (ZMod 2) V.direction ≤
        Module.finrank (ZMod 2) (V ⊓ affineEqSubspace φ γ).direction + 1 ∧
      ∀ x ∈ V ⊓ affineEqSubspace φ γ, (L_A x + c_A) * (L_B x + c_B) = L x + c := by
  by_cases h0 : ∃ v₀ ∈ V, L_A v₀ + c_A = 0
  · obtain ⟨v₀, hv₀, hv₀A⟩ := h0
    have hL : L_A v₀ = c_A := by
      have := congrArg (· + c_A) hv₀A
      simpa only [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] using this
    refine ⟨L_A, 0, c_A, 0, ⟨v₀, hv₀, hL⟩,
      finrank_direction_inf_affineEqSubspace_ge V L_A c_A hv₀ hL, fun x hx => ?_⟩
    have hxA : L_A x = c_A := hx.2
    rw [hxA, CharTwo.add_self_eq_zero, zero_mul, LinearMap.zero_apply, add_zero]
  · push Not at h0
    obtain ⟨v₀, hv₀⟩ := hVne
    refine ⟨0, L_B, 0, c_B, ⟨v₀, hv₀, rfl⟩,
      finrank_direction_inf_affineEqSubspace_ge V 0 0 hv₀ rfl, fun x hx => ?_⟩
    have hx1 : L_A x + c_A = 1 := by
      have hne := h0 x hx.1
      have h2 : ∀ u : ZMod 2, u ≠ 0 → u = 1 := by decide
      exact h2 _ hne
    rw [hx1, one_mul]

/-- Abstract forward-induction two-point quadratic elimination: if `g 0, ..., g (s - 1)` is a
sequence of functions on `𝔽₂ⁿ` such that on any affine subspace where all earlier `g j` (`j < i`)
are affine, `g i` agrees with a product of two affine functions, then for any
`a, b : Fin n → ZMod 2` there exists an affine subspace `V` containing both `a` and `b` of
dimension at least `n - s` on which every `g i` is affine. -/
theorem exists_affineSubspace_mem_pair_of_quadSteps {n s : ℕ}
    (g : Fin s → (Fin n → ZMod 2) → ZMod 2)
    (hstep : ∀ (i : Fin s) (V : AffineSubspace (ZMod 2) (Fin n → ZMod 2)),
      (∀ j : Fin s, j < i → IsAffineScalarOn (g j) V) →
      ∃ A B : (Fin n → ZMod 2) → ZMod 2,
        IsAffineScalarOn A V ∧ IsAffineScalarOn B V ∧ ∀ x ∈ V, g i x = A x * B x)
    (a b : Fin n → ZMod 2) :
    ∃ V : AffineSubspace (ZMod 2) (Fin n → ZMod 2),
      a ∈ V ∧ b ∈ V ∧ n - s ≤ Module.finrank (ZMod 2) V.direction ∧
      ∀ i : Fin s, IsAffineScalarOn (g i) V := by
  have hpref : ∀ m ≤ s, ∃ V : AffineSubspace (ZMod 2) (Fin n → ZMod 2),
      a ∈ V ∧ b ∈ V ∧ n - m ≤ Module.finrank (ZMod 2) V.direction ∧
      ∀ j : Fin s, j.val < m → IsAffineScalarOn (g j) V := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨⊤, trivial, trivial, ?_, fun j hj => (Nat.not_lt_zero _ hj).elim⟩
      rw [AffineSubspace.direction_top, finrank_top, Module.finrank_fin_fun, Nat.sub_zero]
    | succ m ih =>
      intro hm
      obtain ⟨V, haV, hbV, hVdim, hVaff⟩ := ih (Nat.le_of_succ_le hm)
      let i : Fin s := ⟨m, hm⟩
      obtain ⟨A, B, ⟨L_A, c_A, hA⟩, ⟨L_B, c_B, hB⟩, hgi⟩ :=
        hstep i V fun j hj => hVaff j hj
      obtain ⟨φ, L, γ, c, haH, hbH, hmul⟩ :=
        exists_affineHyperplane_mem_pair_mul_eq_affine L_A L_B c_A c_B a b
      let H := affineEqSubspace φ γ
      have hdim_step : Module.finrank (ZMod 2) V.direction ≤
          Module.finrank (ZMod 2) (V ⊓ H).direction + 1 :=
        finrank_direction_inf_affineEqSubspace_ge V φ γ haV haH
      refine ⟨V ⊓ H, ⟨haV, haH⟩, ⟨hbV, hbH⟩, by omega, fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · exact (hVaff j hlt).mono inf_le_left
      · have hji : j = i := Fin.ext heq
        subst hji
        refine ⟨L, c, fun x hx => ?_⟩
        rw [hgi x hx.1, hA x hx.1, hB x hx.1, hmul x hx.2]
  obtain ⟨V, haV, hbV, hVdim, hVaff⟩ := hpref s le_rfl
  exact ⟨V, haV, hbV, hVdim, fun i => hVaff i i.isLt⟩

/-- A causal `s`-gate quadratic system over `𝔽₂` taking `n` inputs to `d` outputs: each gate
`i : Fin s` multiplies two affine combinations of the `n` inputs and strictly earlier gates
`j < i`, and each output `o : Fin d` is an affine combination of the inputs and all `s` gates. -/
structure CausalQuadraticSystem (n d s : ℕ) where
  /-- Constant bits for the left operands of the `s` multiplication gates. -/
  leftConst : Fin s → ZMod 2
  /-- Input linear weights for the left operands of the `s` multiplication gates. -/
  leftIn : Fin s → Fin n → ZMod 2
  /-- Earlier-gate weights for the left operands (`leftGate i j = 0` unless `j < i`). -/
  leftGate : Fin s → Fin s → ZMod 2
  /-- Constant bits for the right operands of the `s` multiplication gates. -/
  rightConst : Fin s → ZMod 2
  /-- Input linear weights for the right operands of the `s` multiplication gates. -/
  rightIn : Fin s → Fin n → ZMod 2
  /-- Earlier-gate weights for the right operands (`rightGate i j = 0` unless `j < i`). -/
  rightGate : Fin s → Fin s → ZMod 2
  /-- Left-operand causality: gate `i` depends only on strictly earlier gates `j < i`. -/
  leftCausal : ∀ i j : Fin s, i ≤ j → leftGate i j = 0
  /-- Right-operand causality: gate `i` depends only on strictly earlier gates `j < i`. -/
  rightCausal : ∀ i j : Fin s, i ≤ j → rightGate i j = 0
  /-- Constant bits for the `d` output wires. -/
  outConst : Fin d → ZMod 2
  /-- Input linear weights for the `d` output wires. -/
  outIn : Fin d → Fin n → ZMod 2
  /-- Gate weights for the `d` output wires. -/
  outGate : Fin d → Fin s → ZMod 2

namespace CausalQuadraticSystem

/-- Prefix evaluation of the first `m` gates of a `CausalQuadraticSystem`. -/
def evalGateAux {n d s : ℕ} (S : CausalQuadraticSystem n d s) (x : Fin n → ZMod 2) :
    (m : ℕ) → Fin m → ZMod 2
  | 0 => Fin.elim0
  | m + 1 =>
    let prev := S.evalGateAux x m
    Fin.snoc prev (if hm : m < s then
      let i : Fin s := ⟨m, hm⟩
      let lhs := S.leftConst i + dotProduct (S.leftIn i) x +
        ∑ j : Fin m, S.leftGate i ⟨j.val, lt_trans j.isLt hm⟩ * prev j
      let rhs := S.rightConst i + dotProduct (S.rightIn i) x +
        ∑ j : Fin m, S.rightGate i ⟨j.val, lt_trans j.isLt hm⟩ * prev j
      lhs * rhs
    else 0)

/-- Prefix consistency of `evalGateAux`: extending the gate prefix leaves earlier gate values
unchanged. -/
theorem evalGateAux_castLE {n d s : ℕ} (S : CausalQuadraticSystem n d s)
    (x : Fin n → ZMod 2) {m m' : ℕ} (hm : m ≤ m') (j : Fin m) :
    S.evalGateAux x m' (Fin.castLE hm j) = S.evalGateAux x m j := by
  induction m' with
  | zero =>
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst hm0
    exact j.elim0
  | succ m' ih =>
    rcases Nat.le_succ_iff_eq_or_le.mp hm with rfl | hle
    · rfl
    · have hcast : Fin.castLE hm j = (Fin.castLE hle j).castSucc := rfl
      rw [hcast, evalGateAux, Fin.snoc_castSucc, ih hle]

/-- Value computed by multiplication gate `i : Fin s` on input `x`. -/
def evalGate {n d s : ℕ} (S : CausalQuadraticSystem n d s)
    (x : Fin n → ZMod 2) (i : Fin s) : ZMod 2 :=
  S.evalGateAux x s i

/-- Value of each multiplication gate `i : Fin s` as the product of its two affine operands. -/
theorem evalGate_eq {n d s : ℕ} (S : CausalQuadraticSystem n d s)
    (x : Fin n → ZMod 2) (i : Fin s) :
    S.evalGate x i =
      (S.leftConst i + dotProduct (S.leftIn i) x +
          ∑ j : Fin s, S.leftGate i j * S.evalGate x j) *
      (S.rightConst i + dotProduct (S.rightIn i) x +
          ∑ j : Fin s, S.rightGate i j * S.evalGate x j) := by
  have hcast : Fin.castLE (Nat.succ_le_of_lt i.isLt) (Fin.last i.val) = i :=
    Fin.ext (by simp only [Fin.val_castLE, Fin.val_last])
  have hprefix : S.evalGate x i = S.evalGateAux x (i.val + 1) (Fin.last i.val) := by
    simpa only [evalGate, hcast] using
      S.evalGateAux_castLE x (Nat.succ_le_of_lt i.isLt) (Fin.last i.val)
  rw [hprefix, evalGateAux, Fin.snoc_last]
  simp only [i.isLt, ↓reduceDIte]
  have hsum_eq : ∀ (w : Fin s → ZMod 2), (∀ j : Fin s, i ≤ j → w j = 0) →
      ∑ j : Fin i.val, w ⟨j.val, lt_trans j.isLt i.isLt⟩ * S.evalGateAux x i.val j =
        ∑ j : Fin s, w j * S.evalGate x j := by
    intro w hw
    have hle : i.val ≤ s := le_of_lt i.isLt
    have hterms : ∀ j : Fin i.val,
        w ⟨j.val, lt_trans j.isLt i.isLt⟩ * S.evalGateAux x i.val j =
          w (Fin.castLE hle j) * S.evalGate x (Fin.castLE hle j) := fun j => by
      rw [evalGate, S.evalGateAux_castLE x hle j]
      rfl
    simp_rw [hterms]
    rw [← Finset.sum_image (f := fun j : Fin s => w j * S.evalGate x j)
      (fun _ _ _ _ h => Fin.castLE_injective hle h)]
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    have hij : i ≤ j := by
      by_contra hlt
      exact hj (Finset.mem_image.mpr ⟨⟨j.val, not_le.mp hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    rw [hw j hij, zero_mul]
  rw [hsum_eq (S.leftGate i) (S.leftCausal i), hsum_eq (S.rightGate i) (S.rightCausal i)]

/-- Vector-valued output map `(Fin n → ZMod 2) → (Fin d → ZMod 2)` computed by `S`. -/
def eval {n d s : ℕ} (S : CausalQuadraticSystem n d s)
    (x : Fin n → ZMod 2) (o : Fin d) : ZMod 2 :=
  S.outConst o + dotProduct (S.outIn o) x + ∑ j : Fin s, S.outGate o j * S.evalGate x j

/-- Unfolding equation for `CausalQuadraticSystem.eval`. -/
theorem eval_apply {n d s : ℕ} (S : CausalQuadraticSystem n d s)
    (x : Fin n → ZMod 2) (o : Fin d) :
    S.eval x o =
      S.outConst o + dotProduct (S.outIn o) x + ∑ j : Fin s, S.outGate o j * S.evalGate x j :=
  rfl

/-- If every multiplication gate of `S` is affine on `V`, then `S.eval` is affine on `V`. -/
theorem isAffineOn_eval_of_forall_evalGate {n d s : ℕ} (S : CausalQuadraticSystem n d s)
    {V : AffineSubspace (ZMod 2) (Fin n → ZMod 2)}
    (hg : ∀ j : Fin s, IsAffineScalarOn (fun x => S.evalGate x j) V) :
    IsAffineOn S.eval V := by
  rw [isAffineOn_iff_forall_coord]
  intro o
  have h1 :=
    (IsAffineScalarOn.const (S.outConst o) V).add (IsAffineScalarOn.dotProduct (S.outIn o) V)
  have h2 := IsAffineScalarOn.sum Finset.univ (fun j x => S.outGate o j * S.evalGate x j)
    fun j _ => (hg j).smul (S.outGate o j)
  exact h1.add h2

end CausalQuadraticSystem

attribute [scoped grind =] CausalQuadraticSystem.eval_apply

/-- **Two-point-preserving quadratic elimination** (Lemma 3.4, p. 6 of
[BraulovChukhinKulikovLevitskiiLevtsovMihajlinSmal2026]): for any causal `s`-gate quadratic system
`S` on `n` inputs, any `1 ≤ k` with `k + s ≤ n`, and any pair of points `a, b : Fin n → ZMod 2`,
there exists a `k`-dimensional affine subspace `V` containing both `a` and `b` on which `S.eval` is
affine. -/
theorem exists_affineSubspace_mem_pair_of_mulSteps {n d s k : ℕ}
    (S : CausalQuadraticSystem n d s) (hk : 1 ≤ k) (hks : k + s ≤ n) (a b : Fin n → ZMod 2) :
    ∃ V : AffineSubspace (ZMod 2) (Fin n → ZMod 2),
      a ∈ V ∧ b ∈ V ∧ Module.finrank (ZMod 2) V.direction = k ∧ IsAffineOn S.eval V := by
  have hstep : ∀ (i : Fin s) (V : AffineSubspace (ZMod 2) (Fin n → ZMod 2)),
      (∀ j : Fin s, j < i → IsAffineScalarOn (fun x => S.evalGate x j) V) →
      ∃ A B : (Fin n → ZMod 2) → ZMod 2,
        IsAffineScalarOn A V ∧ IsAffineScalarOn B V ∧ ∀ x ∈ V, S.evalGate x i = A x * B x := by
    intro i V hprev
    let A : (Fin n → ZMod 2) → ZMod 2 := fun x =>
      S.leftConst i + dotProduct (S.leftIn i) x +
        ∑ j : Fin s, S.leftGate i j * S.evalGate x j
    let B : (Fin n → ZMod 2) → ZMod 2 := fun x =>
      S.rightConst i + dotProduct (S.rightIn i) x +
        ∑ j : Fin s, S.rightGate i j * S.evalGate x j
    have hterm : ∀ (w : Fin s → ZMod 2), (∀ j, i ≤ j → w j = 0) →
        IsAffineScalarOn (fun x => ∑ j : Fin s, w j * S.evalGate x j) V := by
      intro w hw
      refine IsAffineScalarOn.sum Finset.univ (fun j x => w j * S.evalGate x j) fun j _ => ?_
      by_cases hji : j < i
      · exact (hprev j hji).smul (w j)
      · have hwj : w j = 0 := hw j (not_lt.mp hji)
        simpa only [hwj, zero_mul] using IsAffineScalarOn.const 0 V
    have hA : IsAffineScalarOn A V :=
      ((IsAffineScalarOn.const (S.leftConst i) V).add
        (IsAffineScalarOn.dotProduct (S.leftIn i) V)).add
        (hterm (S.leftGate i) (S.leftCausal i))
    have hB : IsAffineScalarOn B V :=
      ((IsAffineScalarOn.const (S.rightConst i) V).add
        (IsAffineScalarOn.dotProduct (S.rightIn i) V)).add
        (hterm (S.rightGate i) (S.rightCausal i))
    exact ⟨A, B, hA, hB, fun x _ => S.evalGate_eq x i⟩
  obtain ⟨V₀, haV₀, hbV₀, hV₀dim, hV₀gates⟩ :=
    exists_affineSubspace_mem_pair_of_quadSteps (fun i x => S.evalGate x i) hstep a b
  obtain ⟨V, hVV₀, haV, hbV, hVdim⟩ :=
    exists_affineSubspace_le_finrank_eq_mem_pair haV₀ hbV₀ hk (by omega)
  exact ⟨V, haV, hbV, hVdim,
    (S.isAffineOn_eval_of_forall_evalGate hV₀gates).mono hVV₀⟩

/-- **Standard quadratic affine restriction** ([BoyarPeralta2008]; Lemma 3.1, p. 5 of
[BraulovChukhinKulikovLevitskiiLevtsovMihajlinSmal2026]): for any causal `s`-gate quadratic system
`S` on `n` inputs with `s ≤ n`, there exists a nonempty `(n - s)`-dimensional affine subspace on
which `S.eval` is affine. -/
theorem exists_affineSubspace_of_mulSteps {n d s : ℕ}
    (S : CausalQuadraticSystem n d s) (hs : s ≤ n) :
    ∃ V : AffineSubspace (ZMod 2) (Fin n → ZMod 2),
      (V : Set (Fin n → ZMod 2)).Nonempty ∧
      Module.finrank (ZMod 2) V.direction = n - s ∧ IsAffineOn S.eval V := by
  by_cases hsn : s < n
  · obtain ⟨V, haV, _, hVdim, hVaff⟩ :=
      exists_affineSubspace_mem_pair_of_mulSteps S (k := n - s) (by omega) (by omega) 0 0
    exact ⟨V, ⟨0, haV⟩, hVdim, hVaff⟩
  · have hEq : s = n := by omega
    subst hEq
    refine ⟨AffineSubspace.mk' 0 ⊥, ⟨0, AffineSubspace.self_mem_mk' 0 ⊥⟩, ?_, ?_⟩
    · rw [AffineSubspace.direction_mk', finrank_bot, Nat.sub_self]
    · refine ⟨0, S.eval 0, fun x hx => ?_⟩
      rw [AffineSubspace.mem_mk', vsub_eq_sub, sub_zero, Submodule.mem_bot] at hx
      simp only [hx, LinearMap.zero_apply, zero_add]

/-- **Pigeonhole bottleneck for decomposed directional affine dispersers** (algebraic core of
Section 3.1, Theorem 1.1, pp. 6–7 of [BraulovChukhinKulikovLevitskiiLevtsovMihajlinSmal2026]): if
`f` is a `k`-directional affine disperser (`1 ≤ k`) decomposed as `f x = c x + g (T x)` where the
combined `(m + 1)`-output map `(T, c)` is computed by a causal `s`-gate quadratic system with
`k + s ≤ n`, then `n ≤ m`. -/
theorem le_of_isDirectionalAffineDisperser_decomp {n m s k : ℕ}
    {f c : (Fin n → ZMod 2) → ZMod 2} {T : (Fin n → ZMod 2) → (Fin m → ZMod 2)}
    {g : (Fin m → ZMod 2) → ZMod 2}
    (hf : IsDirectionalAffineDisperser f k) (hk : 1 ≤ k) (hks : k + s ≤ n)
    (hdecomp : ∀ x, f x = c x + g (T x))
    (S : CausalQuadraticSystem n (m + 1) s)
    (hT : ∀ x (j : Fin m), S.eval x j.castSucc = T x j)
    (hc : ∀ x, S.eval x (Fin.last m) = c x) :
    n ≤ m := by
  by_contra hmn
  have hcard : Fintype.card (Fin m → ZMod 2) < Fintype.card (Fin n → ZMod 2) := by
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  obtain ⟨a, b, hab_ne, hTab⟩ := Fintype.exists_ne_map_eq_of_card_lt T hcard
  obtain ⟨V, haV, hbV, hVdim, hVaff⟩ :=
    exists_affineSubspace_mem_pair_of_mulSteps S hk hks a b
  have hTaff : IsAffineOn T V := by
    rw [isAffineOn_iff_forall_coord]
    intro j
    have hj := (isAffineOn_iff_forall_coord S.eval V).mp hVaff j.castSucc
    simpa only [hT] using hj
  have hcaff : IsAffineScalarOn c V := by
    have hlast := (isAffineOn_iff_forall_coord S.eval V).mp hVaff (Fin.last m)
    simpa only [hc] using hlast
  let h := a + b
  have hhV : h ∈ V.direction := add_mem_direction_of_mem haV hbV
  have hh0 : h ≠ 0 := fun h0 => hab_ne <| by
    have h1 := congrArg (· + b) h0
    simpa only [h, vec_add_cancel_right, zero_add] using h1
  obtain ⟨x, hx, y, hy, hne⟩ := hf V ⟨a, haV⟩ (le_of_eq hVdim.symm) h hhV hh0
  have hDf : ∀ z ∈ V, directionalDerivative f h z = directionalDerivative c h z := fun z hz => by
    have hTz : T (z + h) = T z := hTaff.apply_add_eq_of_eq haV hbV hz hTab
    simp only [directionalDerivative, hdecomp, hTz]
    have h0 := CharTwo.add_self_eq_zero (g (T z))
    calc c z + g (T z) + (c (z + h) + g (T z)) = c z + c (z + h) + (g (T z) + g (T z)) := by ring
      _ = c z + c (z + h) := by rw [h0, add_zero]
  rw [hDf x hx, hDf y hy] at hne
  exact hne (hcaff.directionalDerivative_eq hhV hx hy)

end QuadraticRestriction

end Cslib.AffineDisperser
