/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Dimension
public import CslibFrontier.Foundations.Data.BitString.Weight
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Ring

/-!
# Low-degree agreement with multiplicative bit characters

Smolensky's counting argument [Smolensky1987] extends from `±1` parity characters (`BitString.chi`)
to multiplicative characters `phaseChar ω S x = ∏ i ∈ S, ω ^ (x i).toNat` for any `ω ≠ 0, 1` in a
field `F`: in characteristic `q`, a primitive `p`-th root of unity (`p ≠ q`) satisfies both
`ω ≠ 0` and `ω ≠ 1`.

On the cube, `ω ^ b.toNat = 1 + (ω - 1) · bitVal F b`, so `phaseChar ω S` is a combination of the
monomials of subsets of `S` (`phaseChar_eq_sum_monomial`, `phaseChar_mem_lowDegree`), every
monomial expands into `phaseChar` functions, and `phaseChar ω⁻¹ S` inverts `phaseChar ω S`
(`phaseChar_mul_phaseChar_inv`). Hence it suffices that every character agrees on `G` with a member
of a subspace `V` (`exists_agree_of_forall_phaseChar`), and then `#G ≤ finrank V`
(`card_le_finrank_of_forall_exists_agree`). If a function `Q` of degree at most `D` agrees with
`phaseChar ω univ` (`ω ^ weight x`) on `G`, every function on `G` agrees with one of degree at most
`|ι| / 2 + D` (`exists_agree_of_phaseChar`), bounding `#G` by the dimension bound
`card_le_of_forall_exists_agree` (`card_agree_phaseCharOn_univ_le`, `card_agree_phaseChar_le`).

## Main definitions

* `Cslib.BitString.phaseChar`: the multiplicative character `∏ i ∈ S, ω ^ (x i).toNat`.

## Main results

* `Cslib.BitString.card_le_finrank_of_forall_exists_agree`: a set on which every function agrees
  with a member of `V` has size at most `finrank V`.
* `Cslib.BitString.card_le_of_forall_exists_agree`: a set on which every function agrees with a
  degree-`H` function has size at most the number of sets of at most `H` coordinates.
* `Cslib.BitString.exists_agree_of_forall_phaseChar`: if every character agrees on `G` with a
  member of `V`, so does every function.
* `Cslib.BitString.exists_agree_of_phaseChar`: if `Q` of degree `D` agrees with `phaseChar ω univ`
  on `G` (`ω ≠ 0, 1`), every function on `G` agrees with one of degree at most `|ι| / 2 + D`.
* `Cslib.BitString.card_agree_phaseCharOn_univ_le`, `Cslib.BitString.card_agree_phaseChar_le`:
  a low-degree function agrees with `x ↦ ω ^ weight x` on at most `#{S | #S ≤ n / 2 + D}` inputs.

## References

* [R. Smolensky, *Algebraic methods in the theory of lower bounds for Boolean circuit
  complexity*][Smolensky1987]
-/

public section

namespace Cslib.BitString

open Finset

/-! ### Multiplicative characters `phaseChar` -/

section CommRing

variable {R : Type*} [CommRing R] {ι : Type*}

/-- The multiplicative character of a set `S` of coordinates with base `ω : R`: the product of
`ω ^ (x i).toNat` over `i ∈ S`. At `ω = -1` this is `BitString.chi`. -/
@[expose] def phaseChar (ω : R) (S : Finset ι) (x : ι → Bool) : R :=
  ∏ i ∈ S, ω ^ (x i).toNat

/-- Evaluating `phaseChar ω S` at `x`. -/
theorem phaseChar_apply (ω : R) (S : Finset ι) (x : ι → Bool) :
    phaseChar ω S x = ∏ i ∈ S, ω ^ (x i).toNat :=
  rfl

/-- The multiplicative character of the empty set is `1`. -/
@[simp] theorem phaseChar_empty (ω : R) (x : ι → Bool) : phaseChar ω (∅ : Finset ι) x = 1 :=
  prod_empty

/-- Multiplicative characters multiply across disjoint coordinate sets. -/
theorem phaseChar_union [DecidableEq ι] (ω : R) {S T : Finset ι} (hST : Disjoint S T)
    (x : ι → Bool) : phaseChar ω (S ∪ T) x = phaseChar ω S x * phaseChar ω T x :=
  prod_union hST

/-- On all coordinates of a finite cube, `phaseChar ω univ x` equals `ω ^ weight x`. -/
theorem phaseChar_univ_eq_pow_weight [Fintype ι] (ω : R) (x : ι → Bool) :
    phaseChar ω univ x = ω ^ weight x := by
  simp only [phaseChar, prod_pow_eq_pow_sum, weight_eq_sum_toNat]

/-- Each coordinate factor `ω ^ b.toNat` is affine-linear in `bitVal R b`. -/
private theorem pow_toNat_eq_one_add_mul_bitVal (ω : R) (b : Bool) :
    ω ^ b.toNat = 1 + (ω - 1) * bitVal R b := by
  cases b <;> simp [bitVal]

/-- Expanding each coordinate factor `1 + (ω - 1) · bitVal R b`, the multiplicative character of
`S` is a combination of the monomials of the subsets of `S`. -/
theorem phaseChar_eq_sum_monomial (ω : R) (S : Finset ι) :
    phaseChar ω S = ∑ T ∈ S.powerset, (ω - 1) ^ #T • monomial R T := by
  funext x
  simp only [phaseChar, pow_toNat_eq_one_add_mul_bitVal, prod_one_add, prod_mul_distrib,
    prod_const, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, monomial]

/-- The multiplicative character of `S` lies in the span of the monomials of the subsets of `S`. -/
theorem phaseChar_mem_span_monomial (ω : R) (S : Finset ι) :
    phaseChar ω S ∈ Submodule.span R (monomial R '' {T | T ⊆ S}) := by
  rw [phaseChar_eq_sum_monomial]
  exact Submodule.sum_mem _ fun T hT =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨T, mem_powerset.1 hT, rfl⟩)

/-- The multiplicative character of `S` has degree at most `#S`. -/
theorem phaseChar_mem_lowDegree (ω : R) (S : Finset ι) :
    phaseChar ω S ∈ lowDegree R ι #S :=
  Submodule.span_mono (Set.image_mono fun _ => card_le_card) (phaseChar_mem_span_monomial ω S)

end CommRing

/-! ### Dimension and agreement bounds over a field -/

section Field

variable {F : Type*} [Field F] {ι : Type*}

/-- When `ω ≠ 1`, every monomial expands as a linear combination of `phaseChar ω T` over subsets
`T`. -/
private theorem monomial_mem_span_phaseChar {ω : F} (hω1 : ω ≠ 1) (S : Finset ι) :
    monomial F S ∈ Submodule.span F (Set.range (phaseChar ω (ι := ι))) := by
  classical
  have hfun : monomial F S = ∑ T ∈ S.powerset,
      ((ω - 1)⁻¹ ^ #S * (-1 : F) ^ #(S \ T)) • phaseChar ω T := funext fun x => by
    simp only [monomial, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, phaseChar]
    have hsplit : ∏ i ∈ S, bitVal F (x i) =
        ∏ i ∈ S, ((ω - 1)⁻¹ * (ω ^ (x i).toNat + (-1 : F))) :=
      prod_congr rfl fun i _ => by
        cases x i <;> simp [bitVal, ← sub_eq_add_neg, inv_mul_cancel₀ (sub_ne_zero.2 hω1)]
    rw [hsplit, prod_mul_distrib, prod_const, prod_add, mul_sum]
    exact sum_congr rfl fun T _ => by rw [prod_const]; ring
  exact hfun ▸ Submodule.sum_mem _ fun T _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨T, rfl⟩)

/-- For `ω ≠ 0`, the character with base `ω⁻¹` inverts the character with base `ω`. -/
theorem phaseChar_mul_phaseChar_inv {ω : F} (hω0 : ω ≠ 0) (S : Finset ι) (x : ι → Bool) :
    phaseChar ω S x * phaseChar ω⁻¹ S x = 1 := by
  rw [phaseChar, phaseChar, ← prod_mul_distrib]
  exact prod_eq_one fun i _ => by rw [← mul_pow, mul_inv_cancel₀ hω0, one_pow]

section Finite

variable [Finite ι]

/-- If every function agrees on `G` with a member of a subspace `V`, then `G` has at most
`finrank V` points: restricting `V` to `G` is onto. -/
theorem card_le_finrank_of_forall_exists_agree (V : Submodule F ((ι → Bool) → F))
    (G : Finset (ι → Bool)) (hG : ∀ f : (ι → Bool) → F, ∃ p ∈ V, ∀ x ∈ G, p x = f x) :
    #G ≤ Module.finrank F V := by
  classical
  let restrict : V →ₗ[F] (G → F) :=
    { toFun p x := p.val x.val, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have hsurj : Function.Surjective restrict := fun g => by
    obtain ⟨p, hp, hpx⟩ := hG fun x => if hx : x ∈ G then g ⟨x, hx⟩ else 0
    exact ⟨⟨p, hp⟩, funext fun x => (hpx x.val x.property).trans (dite_eq_left x.property)⟩
  have h := LinearMap.finrank_range_le restrict
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe] at h
  exact h

/-- If every multiplicative character `phaseChar ω S` (`ω ≠ 1`) agrees on `G` with a member of a
subspace `V`, then so does every function: the characters span all functions. -/
theorem exists_agree_of_forall_phaseChar {ω : F} (hω1 : ω ≠ 1)
    {V : Submodule F ((ι → Bool) → F)} {G : Finset (ι → Bool)}
    (hV : ∀ S, ∃ p ∈ V, ∀ x ∈ G, p x = phaseChar ω S x) (f : (ι → Bool) → F) :
    ∃ p ∈ V, ∀ x ∈ G, p x = f x := by
  have := Fintype.ofFinite ι
  have hf : f ∈ Submodule.span F (Set.range (phaseChar ω (ι := ι))) := by
    refine (Submodule.span_le.2 ?_ : lowDegree F ι (Fintype.card ι) ≤ _) (mem_lowDegree_self f)
    rintro _ ⟨S, _, rfl⟩
    exact monomial_mem_span_phaseChar hω1 S
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨S, rfl⟩ := hg
    exact hV S
  | zero => exact ⟨0, Submodule.zero_mem _, fun _ _ => rfl⟩
  | add f g _ _ hf hg =>
    obtain ⟨p, hp, hpx⟩ := hf
    obtain ⟨q, hq, hqx⟩ := hg
    exact ⟨p + q, Submodule.add_mem _ hp hq, fun x hx => by simp [hpx x hx, hqx x hx]⟩
  | smul c f _ hf =>
    obtain ⟨p, hp, hpx⟩ := hf
    exact ⟨c • p, Submodule.smul_mem _ c hp, fun x hx => by simp [hpx x hx]⟩

end Finite

variable [Fintype ι]

/-- If every function agrees on `G` with a function of degree at most `H`, then `G` has at most as
many points as there are sets of at most `H` coordinates. -/
theorem card_le_of_forall_exists_agree {H : ℕ} (G : Finset (ι → Bool))
    (hG : ∀ f : (ι → Bool) → F, ∃ p ∈ lowDegree F ι H, ∀ x ∈ G, p x = f x) :
    #G ≤ #{S : Finset ι | #S ≤ H} :=
  (card_le_finrank_of_forall_exists_agree _ G hG).trans (finrank_lowDegree_le H)

/-- If `Q` has degree at most `D` and agrees with `phaseChar ω univ` (`ω ≠ 0, 1`) on `G`, every
function agrees on `G` with a function of degree at most `|ι| / 2 + D`. -/
theorem exists_agree_of_phaseChar {ω : F} (hω0 : ω ≠ 0) (hω1 : ω ≠ 1) {D : ℕ}
    {Q : (ι → Bool) → F} (hQ : Q ∈ lowDegree F ι D) (G : Finset (ι → Bool))
    (hG : ∀ x ∈ G, Q x = phaseChar ω univ x) (f : (ι → Bool) → F) :
    ∃ p ∈ lowDegree F ι (Fintype.card ι / 2 + D), ∀ x ∈ G, p x = f x := by
  classical
  refine exists_agree_of_forall_phaseChar hω1 (fun S => ?_) f
  by_cases hS : #S ≤ Fintype.card ι / 2
  · exact ⟨phaseChar ω S, lowDegree_mono (by omega) (phaseChar_mem_lowDegree ω S), fun _ _ => rfl⟩
  -- otherwise multiply `Q` by the inverse character of the fewer than half coordinates outside `S`
  refine ⟨Q * phaseChar ω⁻¹ Sᶜ, lowDegree_mono ?_ (mul_mem_lowDegree hQ
    (phaseChar_mem_lowDegree _ _)), fun x hx => ?_⟩
  · rw [card_compl]
    omega
  · rw [Pi.mul_apply, hG x hx, ← union_compl S, phaseChar_union ω disjoint_compl_right, mul_assoc,
      phaseChar_mul_phaseChar_inv hω0, mul_one]

/-- A function of degree at most `D` agrees with `phaseChar ω univ` (`ω ≠ 0, 1`) on at most as many
inputs as there are sets of at most `|ι| / 2 + D` coordinates. -/
theorem card_agree_phaseCharOn_univ_le [DecidableEq ι] [DecidableEq F] {ω : F} (hω0 : ω ≠ 0)
    (hω1 : ω ≠ 1) {D : ℕ} {Q : (ι → Bool) → F} (hQ : Q ∈ lowDegree F ι D) :
    #{x : ι → Bool | Q x = phaseChar ω univ x} ≤ #{S : Finset ι | #S ≤ Fintype.card ι / 2 + D} :=
  card_le_of_forall_exists_agree _ (exists_agree_of_phaseChar hω0 hω1 hQ _ fun _ hx =>
    (mem_filter.1 hx).2)

/-- A function of degree at most `D` agrees with `x ↦ ω ^ weight x` (`ω ≠ 0, 1`) on at most as
many inputs as there are sets of at most `n / 2 + D` coordinates. -/
theorem card_agree_phaseChar_le [DecidableEq F] {ω : F} (hω0 : ω ≠ 0) (hω1 : ω ≠ 1)
    {n D : ℕ} {Q : BitString n → F} (hQ : Q ∈ lowDegree F (Fin n) D) :
    #{x : BitString n | Q x = ω ^ weight x} ≤ #{S : Finset (Fin n) | #S ≤ n / 2 + D} := by
  simpa only [← phaseChar_univ_eq_pow_weight, Fintype.card_fin] using
    card_agree_phaseCharOn_univ_le hω0 hω1 hQ

end Field

end Cslib.BitString
