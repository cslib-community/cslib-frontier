/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.GroupTheory.GowersQuasirandom.Basic
public import CslibFrontier.Foundations.GroupTheory.GowersQuasirandom.Mixing
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import CslibFrontier.Foundations.GroupTheory.SL2Basic
import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Frobenius Quasirandomness Bounds for `SL₂(F)`

This module proves Frobenius's (1896) universal minimal representation dimension lower bounds for
`SL₂(F)` across every finite field `F` of odd characteristic or characteristic `2`, pairs them with
the projective-line Steinberg ceiling `¬ IsQuasirandomGroup (|F| + 1) SL₂(F)`, and derives the
universal Nikolov–Pyber triple-product theorem for `SL₂(F)`.

## Main definitions

* `Cslib.GroupTheory.frobeniusSL2Bound`: Frobenius's exact minimal nontrivial representation
  dimension `q - 1` (characteristic `2`) or `(q - 1) / 2` (odd characteristic) for `SL₂(𝔽_q)`.

## Main results

* `Cslib.GroupTheory.isQuasirandomGroup_sl2_odd`: `SL₂(F)` is `((|F| - 1) / 2)`-quasirandom for
  every finite field `F` with `ringChar F ≠ 2`.
* `Cslib.GroupTheory.isQuasirandomGroup_sl2_charTwo`: `SL₂(F)` is `(|F| - 1)`-quasirandom for
  every finite field `F` with `ringChar F = 2`.
* `Cslib.GroupTheory.isQuasirandomGroup_sl2`: unified Frobenius theorem across all finite fields.
* `Cslib.GroupTheory.not_isQuasirandomGroup_card_succ_sl2`: projective-line Steinberg ceiling
  `¬ IsQuasirandomGroup (|F| + 1) SL₂(F)`.
* `Cslib.GroupTheory.nikolov_pyber_sl2_eq_univ`: triple-product coverage `A * B * C = univ` in
  `SL₂(F)` whenever `(q (q² - 1))³ ≤ frobeniusSL2Bound (ringChar F) q * #A * #B * #C`.

## Implementation notes

The core lower bound `card_squares_le_finrank_of_sl2_rep` decomposes any nontrivial representation
of `SL₂(F)` along the unipotent subgroup via finite-field additive characters (`fieldAddChar`) and
unipotent Fourier projectors (`unipotentFourierProj`), then conjugates a nontrivial joint
eigenvector by diagonal elements `diag2 a` to produce `#{a² | a : Fˣ}` linearly independent joint
eigenvectors. The upper bound `not_isQuasirandomGroup_card_succ_sl2` delegates directly to the
general permutation-action ceiling `IsQuasirandomGroup.le_card_sub_one_of_nontrivial_permRep` on
`ℙ¹(F)`.
-/

public section

namespace Cslib.GroupTheory

open Finset
open scoped BigOperators Pointwise

universe u

/-- Frobenius's exact minimal nontrivial representation dimension of `SL₂(F)`: `q - 1` in
characteristic `2` and `(q - 1) / 2` in odd characteristic. -/
@[expose] def frobeniusSL2Bound (charF q : ℕ) : ℕ :=
  if charF = 2 then q - 1 else (q - 1) / 2

/-! ### Unipotent Fourier Decomposition and Diagonal Orbit Lower Bound -/

section SL2Unipotent

open Matrix.SpecialLinearGroup (transvection diag2)

/-- Conjugation of an upper transvection by a diagonal matrix scales its parameter by `a⁻²`. -/
private theorem transvection_mul_diag2 {F : Type u} [Field F] (a : Fˣ) (b : F) :
    transvection zero_ne_one b * diag2 (a : F) a.ne_zero =
      diag2 (a : F) a.ne_zero * transvection zero_ne_one ((a⁻¹ : F) ^ 2 * b) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.transvection_coe, Matrix.SpecialLinearGroup.diag2_coe',
      Matrix.mul_apply, Fin.sum_univ_two, pow_two, mul_assoc]
  ring

/-- A representation of `SL₂(F)` trivial on all upper transvections is trivial on all of `SL₂(F)`.
-/
private theorem sl2_eq_trivial_of_transvection_trivial {F : Type u} [Field F]
    {K : Type} [Field K] {V : Type u} [AddCommGroup V] [Module K V]
    (ρ : Matrix.SpecialLinearGroup (Fin 2) F →* (V →ₗ[K] V))
    (hU : ∀ b : F, ρ (transvection zero_ne_one b) = LinearMap.id) :
    ∀ g : Matrix.SpecialLinearGroup (Fin 2) F, ρ g = LinearMap.id := by
  let w : Matrix.SpecialLinearGroup (Fin 2) F := ⟨!![0, (1 : F); -1, 0], by
    rw [Matrix.det_fin_two]
    change (0 : F) * 0 - 1 * (-1) = 1
    ring⟩
  have hL_conj : ∀ c : F, transvection one_ne_zero c =
      w * transvection zero_ne_one (-c) * w⁻¹ := fun c =>
    eq_mul_inv_of_mul_eq <| Subtype.ext <| by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [w, Matrix.SpecialLinearGroup.transvection_coe, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.single]
  intro g
  refine Matrix.SL2.transvection_induction (fun x => ρ x = LinearMap.id) (fun i j hij c => ?_)
    (fun A B hA hB => by
      rw [map_mul, hA, hB]
      rfl) g
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact hU c
  · rw [hL_conj c, map_mul, map_mul, hU (-c)]
    change ρ w * 1 * ρ w⁻¹ = 1
    rw [mul_one, ← map_mul, mul_inv_cancel, map_one]
  · exact absurd rfl hij

section AdditiveCharacters

variable {p k : ℕ} [Fact p.Prime] {F : Type u} [Field F] [Algebra (ZMod p) F]
variable {K : Type} [Field K]

/-- Additive character of a finite field `F` over `K` determined by a primitive `p`-th root of
unity `ζ : K`, a `ZMod p`-basis `e` of `F`, and a dual coordinate vector `a : Fin k → ZMod p`. -/
private noncomputable def fieldAddChar (ζ : K) (e : Module.Basis (Fin k) (ZMod p) F)
    (a : Fin k → ZMod p) (b : F) : K :=
  ζ ^ (∑ i : Fin k, a i * e.equivFun b i).val

private theorem pow_zmod_add {ζ : K} (hζ : ζ ^ p = 1) (x y : ZMod p) :
    ζ ^ (x + y).val = ζ ^ x.val * ζ ^ y.val := by
  rw [ZMod.val_add]
  have hdiv := (Nat.mod_add_div (x.val + y.val) p).symm
  calc
    ζ ^ ((x.val + y.val) % p)
      = ζ ^ ((x.val + y.val) % p) * (ζ ^ p) ^ ((x.val + y.val) / p) := by
        rw [hζ, one_pow, mul_one]
    _ = ζ ^ ((x.val + y.val) % p + p * ((x.val + y.val) / p)) := by
        rw [← pow_mul, ← pow_add]
    _ = ζ ^ (x.val + y.val) := by rw [← hdiv]
    _ = ζ ^ x.val * ζ ^ y.val := pow_add ζ x.val y.val

private theorem sum_pow_zmod_mul {ζ : K} (hζ : IsPrimitiveRoot ζ p) (c : ZMod p) :
    ∑ x : ZMod p, ζ ^ (x * c).val = if c = 0 then (p : K) else 0 := by
  by_cases hc : c = 0
  · subst hc
    simp
  · simp only [hc, ite_false]
    have hbij : ∑ x : ZMod p, ζ ^ (x * c).val = ∑ y : ZMod p, ζ ^ y.val :=
      Fintype.sum_equiv (Equiv.mulRight₀ c hc) _ _ fun _ => rfl
    rw [hbij]
    have hrange : ∑ y : ZMod p, ζ ^ y.val = ∑ i ∈ Finset.range p, ζ ^ i := by
      refine Finset.sum_bij (fun (y : ZMod p) _ => y.val) ?_ ?_ ?_ fun _ _ => rfl
      · intro y _
        exact Finset.mem_range.mpr (ZMod.val_lt y)
      · intro y₁ _ y₂ _ hEq
        exact ZMod.val_injective p hEq
      · intro i hi
        exact ⟨(i : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)⟩
    rw [hrange]
    exact hζ.geom_sum_eq_zero (Fact.out : p.Prime).two_le

private theorem fieldAddChar_prod {ζ : K} (hζ : ζ ^ p = 1) (e : Module.Basis (Fin k) (ZMod p) F)
    (a : Fin k → ZMod p) (b : F) :
    fieldAddChar ζ e a b = ∏ i : Fin k, ζ ^ (a i * e.equivFun b i).val := by
  dsimp only [fieldAddChar]
  induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, pow_zmod_add hζ, Finset.prod_insert hi, ih]

private theorem fieldAddChar_add {ζ : K} (hζ : ζ ^ p = 1) (e : Module.Basis (Fin k) (ZMod p) F)
    (a : Fin k → ZMod p) (b₁ b₂ : F) :
    fieldAddChar ζ e a (b₁ + b₂) = fieldAddChar ζ e a b₁ * fieldAddChar ζ e a b₂ := by
  simp only [fieldAddChar, map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, pow_zmod_add hζ]

private theorem fieldAddChar_zero_idx (ζ : K) (e : Module.Basis (Fin k) (ZMod p) F) (b : F) :
    fieldAddChar ζ e 0 b = 1 := by
  simp [fieldAddChar]

private theorem fieldAddChar_neg {ζ : K} (hζ : ζ ^ p = 1) (e : Module.Basis (Fin k) (ZMod p) F)
    (a : Fin k → ZMod p) (b : F) :
    fieldAddChar ζ e a (-b) * fieldAddChar ζ e a b = 1 := by
  rw [← fieldAddChar_add hζ, neg_add_cancel]
  simp [fieldAddChar]

private theorem fieldAddChar_orth [Fintype F] [DecidableEq F] {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (e : Module.Basis (Fin k) (ZMod p) F) (b : F) :
    ∑ a : Fin k → ZMod p, fieldAddChar ζ e a b = if b = 0 then (Fintype.card F : K) else 0 := by
  have hcardF : Fintype.card F = p ^ k := by
    have h1 := Fintype.card_congr e.equivFun.toEquiv
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin] at h1
    exact h1
  have hprod_sum : ∑ a : Fin k → ZMod p, fieldAddChar ζ e a b =
      ∏ i : Fin k, ∑ c : ZMod p, ζ ^ (c * e.equivFun b i).val := by
    calc
      ∑ a : Fin k → ZMod p, fieldAddChar ζ e a b
        = ∑ a : Fin k → ZMod p, ∏ i : Fin k, ζ ^ (a i * e.equivFun b i).val :=
          Finset.sum_congr rfl fun a _ => fieldAddChar_prod hζ.pow_eq_one e a b
      _ = ∏ i : Fin k, ∑ c : ZMod p, ζ ^ (c * e.equivFun b i).val :=
          (Fintype.prod_sum fun i c => ζ ^ (c * e.equivFun b i).val).symm
  rw [hprod_sum]
  by_cases hb : b = 0
  · subst hb
    simp [hcardF]
  · simp only [hb, ite_false]
    have hex_i : ∃ i : Fin k, e.equivFun b i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hb
      apply e.equivFun.injective
      ext i
      simpa only [map_zero, Pi.zero_apply] using hall i
    obtain ⟨i₀, hi₀⟩ := hex_i
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rw [sum_pow_zmod_mul hζ]
    simp only [hi₀, ite_false]

private theorem fieldAddChar_nontrivial {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (e : Module.Basis (Fin k) (ZMod p) F) {a₀ : Fin k → ZMod p} (ha₀ : a₀ ≠ 0) :
    ∃ b₁ : F, fieldAddChar ζ e a₀ b₁ ≠ 1 := by
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin k, a₀ i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact ha₀ (funext hall)
  refine ⟨e i₀, fun hpow1 => ?_⟩
  have hsum : ∑ i : Fin k, a₀ i * e.equivFun (e i₀) i = a₀ i₀ := by
    simp [Module.Basis.equivFun_self]
  change ζ ^ (∑ i : Fin k, a₀ i * e.equivFun (e i₀) i).val = 1 at hpow1
  rw [hsum] at hpow1
  have hdvd : p ∣ (a₀ i₀).val := hζ.dvd_of_pow_eq_one _ hpow1
  have hpos : 0 < (a₀ i₀).val := Nat.pos_of_ne_zero fun h0 => hi₀ ((ZMod.val_eq_zero _).mp h0)
  exact not_le_of_gt (ZMod.val_lt (a₀ i₀)) (Nat.le_of_dvd hpos hdvd)

/-- Unipotent Fourier projector associated with the additive character `fieldAddChar ζ e a`. -/
private noncomputable def unipotentFourierProj [Fintype F] {V : Type u} [AddCommGroup V]
    [Module K V] (ρ : Matrix.SpecialLinearGroup (Fin 2) F →* (V →ₗ[K] V))
    (ζ : K) (e : Module.Basis (Fin k) (ZMod p) F) (a : Fin k → ZMod p) : V →ₗ[K] V :=
  ((Fintype.card F : K)⁻¹) • ∑ b : F, fieldAddChar ζ e a (-b) • ρ (transvection zero_ne_one b)

private theorem sum_unipotentFourierProj [Fintype F] [CharZero K]
    {V : Type u} [AddCommGroup V] [Module K V]
    (ρ : Matrix.SpecialLinearGroup (Fin 2) F →* (V →ₗ[K] V))
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) (e : Module.Basis (Fin k) (ZMod p) F) :
    ∑ a : Fin k → ZMod p, unipotentFourierProj ρ ζ e a = LinearMap.id := by
  classical
  have hcardF_K : (Fintype.card F : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  ext v
  simp only [unipotentFourierProj, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.id_apply]
  rw [← Finset.smul_sum, Finset.sum_comm]
  have hinner : ∀ b : F,
      ∑ a : Fin k → ZMod p, fieldAddChar ζ e a (-b) • ρ (transvection zero_ne_one b) v =
        (∑ a : Fin k → ZMod p, fieldAddChar ζ e a (-b)) • ρ (transvection zero_ne_one b) v :=
    fun _ => Finset.sum_smul.symm
  simp only [hinner, fieldAddChar_orth hζ]
  rw [Finset.sum_eq_single (0 : F)]
  · simp [hcardF_K]
  · intro b _ hb
    have hnb : -b ≠ 0 := neg_ne_zero.mpr hb
    simp [hnb]
  · intro h0
    exact absurd (Finset.mem_univ 0) h0

private theorem transvection_unipotentFourierProj [Fintype F]
    {V : Type u} [AddCommGroup V] [Module K V]
    (ρ : Matrix.SpecialLinearGroup (Fin 2) F →* (V →ₗ[K] V))
    {ζ : K} (hζ : ζ ^ p = 1) (e : Module.Basis (Fin k) (ZMod p) F)
    (a : Fin k → ZMod p) (c : F) (v : V) :
    ρ (transvection zero_ne_one c) (unipotentFourierProj ρ ζ e a v) =
      fieldAddChar ζ e a c • unipotentFourierProj ρ ζ e a v := by
  simp only [unipotentFourierProj, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
  rw [smul_comm]
  congr 1
  calc
    ∑ b : F, fieldAddChar ζ e a (-b) •
        ρ (transvection zero_ne_one c) (ρ (transvection zero_ne_one b) v)
      = ∑ b : F, fieldAddChar ζ e a (-b) • ρ (transvection zero_ne_one (c + b)) v := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Matrix.SpecialLinearGroup.transvection_add, map_mul, mul_apply_eq_comp]
    _ = ∑ d : F, fieldAddChar ζ e a (-(d - c)) • ρ (transvection zero_ne_one d) v :=
        Fintype.sum_equiv (Equiv.addLeft c) _ _ fun b => by
          simp only [Equiv.coe_addLeft, add_sub_cancel_left]
    _ = ∑ d : F, fieldAddChar ζ e a c •
          (fieldAddChar ζ e a (-d) • ρ (transvection zero_ne_one d) v) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [smul_smul]
        congr 1
        have hsub : -(d - c) = c + -d := by abel
        rw [hsub, fieldAddChar_add hζ]
    _ = fieldAddChar ζ e a c •
          ∑ d : F, fieldAddChar ζ e a (-d) • ρ (transvection zero_ne_one d) v :=
        Finset.smul_sum.symm

end AdditiveCharacters

/-- Core Frobenius unipotent-Fourier orbit lower bound for `SL₂(F)`: every nontrivial finite-dim
representation over an algebraically closed char-0 field has dimension at least the number of
nonzero squares `#{a ^ 2 | a : Fˣ}`. -/
private theorem card_squares_le_finrank_of_sl2_rep (F : Type u)
    [Field F] [Fintype F] [DecidableEq F]
    {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {V : Type u} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (ρ : Matrix.SpecialLinearGroup (Fin 2) F →* (V →ₗ[K] V))
    (hnt : ∃ g : Matrix.SpecialLinearGroup (Fin 2) F, ρ g ≠ LinearMap.id) :
    #(Finset.univ.image (fun a : Fˣ => a ^ 2)) ≤ Module.finrank K V := by
  classical
  have hU_nt : ∃ b₀ : F, ρ (transvection zero_ne_one b₀) ≠ LinearMap.id := by
    by_contra hall
    push Not at hall
    obtain ⟨g, hg⟩ := hnt
    exact hg (sl2_eq_trivial_of_transvection_trivial ρ hall g)
  -- Set up the `ZMod p`-basis of `F` and a primitive `p`-th root of unity `ζ ∈ K`
  let p := ringChar F
  have hp_prime : p.Prime := CharP.prime_ringChar F
  have : Fact p.Prime := ⟨hp_prime⟩
  have : CharP F p := ringChar.charP F
  let _ : Algebra (ZMod p) F := (ZMod.castHom (dvd_refl p) F).toAlgebra
  let e := Module.finBasis (ZMod p) F
  let k := Module.finrank (ZMod p) F
  have : NeZero (p : K) := ⟨Nat.cast_ne_zero.mpr hp_prime.ne_zero⟩
  have : IsSepClosed K := IsSepClosed.of_isAlgClosed K
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K p
  -- Extract a nontrivial additive character `a₀ ≠ 0` with nonzero projected eigenvector `v₀`
  let P := unipotentFourierProj ρ ζ e
  have hex_a₀ : ∃ (a₀ : Fin k → ZMod p) (v : V), a₀ ≠ 0 ∧ P a₀ v ≠ 0 := by
    by_contra hall
    push Not at hall
    have hP0_id : P 0 = LinearMap.id := by
      rw [← sum_unipotentFourierProj ρ hζ e, Finset.sum_eq_single (0 : Fin k → ZMod p)]
      · intro a _ ha
        ext v
        exact hall a v ha
      · intro h0
        exact absurd (Finset.mem_univ 0) h0
    obtain ⟨b₀, hb₀⟩ := hU_nt
    apply hb₀
    ext v
    have h1 := transvection_unipotentFourierProj ρ hζ.pow_eq_one e 0 b₀ v
    dsimp only [P] at hP0_id
    rw [hP0_id, LinearMap.id_apply, fieldAddChar_zero_idx, one_smul] at h1
    exact h1
  obtain ⟨a₀, v_raw, ha₀_ne, hv₀_ne⟩ := hex_a₀
  let v₀ : V := P a₀ v_raw
  have hv₀_eig : ∀ b : F, ρ (transvection zero_ne_one b) v₀ = fieldAddChar ζ e a₀ b • v₀ :=
    fun b => transvection_unipotentFourierProj ρ hζ.pow_eq_one e a₀ b v_raw
  obtain ⟨b₁, hb₁⟩ := fieldAddChar_nontrivial hζ e ha₀_ne
  -- Conjugate `v₀` by diagonal matrices across nonzero squares for linearly independent vectors
  let S : Finset Fˣ := Finset.univ.image (fun a : Fˣ => a ^ 2)
  let pick : S → Fˣ := fun t => Classical.choose (Finset.mem_image.mp t.property)
  have hpick_sq : ∀ t : S, (pick t) ^ 2 = t.val := fun t =>
    (Classical.choose_spec (Finset.mem_image.mp t.property)).right
  let vec : S → V := fun t => ρ (diag2 (pick t : F) (pick t).ne_zero) v₀
  let ψ : S → F → K := fun t b => fieldAddChar ζ e a₀ (((pick t)⁻¹ : F) ^ 2 * b)
  have hvec_ne : ∀ t : S, vec t ≠ 0 := by
    intro t h0
    apply hv₀_ne
    have h1 := congrArg (ρ (diag2 (pick t : F) (pick t).ne_zero)⁻¹) h0
    rw [map_zero] at h1
    have h2 : ρ (diag2 (pick t : F) (pick t).ne_zero)⁻¹
        (ρ (diag2 (pick t : F) (pick t).ne_zero) v₀) = v₀ := by
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
    exact h2.symm.trans h1
  have hvec_eig : ∀ (t : S) (b : F), ρ (transvection zero_ne_one b) (vec t) = ψ t b • vec t := by
    intro t b
    dsimp only [vec, ψ]
    rw [← mul_apply_eq_comp, ← map_mul, transvection_mul_diag2, map_mul, mul_apply_eq_comp,
      hv₀_eig, map_smul]
  have hψ_inj : Function.Injective ψ := by
    intro t₁ t₂ hEq
    apply Subtype.ext
    rw [← hpick_sq t₁, ← hpick_sq t₂]
    by_contra hne
    let c : F := ((pick t₁)⁻¹ : F) ^ 2 - ((pick t₂)⁻¹ : F) ^ 2
    have hc_ne : c ≠ 0 := by
      intro hc0
      apply hne
      have hinv : ((pick t₁)⁻¹ : F) ^ 2 = ((pick t₂)⁻¹ : F) ^ 2 := sub_eq_zero.mp hc0
      have h1 : (((pick t₁ ^ 2)⁻¹ : Fˣ) : F) = (((pick t₂ ^ 2)⁻¹ : Fˣ) : F) := by
        simpa only [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, inv_pow] using hinv
      exact inv_injective (Units.ext h1)
    have hval := congrFun hEq (c⁻¹ * b₁)
    dsimp only [ψ] at hval
    have hmul1 : fieldAddChar ζ e a₀ (((pick t₁)⁻¹ : F) ^ 2 * (c⁻¹ * b₁)) *
        fieldAddChar ζ e a₀ (-(((pick t₂)⁻¹ : F) ^ 2 * (c⁻¹ * b₁))) = 1 := by
      rw [hval, mul_comm, fieldAddChar_neg hζ.pow_eq_one]
    rw [← fieldAddChar_add hζ.pow_eq_one] at hmul1
    have harg : ((pick t₁)⁻¹ : F) ^ 2 * (c⁻¹ * b₁) +
        -(((pick t₂)⁻¹ : F) ^ 2 * (c⁻¹ * b₁)) = b₁ := by
      calc
        ((pick t₁)⁻¹ : F) ^ 2 * (c⁻¹ * b₁) + -(((pick t₂)⁻¹ : F) ^ 2 * (c⁻¹ * b₁))
          = (c * c⁻¹) * b₁ := by
            dsimp only [c]
            ring
        _ = b₁ := by rw [mul_inv_cancel₀ hc_ne, one_mul]
    rw [harg] at hmul1
    exact hb₁ hmul1
  have hli := linearIndependent_of_joint_eigenvectors (fun b => ρ (transvection zero_ne_one b))
    ψ vec hvec_ne hvec_eig hψ_inj
  simpa only [Fintype.card_coe] using hli.fintype_card_le_finrank

end SL2Unipotent

/-! ### Universal Frobenius Lower Bounds, Steinberg Ceiling, and Nikolov–Pyber for `SL₂(F)` -/

section SL2Headlines

variable (F : Type u) [Field F] [Fintype F] [DecidableEq F]

/-- **Frobenius's Theorem for Odd-Characteristic `SL₂(F)` (1896):** `SL₂(F)` is `((|F| - 1) / 2)`-
quasirandom for every finite field `F` with `ringChar F ≠ 2`. -/
theorem isQuasirandomGroup_sl2_odd (hchar : ringChar F ≠ 2) :
    IsQuasirandomGroup ((Fintype.card F - 1) / 2) (Matrix.SpecialLinearGroup (Fin 2) F) := by
  rw [isQuasirandomGroup_iff_forall_nontrivial_rep]
  intro K _ _ _ V _ _ _ ρ hnt
  have hbound := card_squares_le_finrank_of_sl2_rep F ρ hnt
  let S : Finset Fˣ := Finset.univ.image (fun a : Fˣ => a ^ 2)
  have htwo_ne : (2 : F) ≠ 0 := by
    intro h2
    have hdvd : ringChar F ∣ 2 := (ringChar.spec F 2).mp (by simpa only [Nat.cast_ofNat] using h2)
    have hp_prime : (ringChar F).Prime := CharP.prime_ringChar F
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2'
    · exact hp_prime.ne_one h1
    · exact hchar h2'
  have hneg_ne : ∀ a : Fˣ, a ≠ -a := by
    intro a hEq
    have hval : (a : F) = -(a : F) := congrArg Units.val hEq
    have h2a : (2 : F) * (a : F) = 0 := by
      calc
        (2 : F) * (a : F) = (a : F) + (a : F) := two_mul (a : F)
        _ = (a : F) + -(a : F) := by conv_rhs => rw [← hval]
        _ = 0 := add_neg_cancel _
    exact (mul_eq_zero.mp h2a).elim htwo_ne a.ne_zero
  -- Every nonzero square has exact fiber `{a₀, -a₀}` of size 2 under `a ↦ a²`
  have hfib : ∀ t ∈ S, #{a : Fˣ | a ^ 2 = t} = 2 := by
    intro t ht
    obtain ⟨a₀, _, rfl⟩ := Finset.mem_image.mp ht
    have hset : Finset.univ.filter (fun a : Fˣ => a ^ 2 = a₀ ^ 2) = {a₀, -a₀} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hsq
        have hval : ((a : F) - (a₀ : F)) * ((a : F) + (a₀ : F)) = 0 := by
          have h1 : (a : F) ^ 2 = (a₀ : F) ^ 2 := by
            simpa only [Units.val_pow_eq_pow_val] using congrArg Units.val hsq
          linear_combination h1
        rcases mul_eq_zero.mp hval with hsub | hadd
        · exact Or.inl (Units.ext (sub_eq_zero.mp hsub))
        · exact Or.inr (Units.ext (eq_neg_of_add_eq_zero_left hadd))
      · rintro (rfl | rfl)
        · rfl
        · rw [neg_sq]
    rw [hset, Finset.card_pair (hneg_ne a₀)]
  have hsum_card : Fintype.card Fˣ = 2 * #S := by
    have hfw := Finset.card_eq_sum_card_fiberwise (f := fun a : Fˣ => a ^ 2)
      (s := Finset.univ) (t := S) (fun a _ => Finset.mem_image_of_mem _ (Finset.mem_univ a))
    rw [Finset.card_univ] at hfw
    rw [hfw, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  have hcard_units : Fintype.card Fˣ = Fintype.card F - 1 := Fintype.card_units F
  have hS_eq : #S = (Fintype.card F - 1) / 2 := by omega
  rw [← hS_eq]
  exact hbound

/-- **Frobenius's Theorem for Characteristic-`2` `SL₂(F)` (1896):** `SL₂(F)` is `(|F| - 1)`-
quasirandom for every finite field `F` with `ringChar F = 2`. -/
theorem isQuasirandomGroup_sl2_charTwo (hchar : ringChar F = 2) :
    IsQuasirandomGroup (Fintype.card F - 1) (Matrix.SpecialLinearGroup (Fin 2) F) := by
  rw [isQuasirandomGroup_iff_forall_nontrivial_rep]
  intro K _ _ _ V _ _ _ ρ hnt
  have hbound := card_squares_le_finrank_of_sl2_rep F ρ hnt
  have htwo_zero : (2 : F) = 0 := by
    have h2 : ((2 : ℕ) : F) = 0 := (ringChar.spec F 2).mpr (by rw [hchar])
    simpa only [Nat.cast_ofNat] using h2
  have hsq_inj : Function.Injective (fun a : Fˣ => a ^ 2) := by
    intro a₁ a₂ hEq
    have hval : (a₁ : F) ^ 2 = (a₂ : F) ^ 2 := by
      simpa only [Units.val_pow_eq_pow_val] using congrArg Units.val hEq
    have hdiff_sq : ((a₁ : F) - (a₂ : F)) ^ 2 = 0 := by
      calc
        ((a₁ : F) - (a₂ : F)) ^ 2
          = (a₁ : F) ^ 2 - (2 : F) * (a₁ : F) * (a₂ : F) + (a₂ : F) ^ 2 := by ring
        _ = (a₁ : F) ^ 2 + (a₁ : F) ^ 2 := by rw [htwo_zero, zero_mul, zero_mul, sub_zero, hval]
        _ = (2 : F) * (a₁ : F) ^ 2 := (two_mul _).symm
        _ = 0 := by rw [htwo_zero, zero_mul]
    exact Units.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))
  have hcardS : #(Finset.univ.image (fun a : Fˣ => a ^ 2)) = Fintype.card F - 1 := by
    rw [Finset.card_image_of_injective _ hsq_inj, Finset.card_univ, Fintype.card_units]
  rw [← hcardS]
  exact hbound

/-- **Universal Frobenius Theorem for `SL₂(F)` (1896):** across all finite fields `F`, `SL₂(F)` is
`frobeniusSL2Bound (ringChar F) (Fintype.card F)`-quasirandom. -/
theorem isQuasirandomGroup_sl2 :
    IsQuasirandomGroup (frobeniusSL2Bound (ringChar F) (Fintype.card F))
      (Matrix.SpecialLinearGroup (Fin 2) F) := by
  unfold frobeniusSL2Bound
  split_ifs with hchar
  · exact isQuasirandomGroup_sl2_charTwo F hchar
  · exact isQuasirandomGroup_sl2_odd F hchar

/-- Projective-line Steinberg ceiling: `SL₂(F)` is never `(|F| + 1)`-quasirandom. -/
theorem not_isQuasirandomGroup_card_succ_sl2 :
    ¬ IsQuasirandomGroup (Fintype.card F + 1) (Matrix.SpecialLinearGroup (Fin 2) F) := by
  classical
  intro hG
  let P1 := Projectivization F (Fin 2 → F)
  let _ : Fintype P1 := Fintype.ofFinite P1
  let act := MulAction.toPermHom (Matrix.SpecialLinearGroup (Fin 2) F) P1
  have hnt : ∃ (g : Matrix.SpecialLinearGroup (Fin 2) F) (p₀ : P1), act g⁻¹ p₀ ≠ p₀ := by
    let g : Matrix.SpecialLinearGroup (Fin 2) F :=
      Matrix.SpecialLinearGroup.transvection zero_ne_one 1
    refine ⟨g, ?_⟩
    by_contra hall
    push Not at hall
    have hker : g⁻¹ ∈ act.ker := Equiv.ext hall
    rw [Matrix.SpecialLinearGroup.transvection_inv, Projectivization.SL_mulAction_ker,
      Matrix.SpecialLinearGroup.transvection_mem_center_iff] at hker
    exact neg_ne_zero.mpr one_ne_zero hker
  have hle := hG.le_card_sub_one_of_nontrivial_permRep act hnt
  have hcardP1 : Fintype.card P1 = Fintype.card F + 1 := by
    rw [← Nat.card_eq_fintype_card,
      Projectivization.card_of_finrank_two F (Fin 2 → F) (Module.finrank_fin_fun F),
      Nat.card_eq_fintype_card]
  omega

/-- **Universal `SL₂(F)` Nikolov–Pyber Theorem:** over every finite field `F` (`q := |F|`), any
three subsets `A, B, C ⊆ SL₂(F)` with `(q (q² - 1))³ ≤ frobeniusSL2Bound (ringChar F) q * #A #B #C`
satisfy `A * B * C = univ`. -/
theorem nikolov_pyber_sl2_eq_univ {A B C : Finset (Matrix.SpecialLinearGroup (Fin 2) F)}
    (hcard : (Fintype.card F * (Fintype.card F ^ 2 - 1)) ^ 3 ≤
      frobeniusSL2Bound (ringChar F) (Fintype.card F) * #A * #B * #C) :
    A * B * C = univ := by
  rw [← card_sl2 F, Nat.card_eq_fintype_card] at hcard
  exact nikolov_pyber_mul_triple_eq_univ (isQuasirandomGroup_sl2 F) hcard

end SL2Headlines

end Cslib.GroupTheory
