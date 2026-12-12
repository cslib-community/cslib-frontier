/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Fourier.GowersNorm
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.Data.BitString.ZModSpace
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.Nat.Prime.Basic
import CslibFrontier.Foundations.Data.MvPolynomial.ShiftDerivatives
import CslibFrontier.Tactic.NatDegree
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Modular low-degree polynomials, interpolation, and derivative decomposition

Algebraic core for the Fourier growth bounds on low-degree modular polynomials following the public
ECCC TR26-251 abstract of Lee, Lovett, Nareddy, and Viola [LeeLovettNareddyViola2026]:

1. **Modular low-degree functions (`modLowDegree`):** the submodule of functions
   `(ι → ZMod r) → ZMod m` realized by `MvPolynomial ι (ZMod m)` of total degree at most `d`
   evaluated at the canonical integer lifts `liftMod r m (x i) = ((x i).val : ZMod m)`, matching
   `Cslib.BitString.lowDegree (ZMod m) ι d` when `r = 2`.
2. **Short-interval Lagrange interpolation (`exists_poly_eval_eq_of_le_minFac`):** when
   `1 ≤ p ≤ m.minFac`, every difference of distinct elements of `{0, …, p - 1}` is coprime to `m`
   and therefore a unit in `ZMod m`, so every map `ZMod p → ZMod m` agrees with a univariate
   polynomial over `ZMod m` of degree at most `p - 1`. Consequently, coordinatewise composition
   with arbitrary maps `ZMod p → ZMod r` multiplies degree by at most `p - 1`
   (`comp_coordwise_mem_modLowDegree`).
3. **Iterated derivatives and modulus decomposition (`iterDeriv_eq_const_add_mul_modLowDegree`):**
   for `m = p * m'` with `p = m.minFac`, the `d`-th iterated `ZMod p`-directional derivative of
   `P ∈ modLowDegree p m ι d` splits into a constant plus `p` times a polynomial in
   `modLowDegree p m' ι (d * (p - 1))`. Combined with `stdAddChar_mul_liftMod`, this reduces the
   character modulus from `m` to `m' = m / p`.

## Implementation notes

* `liftMod` and `spliceFinset` are marked `@[expose]` because downstream clients unfold their
  pointwise definitions directly (for instance in concrete `decide` tests and coordinate-splitting
  equivalences). `modLowDegree` stays opaque, with `mem_modLowDegree_iff` as its canonical
  characterization.
* Repeated multivariate-polynomial degree bounds use `total_degree`, `nat_degree`, and
  `MvPolynomial.totalDegree_shift_sub_le` (`MvPolynomial.ShiftDerivatives`), while polynomial
  composition and coefficient reduction reuse Mathlib's `MvPolynomial.comp_aeval_apply`,
  `Polynomial.aeval_algHom_apply`, and `MvPolynomial.map_aeval_eq_aeval_map`.

## Main definitions

* `Cslib.Probability.ModCompositePolyPRG.liftMod`: canonical integer lift `ZMod r → ZMod m`.
* `Cslib.Probability.ModCompositePolyPRG.modLowDegree`: submodule of degree-`≤ d` functions
  `(ι → ZMod r) → ZMod m`.
* `Cslib.Probability.ModCompositePolyPRG.spliceFinset`: splice coordinate values on `I : Finset ι`
  with values on its complement `{i // i ∉ I}`.

## Main results

* `Cslib.Probability.ModCompositePolyPRG.mem_lowDegree_iff_comp_mem_modLowDegree`: equivalence
  between `lowDegree (ZMod m) ι d` on the Boolean cube and `modLowDegree 2 m ι d`.
* `Cslib.Probability.ModCompositePolyPRG.exists_poly_eval_eq_of_le_minFac`: short-interval
  Lagrange interpolation over `ZMod m`.
* `Cslib.Probability.ModCompositePolyPRG.comp_coordwise_mem_modLowDegree`: coordinatewise alphabet
  lifting multiplies degree by at most `p - 1`.
* `Cslib.Probability.ModCompositePolyPRG.iterAddDeriv_eq_sum_powerset`: alternating subset-sum
  expansion of iterated directional derivatives.
* `Cslib.Probability.ModCompositePolyPRG.iterDeriv_eq_const_add_mul_modLowDegree`: algebraic
  modulus reduction by `d` directional derivatives.
* `Cslib.Probability.ModCompositePolyPRG.stdAddChar_mul_liftMod`: character modulus reduction
  `e_{p m'}(p · lift(a)) = e_{m'}(a)`.

## References

* [C. H. Lee, S. Lovett, T. Nareddy, E. Viola, *Pseudorandom Bits for Low-Degree Modular
  Polynomials*][LeeLovettNareddyViola2026], ECCC TR26-251 (2026).
-/

public section

namespace Cslib.Probability.ModCompositePolyPRG

open Finset Cslib.Fourier Cslib.BitString
open scoped BigOperators

/-! ### 1. Multivariate polynomial evaluation and degree helpers -/

section MvPolyHelpers

variable {R : Type*} [CommRing R] {ι : Type*}

private theorem totalDegree_aeval_X_le (i : ι) (H : Polynomial R) :
    (Polynomial.aeval (MvPolynomial.X i) H : MvPolynomial ι R).totalDegree ≤ H.natDegree := by
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow H, map_sum]
  total_degree [map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, map_pow,
    Polynomial.aeval_X]

/-- Perturbing the inputs of a degree-`≤ d` polynomial by `p * B_i` changes the output by `p` times
a polynomial of total degree at most `d * k` when `deg A_i, deg B_i ≤ k`. -/
private theorem mvPoly_aeval_add_mul_sub {d k : ℕ}
    (p : R) (A B : ι → MvPolynomial ι R)
    (hA : ∀ i, (A i).totalDegree ≤ k) (hB : ∀ i, (B i).totalDegree ≤ k)
    (Q : MvPolynomial ι R) (hQ : Q.totalDegree ≤ d) :
    ∃ T : MvPolynomial ι R, T.totalDegree ≤ d * k ∧
      MvPolynomial.aeval (fun i => A i + MvPolynomial.C p * B i) Q =
        MvPolynomial.aeval A Q + MvPolynomial.C p * T := by
  classical
  have hpow (i : ι) (e : ℕ) :
      ∃ T : MvPolynomial ι R, T.totalDegree ≤ e * k ∧
        (A i + MvPolynomial.C p * B i) ^ e = A i ^ e + MvPolynomial.C p * T := by
    induction e with
    | zero => exact ⟨0, by simp, by simp⟩
    | succ e ih =>
      obtain ⟨T, hTdeg, hTeq⟩ := ih
      refine ⟨A i * T + B i * (A i ^ e + MvPolynomial.C p * T), ?_, ?_⟩
      · total_degree
        · nlinarith
        · rw [max_eq_left hTdeg]
          nlinarith
      · rw [pow_succ', pow_succ', hTeq]
        ring
  have hprod (s : ι →₀ ℕ) (S : Finset ι) :
      ∃ T : MvPolynomial ι R, T.totalDegree ≤ (∑ i ∈ S, s i) * k ∧
        ∏ i ∈ S, (A i + MvPolynomial.C p * B i) ^ s i =
          (∏ i ∈ S, A i ^ s i) + MvPolynomial.C p * T := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0, by simp, by simp⟩
    | insert a S ha ih =>
      obtain ⟨T₁, hT₁deg, hT₁eq⟩ := hpow a (s a)
      obtain ⟨T₂, hT₂deg, hT₂eq⟩ := ih
      refine ⟨A a ^ s a * T₂ + T₁ * (∏ i ∈ S, A i ^ s i) + MvPolynomial.C p * (T₁ * T₂), ?_, ?_⟩
      · have hPS : (∏ i ∈ S, A i ^ s i).totalDegree ≤ (∑ i ∈ S, s i) * k := by
          total_degree
          rw [sum_mul]
        total_degree [Finset.sum_insert (f := s) ha, add_mul]
      · rw [prod_insert ha, prod_insert ha, hT₁eq, hT₂eq]
        ring
  choose Ts hTsdeg hTseq using fun s : ι →₀ ℕ => hprod s s.support
  refine ⟨∑ s ∈ Q.support, MvPolynomial.C (Q.coeff s) * Ts s, ?_, ?_⟩
  · total_degree
    exact Nat.mul_le_mul_right k ((MvPolynomial.le_totalDegree ‹_›).trans hQ)
  · conv_lhs => rw [Q.as_sum, map_sum]
    conv_rhs =>
      arg 1
      rw [Q.as_sum, map_sum]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial]
    change MvPolynomial.C (Q.coeff s) * _ = MvPolynomial.C (Q.coeff s) * _ + _
    rw [Finsupp.prod, Finsupp.prod, hTseq s]
    ring

end MvPolyHelpers

/-! ### 2. Modular low-degree polynomials and short-interval interpolation -/

/-- Canonical integer lift `ZMod r → ZMod m` sending `a` to `(a.val : ZMod m)`. -/
@[expose] def liftMod (r m : ℕ) (a : ZMod r) : ZMod m :=
  (a.val : ZMod m)

@[simp] theorem liftMod_self (m : ℕ) [NeZero m] (a : ZMod m) : liftMod m m a = a :=
  ZMod.natCast_zmod_val a

@[simp] theorem liftMod_zero (r m : ℕ) : liftMod r m 0 = 0 := by
  simp [liftMod]

/-- Evaluation of multivariate polynomials over `ZMod m` on `ι → ZMod r`, as a `ZMod m`-linear
map. -/
private noncomputable def modEvalMap (r m : ℕ) (ι : Type*) :
    MvPolynomial ι (ZMod m) →ₗ[ZMod m] ((ι → ZMod r) → ZMod m) where
  toFun Q x := MvPolynomial.aeval (fun i => liftMod r m (x i)) Q
  map_add' P Q := funext fun x => map_add _ P Q
  map_smul' c Q := funext fun x => by simp [Pi.smul_apply, smul_eq_mul]

/-- The submodule of functions `(ι → ZMod r) → ZMod m` realized by multivariate polynomials over
`ZMod m` of total degree at most `d` evaluated at the lifted coordinates `liftMod r m (x i)`. -/
noncomputable def modLowDegree (r m : ℕ) (ι : Type*) (d : ℕ) :
    Submodule (ZMod m) ((ι → ZMod r) → ZMod m) :=
  (MvPolynomial.restrictTotalDegree ι (ZMod m) d).map (modEvalMap r m ι)

section ModLowDegree

variable {r m : ℕ} {ι : Type*}

theorem mem_modLowDegree_iff {d : ℕ} {P : (ι → ZMod r) → ZMod m} :
    P ∈ modLowDegree r m ι d ↔
      ∃ Q : MvPolynomial ι (ZMod m), Q.totalDegree ≤ d ∧
        ∀ x, MvPolynomial.aeval (fun i => liftMod r m (x i)) Q = P x := by
  unfold modLowDegree
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    exact ⟨Q, (MvPolynomial.mem_restrictTotalDegree _ _ _).1 hQ, fun _ => rfl⟩
  · rintro ⟨Q, hQ, hQx⟩
    exact ⟨Q, (MvPolynomial.mem_restrictTotalDegree _ _ _).2 hQ, funext hQx⟩

theorem modLowDegree_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    modLowDegree r m ι d₁ ≤ modLowDegree r m ι d₂ := by
  intro P hP
  obtain ⟨Q, hQ, hQx⟩ := mem_modLowDegree_iff.1 hP
  exact mem_modLowDegree_iff.2 ⟨Q, hQ.trans h, hQx⟩

theorem modLowDegree_zero_const {P : (ι → ZMod r) → ZMod m}
    (hP : P ∈ modLowDegree r m ι 0) : ∃ c : ZMod m, ∀ x, P x = c := by
  obtain ⟨Q, hQ, hQx⟩ := mem_modLowDegree_iff.1 hP
  refine ⟨Q.coeff 0, fun x => ?_⟩
  rw [← hQx x, MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (Nat.eq_zero_of_le_zero hQ)]
  simp

end ModLowDegree

theorem const_mem_modLowDegree (r m : ℕ) (ι : Type*) (d : ℕ) (c : ZMod m) :
    (fun _ : ι → ZMod r => c) ∈ modLowDegree r m ι d :=
  mem_modLowDegree_iff.2 ⟨MvPolynomial.C c, by simp, fun _ => by simp⟩

private theorem liftMod_bitEquiv_symm (m : ℕ) (b : Bool) :
    liftMod 2 m (bitEquiv.symm b) = bitVal (ZMod m) b := by
  cases b
  · simp [liftMod, bitVal]
  · change (((1 : ZMod 2).val : ℕ) : ZMod m) = 1
    rw [ZMod.val_one, Nat.cast_one]

private theorem bitVal_bitEquiv (m : ℕ) (a : ZMod 2) :
    bitVal (ZMod m) (bitEquiv a) = liftMod 2 m a := by
  have h := liftMod_bitEquiv_symm m (bitEquiv a)
  rw [bitEquiv.symm_apply_apply] at h
  exact h.symm

/-- `lowDegree (ZMod m) ι d` on the Boolean cube coincides with `modLowDegree 2 m ι d` under
`Cslib.BitString.toZModSpace`. -/
theorem mem_lowDegree_iff_comp_mem_modLowDegree {m : ℕ} {ι : Type*} {d : ℕ}
    {P : (ι → Bool) → ZMod m} :
    P ∈ lowDegree (ZMod m) ι d ↔
      (fun x : ι → ZMod 2 => P ((toZModSpace ι).symm x)) ∈ modLowDegree 2 m ι d := by
  rw [lowDegree_eq_map_restrictTotalDegree, mem_modLowDegree_iff]
  simp only [Submodule.mem_map, MvPolynomial.mem_restrictTotalDegree, AlgHom.toLinearMap_apply]
  have hpi (Q : MvPolynomial ι (ZMod m)) (y : ι → Bool) :
      MvPolynomial.aeval (fun i (x : ι → Bool) => bitVal (ZMod m) (x i)) Q y =
        MvPolynomial.aeval (fun i => bitVal (ZMod m) (y i)) Q :=
    MvPolynomial.comp_aeval_apply (fun i (x : ι → Bool) => bitVal (ZMod m) (x i))
      (Pi.evalAlgHom (ZMod m) (fun _ : ι → Bool => ZMod m) y) Q
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    refine ⟨Q, hQ, fun x => ?_⟩
    rw [hpi]
    exact congrArg (fun f => MvPolynomial.aeval (R := ZMod m) f Q)
      (funext fun i => (bitVal_bitEquiv m (x i)).symm)
  · rintro ⟨Q, hQ, hQx⟩
    refine ⟨Q, hQ, funext fun y => ?_⟩
    have hy := hQx (toZModSpace ι y)
    rw [LinearEquiv.symm_apply_apply] at hy
    rw [← hy, hpi]
    exact congrArg (fun f => MvPolynomial.aeval (R := ZMod m) f Q)
      (funext fun i => (liftMod_bitEquiv_symm m (y i)).symm)

/-- Distinct elements of `{0, …, p - 1}` have unit difference in `ZMod m` when `p ≤ m.minFac`. -/
private theorem isUnit_sub_natCast_of_le_minFac {m p : ℕ} [NeZero p]
    (hpm : p ≤ m.minFac) {a b : ZMod p} (hab : a ≠ b) :
    IsUnit ((a.val : ZMod m) - (b.val : ZMod m)) := by
  have hval_ne : a.val ≠ b.val := fun h => hab ((ZMod.val_injective p) h)
  have ha : a.val < p := ZMod.val_lt a
  have hb : b.val < p := ZMod.val_lt b
  rcases lt_or_gt_of_ne hval_ne with hlt | hgt
  · have hcop : Nat.Coprime (b.val - a.val) m :=
      (Nat.coprime_of_lt_minFac (by omega) (by omega)).symm
    have hu : IsUnit (((b.val - a.val : ℕ) : ZMod m)) := (ZMod.isUnit_iff_coprime _ m).2 hcop
    have heq : (a.val : ZMod m) - (b.val : ZMod m) = -(((b.val - a.val : ℕ) : ZMod m)) := by
      rw [Nat.cast_sub hlt.le, neg_sub]
    rw [heq]
    exact hu.neg
  · have hcop : Nat.Coprime (a.val - b.val) m :=
      (Nat.coprime_of_lt_minFac (by omega) (by omega)).symm
    have hu : IsUnit (((a.val - b.val : ℕ) : ZMod m)) := (ZMod.isUnit_iff_coprime _ m).2 hcop
    have heq : (a.val : ZMod m) - (b.val : ZMod m) = ((a.val - b.val : ℕ) : ZMod m) := by
      rw [Nat.cast_sub hgt.le]
    rw [heq]
    exact hu

/-- **Short-interval interpolation** (original clean-room proof after the abstract of
[LeeLovettNareddyViola2026]): if `1 ≤ p ≤ m.minFac`, every map `φ : ZMod p → ZMod m` agrees on
`{0, …, p - 1}` with a univariate polynomial over `ZMod m` of degree at most `p - 1`. -/
theorem exists_poly_eval_eq_of_le_minFac {m p : ℕ} [NeZero p]
    (hpm : p ≤ m.minFac) (φ : ZMod p → ZMod m) :
    ∃ Q : Polynomial (ZMod m), Q.natDegree ≤ p - 1 ∧
      ∀ a : ZMod p, Q.eval (a.val : ZMod m) = φ a := by
  classical
  -- Construct Lagrange basis polynomials using unit inverses of pairwise differences.
  let invDiff (a b : ZMod p) : ZMod m :=
    if h : a ≠ b then
      (((isUnit_sub_natCast_of_le_minFac (m := m) hpm h).unit⁻¹ : (ZMod m)ˣ) : ZMod m)
    else 1
  have hinv_mul {a b : ZMod p} (h : a ≠ b) :
      invDiff a b * ((a.val : ZMod m) - (b.val : ZMod m)) = 1 := by
    simp only [invDiff, dite_eq_left h]
    exact (isUnit_sub_natCast_of_le_minFac (m := m) hpm h).val_inv_mul
  let L (a : ZMod p) : Polynomial (ZMod m) :=
    ∏ b ∈ univ.erase a, Polynomial.C (invDiff a b) * (Polynomial.X - Polynomial.C (b.val : ZMod m))
  have hdegL (a : ZMod p) : (L a).natDegree ≤ p - 1 := by
    nat_degree
    simp [ZMod.card]
  have hevalL_self (a : ZMod p) : (L a).eval (a.val : ZMod m) = 1 := by
    simp only [L, Polynomial.eval_prod]
    exact prod_eq_one fun b hb => by simpa using hinv_mul (mem_erase.1 hb).1.symm
  have hevalL_ne {a c : ZMod p} (hca : c ≠ a) : (L a).eval (c.val : ZMod m) = 0 := by
    simp only [L, Polynomial.eval_prod]
    exact prod_eq_zero (mem_erase.2 ⟨hca, mem_univ c⟩) (by simp)
  -- Assemble the Lagrange interpolant and verify degree and pointwise agreement.
  refine ⟨∑ a : ZMod p, Polynomial.C (φ a) * L a, ?_, fun c => ?_⟩
  · nat_degree
  · simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    rw [Finset.sum_eq_single c]
    · rw [hevalL_self, mul_one]
    · intro a _ hac
      rw [hevalL_ne hac.symm, mul_zero]
    · intro hc
      exact absurd (mem_univ c) hc

/-- **Coordinatewise composition with short-interval maps**: if `P ∈ modLowDegree r m ι d` and
`p ≤ m.minFac`, then composing each coordinate with an arbitrary map `ψ i : ZMod p → ZMod r`
lies in `modLowDegree p m ι (d * (p - 1))`. -/
theorem comp_coordwise_mem_modLowDegree {r m p : ℕ} [NeZero p] {ι : Type*} {d : ℕ}
    (hpm : p ≤ m.minFac) (ψ : ι → ZMod p → ZMod r) {P : (ι → ZMod r) → ZMod m}
    (hP : P ∈ modLowDegree r m ι d) :
    (fun x : ι → ZMod p => P (fun i => ψ i (x i))) ∈ modLowDegree p m ι (d * (p - 1)) := by
  obtain ⟨Q, hQ, hQx⟩ := mem_modLowDegree_iff.1 hP
  choose H hHdeg hHeval using fun i =>
    exists_poly_eval_eq_of_le_minFac (m := m) (p := p) hpm (fun a => liftMod r m (ψ i a))
  let G : ι → MvPolynomial ι (ZMod m) := fun i => Polynomial.aeval (MvPolynomial.X i) (H i)
  have hGdeg (i : ι) : (G i).totalDegree ≤ p - 1 :=
    (totalDegree_aeval_X_le i (H i)).trans (hHdeg i)
  refine mem_modLowDegree_iff.2 ⟨MvPolynomial.aeval G Q, by total_degree, fun x => ?_⟩
  rw [← hQx (fun i => ψ i (x i)), MvPolynomial.comp_aeval_apply]
  refine congrArg (fun f => MvPolynomial.aeval (R := ZMod m) f Q) (funext fun i => ?_)
  dsimp only [G]
  rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X, Polynomial.coe_aeval_eq_eval]
  exact hHeval i (x i)

/-- Splice values on `I : Finset ι` with values on its complement `{i // i ∉ I}`. -/
@[expose] def spliceFinset {ι α : Type*} [DecidableEq ι] (I : Finset ι)
    (z : I → α) (x : {i // i ∉ I} → α) (i : ι) : α :=
  if h : i ∈ I then z ⟨i, h⟩ else x ⟨i, h⟩

/-- Fixing the coordinates in `I` preserves membership in `modLowDegree`. -/
theorem spliceFinset_mem_modLowDegree {r m : ℕ} {ι : Type*} [DecidableEq ι] {d : ℕ}
    (I : Finset ι) (z : I → ZMod r) {P : (ι → ZMod r) → ZMod m}
    (hP : P ∈ modLowDegree r m ι d) :
    (fun x : {i // i ∉ I} → ZMod r => P (spliceFinset I z x)) ∈
      modLowDegree r m {i // i ∉ I} d := by
  obtain ⟨Q, hQ, hQx⟩ := mem_modLowDegree_iff.1 hP
  let G : ι → MvPolynomial {i // i ∉ I} (ZMod m) := fun i =>
    if h : i ∈ I then MvPolynomial.C (liftMod r m (z ⟨i, h⟩))
    else MvPolynomial.X ⟨i, h⟩
  refine mem_modLowDegree_iff.2 ⟨MvPolynomial.aeval G Q, by total_degree, fun x => ?_⟩
  rw [← hQx, MvPolynomial.comp_aeval_apply]
  refine congrArg (fun f => MvPolynomial.aeval (R := ZMod m) f Q) (funext fun i => ?_)
  dsimp only [G, spliceFinset]
  split_ifs <;> simp

/-! ### 3. Iterated directional derivatives and algebraic modulus reduction -/

/-- Alternating subset-sum expansion of the `k`-th iterated directional derivative. -/
theorem iterAddDeriv_eq_sum_powerset {G A : Type*} [AddCommMonoid G] [AddCommGroup A] :
    ∀ {k : ℕ} (y : Fin k → G) (f : G → A) (x : G),
      iterAddDeriv y f x = ∑ I : Finset (Fin k), (-1 : ℤ) ^ (k - #I) • f (x + ∑ j ∈ I, y j)
  | 0, y, f, x => by
    have huniv : (univ : Finset (Finset (Fin 0))) = {∅} := by decide
    rw [huniv]
    simp
  | k + 1, y, f, x => by
    rw [iterAddDeriv_succ, ← iterAddDeriv_fwdDiff, iterAddDeriv_eq_sum_powerset]
    let e : Bool × Finset (Fin k) ≃ Finset (Fin (k + 1)) :=
      { toFun p := if p.1 then insert 0 (p.2.map (Fin.succEmb k)) else p.2.map (Fin.succEmb k)
        invFun I := (decide ((0 : Fin (k + 1)) ∈ I),
          I.preimage (Fin.succEmb k) (Fin.succ_injective k).injOn)
        left_inv := fun ⟨b, J⟩ => by
          cases b <;> ext <;> simp [Fin.succEmb]
        right_inv I := by
          ext a
          refine a.cases ?_ fun j => ?_
          · by_cases h0 : (0 : Fin (k + 1)) ∈ I <;> simp [h0, Fin.succEmb]
          · by_cases h0 : (0 : Fin (k + 1)) ∈ I <;> simp [h0, Fin.succEmb] }
    rw [← Fintype.sum_equiv e _
      (fun I : Finset (Fin (k + 1)) => (-1 : ℤ) ^ (k + 1 - #I) • f (x + ∑ j ∈ I, y j))
      (fun _ => rfl), Fintype.sum_prod_type, Fintype.sum_bool]
    have he_true (J : Finset (Fin k)) : e (true, J) = insert 0 (J.map (Fin.succEmb k)) := rfl
    have he_false (J : Finset (Fin k)) : e (false, J) = J.map (Fin.succEmb k) := rfl
    simp only [fwdDiff, smul_sub, sum_sub_distrib, he_true, he_false]
    rw [sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    · refine sum_congr rfl fun J _ => ?_
      have h0not : (0 : Fin (k + 1)) ∉ J.map (Fin.succEmb k) := by simp [Fin.succEmb]
      rw [card_insert_of_notMem h0not, card_map, Nat.add_sub_add_right, sum_insert h0not, sum_map]
      simp only [Fin.coe_succEmb]
      rw [add_left_comm, add_comm (y 0)]
    · refine sum_congr rfl fun J _ => ?_
      have hle : #J ≤ k := (card_le_univ J).trans (by simp)
      rw [card_map, sum_map, Nat.sub_add_comm hle, pow_succ, mul_neg_one, neg_zsmul]
      simp [Fin.coe_succEmb]

/-- The `d`-th iterated formal shift derivative of a degree-`≤ d` multivariate polynomial is a
constant polynomial. -/
private theorem mvPoly_iterDeriv_eq_const {R : Type*} [CommRing R] {ι : Type*} :
    ∀ {d : ℕ} (Q : MvPolynomial ι R), Q.totalDegree ≤ d →
      ∀ (v : Fin d → ι → R) (w : ι → R),
        ∃ c : R,
          ∑ I : Finset (Fin d), (-1 : ℤ) ^ (d - #I) •
            MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (w i + ∑ j ∈ I, v j i)) Q
              = MvPolynomial.C c
  | 0, Q, hQ, v, w => by
    refine ⟨Q.coeff 0, ?_⟩
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (Nat.eq_zero_of_le_zero hQ)
    have huniv : (univ : Finset (Finset (Fin 0))) = {∅} := by decide
    rw [huniv]
    conv_lhs => rw [hC]
    simp
  | d + 1, Q, hQ, v, w => by
    have hsh_add (u₁ u₂ : ι → R) (P : MvPolynomial ι R) :
        MvPolynomial.shift (u₁ + u₂) P = MvPolynomial.shift u₁ (MvPolynomial.shift u₂ P) := by
      rw [MvPolynomial.shift, MvPolynomial.shift, MvPolynomial.shift, MvPolynomial.comp_aeval_apply]
      refine congrArg (fun f => MvPolynomial.aeval (R := R) f P) (funext fun i => ?_)
      simp [Pi.add_apply, add_assoc]
    let Q' : MvPolynomial ι R := MvPolynomial.shift (v 0) Q - Q
    have hQ' : Q'.totalDegree ≤ d :=
      (MvPolynomial.totalDegree_shift_sub_le (v 0) Q).trans (by omega)
    obtain ⟨c, hc⟩ := mvPoly_iterDeriv_eq_const Q' hQ' (fun j => v j.succ) w
    refine ⟨c, ?_⟩
    -- Express both the `(d + 1)`-st and `d`-th sums via `iterAddDeriv` on `MvPolynomial.shift`.
    have hderiv := iterAddDeriv_eq_sum_powerset (G := ι → R) (A := MvPolynomial ι R) v
      (fun u => MvPolynomial.shift u Q) w
    have hderiv' := iterAddDeriv_eq_sum_powerset (G := ι → R) (A := MvPolynomial ι R)
      (fun j => v j.succ) (fun u => MvPolynomial.shift u Q') w
    have hfun : fwdDiff (v 0) (fun u => MvPolynomial.shift u Q) =
        fun u => MvPolynomial.shift u Q' := by
      funext u
      dsimp only [fwdDiff]
      rw [hsh_add]
      exact (map_sub (MvPolynomial.shift u) (MvPolynomial.shift (v 0) Q) Q).symm
    have hlhs : ∑ I : Finset (Fin (d + 1)), (-1 : ℤ) ^ (d + 1 - #I) •
        MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (w i + ∑ j ∈ I, v j i)) Q =
        iterAddDeriv v (fun u => MvPolynomial.shift u Q) w := by
      rw [hderiv]
      refine sum_congr rfl fun I _ => congrArg ((-1 : ℤ) ^ (d + 1 - #I) • ·) ?_
      refine congrArg (fun f => MvPolynomial.aeval (R := R) f Q) (funext fun i => ?_)
      simp [Pi.add_apply, Finset.sum_apply]
    have hrhs : iterAddDeriv (fun j => v j.succ) (fun u => MvPolynomial.shift u Q') w =
        MvPolynomial.C c := by
      rw [hderiv', ← hc]
      refine sum_congr rfl fun I _ => congrArg ((-1 : ℤ) ^ (d - #I) • ·) ?_
      refine congrArg (fun f => MvPolynomial.aeval (R := R) f Q') (funext fun i => ?_)
      simp [Pi.add_apply, Finset.sum_apply]
    rw [hlhs, iterAddDeriv_succ, ← iterAddDeriv_fwdDiff, hfun, hrhs]

/-- Carry decomposition of `ZMod p` addition lifted to `ZMod m`: whenever `(v : ZMod p) = u`,
the lifted sum `((a + u).val : ZMod m)` equals `a.val + v - p * ((a.val + v) / p)`. -/
private theorem liftMod_add_eq_add_mul_div {m p : ℕ} [NeZero p] {v : ℕ} {u : ZMod p}
    (hv : (v : ZMod p) = u) (a : ZMod p) :
    ((a + u).val : ZMod m) =
      (a.val : ZMod m) + (v : ZMod m) +
        (p : ZMod m) * (-(((a.val + v) / p : ℕ) : ZMod m)) := by
  have hcast : ((a.val + v : ℕ) : ZMod p) = a + u := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, hv]
  have hmod : (a + u).val = (a.val + v) % p := by
    rw [← hcast, ZMod.val_natCast]
  have hc := congrArg (Nat.cast : ℕ → ZMod m) (Nat.mod_add_div (a.val + v) p)
  push_cast at hc
  rw [hmod]
  linear_combination hc

/-- Multiplying by `p` modulo `m = p * m'` depends only on the residue modulo `m'`. -/
private theorem mul_liftMod_castHom {m p m' : ℕ} [NeZero m] [NeZero m']
    (hmp : m = p * m') (a : ZMod m) :
    (p : ZMod m) * liftMod m' m (ZMod.castHom (hmp ▸ dvd_mul_left m' p) (ZMod m') a) =
      (p : ZMod m) * a := by
  have hm'm : m' ∣ m := hmp ▸ dvd_mul_left m' p
  have hcast : ((ZMod.castHom hm'm (ZMod m') a).val : ℕ) ≡ a.val [MOD m'] := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val,
      ← map_natCast (ZMod.castHom hm'm (ZMod m')), ZMod.natCast_zmod_val]
  have hmul : p * (ZMod.castHom hm'm (ZMod m') a).val ≡ p * a.val [MOD p * m'] :=
    Nat.ModEq.mul_left' p hcast
  have hmul' : p * (ZMod.castHom hm'm (ZMod m') a).val ≡ p * a.val [MOD m] := by
    rwa [← hmp] at hmul
  have heq : ((p * (ZMod.castHom hm'm (ZMod m') a).val : ℕ) : ZMod m) =
      ((p * a.val : ℕ) : ZMod m) := (ZMod.natCast_eq_natCast_iff _ _ m).2 hmul'
  simpa only [liftMod, Nat.cast_mul, ZMod.natCast_zmod_val] using heq

/-- **Modulus reduction by `d` directional derivatives** (original clean-room proof after the
abstract of [LeeLovettNareddyViola2026]):
for `m = p * m'` with `p = m.minFac`, `m ≥ 2`, `m' ≥ 1`, any `P ∈ modLowDegree p m ι d`,
shifts `y : Fin d → ι → ZMod p`, and `z : ι → ZMod p`, the `d`-th iterated `ZMod p`-derivative
of `P` shifted by `z` splits as a constant `c : ZMod m` plus `p` times a polynomial
`R ∈ modLowDegree p m' ι (d * (p - 1))`. -/
theorem iterDeriv_eq_const_add_mul_modLowDegree {m p m' : ℕ}
    (hm : 2 ≤ m) (hp : p = m.minFac) (hmp : m = p * m') {ι : Type*} {d : ℕ}
    {P : (ι → ZMod p) → ZMod m} (hP : P ∈ modLowDegree p m ι d)
    (y : Fin d → ι → ZMod p) (z : ι → ZMod p) :
    ∃ (c : ZMod m) (R : (ι → ZMod p) → ZMod m'),
      R ∈ modLowDegree p m' ι (d * (p - 1)) ∧
        ∀ x : ι → ZMod p, iterAddDeriv y P (x + z) = c + (p : ZMod m) * liftMod m' m (R x) := by
  classical
  have : NeZero m := ⟨by omega⟩
  have hp_prime : p.Prime := hp ▸ Nat.minFac_prime (by omega)
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  have : NeZero m' := ⟨by
    rintro rfl
    rw [mul_zero] at hmp
    omega⟩
  have hp2 : 2 ≤ p := hp_prime.two_le
  obtain ⟨Q, hQ, hQx⟩ := mem_modLowDegree_iff.1 hP
  -- Lift the subset-sum shifts to `ℕ` and interpolate the modular carry at each coordinate.
  let v : Fin d → ι → ℕ := fun j i => (y j i).val
  let w : ι → ℕ := fun i => (z i).val
  let vI (I : Finset (Fin d)) (i : ι) : ℕ := w i + ∑ j ∈ I, v j i
  let uI (I : Finset (Fin d)) (i : ι) : ZMod p := z i + ∑ j ∈ I, y j i
  have huI_cast (I : Finset (Fin d)) (i : ι) : (vI I i : ZMod p) = uI I i := by
    simp [vI, uI, w, v]
  let carryMap (I : Finset (Fin d)) (i : ι) (a : ZMod p) : ZMod m :=
    -(((a.val + vI I i) / p : ℕ) : ZMod m)
  choose H hHdeg hHeval using fun I i =>
    exists_poly_eval_eq_of_le_minFac (m := m) (p := p) hp.le (carryMap I i)
  let A (I : Finset (Fin d)) (i : ι) : MvPolynomial ι (ZMod m) :=
    MvPolynomial.X i + MvPolynomial.C (vI I i : ZMod m)
  let B (I : Finset (Fin d)) (i : ι) : MvPolynomial ι (ZMod m) :=
    Polynomial.aeval (MvPolynomial.X i) (H I i)
  have hAdeg (I : Finset (Fin d)) (i : ι) : (A I i).totalDegree ≤ p - 1 := by total_degree
  have hBdeg (I : Finset (Fin d)) (i : ι) : (B I i).totalDegree ≤ p - 1 :=
    (totalDegree_aeval_X_le i (H I i)).trans (hHdeg I i)
  -- Split each shifted evaluation into its formal shift part plus `p` times a bounded-degree term.
  choose T hTdeg hTeq using fun I : Finset (Fin d) =>
    mvPoly_aeval_add_mul_sub (p : ZMod m) (A I) (B I) (hAdeg I) (hBdeg I) Q hQ
  obtain ⟨c, hc⟩ := mvPoly_iterDeriv_eq_const Q hQ
    (fun j i => (v j i : ZMod m)) (fun i => (w i : ZMod m))
  let Rpoly : MvPolynomial ι (ZMod m) := ∑ I : Finset (Fin d), (-1 : ℤ) ^ (d - #I) • T I
  have hRpoly_deg : Rpoly.totalDegree ≤ d * (p - 1) := by total_degree
  have hm'm : m' ∣ m := hmp ▸ dvd_mul_left m' p
  let Rpoly' : MvPolynomial ι (ZMod m') := MvPolynomial.map (ZMod.castHom hm'm (ZMod m')) Rpoly
  let R : (ι → ZMod p) → ZMod m' := fun x => MvPolynomial.aeval (fun i => liftMod p m' (x i)) Rpoly'
  refine ⟨c, R, mem_modLowDegree_iff.2 ⟨Rpoly', by total_degree, fun _ => rfl⟩, fun x => ?_⟩
  -- Evaluate each subset-sum term `P(x + z + ∑_{j ∈ I} y_j)` via the carry decomposition.
  have hterm (I : Finset (Fin d)) :
      P (x + z + ∑ j ∈ I, y j) =
        MvPolynomial.aeval (fun i => liftMod p m (x i)) (MvPolynomial.aeval (A I) Q) +
          (p : ZMod m) * MvPolynomial.aeval (fun i => liftMod p m (x i)) (T I) := by
    have heval := congrArg (MvPolynomial.aeval (fun i => liftMod p m (x i))) (hTeq I)
    simp only [map_add, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply] at heval
    rw [← heval, ← hQx, MvPolynomial.comp_aeval_apply]
    refine congrArg (fun f => MvPolynomial.aeval (R := ZMod m) f Q) (funext fun i => ?_)
    have hcoord : (x + z + ∑ j ∈ I, y j) i = x i + uI I i := by
      simp [uI, Pi.add_apply, Finset.sum_apply, add_assoc]
    calc liftMod p m ((x + z + ∑ j ∈ I, y j) i)
        = ((x i + uI I i).val : ZMod m) := by rw [liftMod, hcoord]
      _ = (liftMod p m (x i) + (vI I i : ZMod m)) + (p : ZMod m) * carryMap I i (x i) :=
          liftMod_add_eq_add_mul_div (huI_cast I i) (x i)
      _ = MvPolynomial.aeval (fun j => liftMod p m (x j))
            (A I i + MvPolynomial.C (p : ZMod m) * B I i) := by
          dsimp only [A, B, liftMod]
          rw [map_add, map_mul, map_add, MvPolynomial.aeval_X, ← Polynomial.aeval_algHom_apply,
            MvPolynomial.aeval_X, Polynomial.coe_aeval_eq_eval, hHeval I i (x i)]
          simp only [MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
  -- Sum over all `I ⊆ Fin d`: the formal-shift part collapses to `C c`, leaving `p * R`.
  have hformal :
      ∑ I : Finset (Fin d), (-1 : ℤ) ^ (d - #I) • MvPolynomial.aeval (A I) Q =
        MvPolynomial.C c := by
    rw [← hc]
    refine sum_congr rfl fun I _ => congrArg ((-1 : ℤ) ^ (d - #I) • ·) ?_
    refine congrArg (fun f => MvPolynomial.aeval (R := ZMod m) f Q) (funext fun i => ?_)
    simp [A, vI, w, v]
  have hR_eq : R x =
      ZMod.castHom hm'm (ZMod m') (MvPolynomial.aeval (fun i => liftMod p m (x i)) Rpoly) := by
    rw [MvPolynomial.map_aeval_eq_aeval_map (ZMod.castHom hm'm (ZMod m'))
      (ZMod.castHom hm'm (ZMod m')) rfl]
    exact congrArg (fun f => MvPolynomial.aeval (R := ZMod m') f Rpoly')
      (funext fun i => by simp only [liftMod, map_natCast])
  calc iterAddDeriv y P (x + z)
      = ∑ I : Finset (Fin d), (-1 : ℤ) ^ (d - #I) • P (x + z + ∑ j ∈ I, y j) :=
        iterAddDeriv_eq_sum_powerset y P (x + z)
    _ = MvPolynomial.aeval (fun i => liftMod p m (x i))
          (∑ I : Finset (Fin d), (-1 : ℤ) ^ (d - #I) • MvPolynomial.aeval (A I) Q) +
        (p : ZMod m) * MvPolynomial.aeval (fun i => liftMod p m (x i)) Rpoly := by
        simp_rw [Rpoly, hterm, smul_add, sum_add_distrib]
        rw [map_sum, map_sum, Finset.mul_sum]
        exact congrArg₂ (· + ·)
          (sum_congr rfl fun I _ => by rw [map_zsmul])
          (sum_congr rfl fun I _ => by rw [map_zsmul, mul_smul_comm])
    _ = c + (p : ZMod m) * liftMod m' m (R x) := by
        rw [hformal, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
          hR_eq, mul_liftMod_castHom hmp]

/-- Multiplying by `p` inside `ZMod.stdAddChar` on `ZMod (p * m')` reduces the modulus to `m'`. -/
theorem stdAddChar_mul_liftMod {m p m' : ℕ} [NeZero m] [NeZero m']
    (hmp : m = p * m') (a : ZMod m') :
    ZMod.stdAddChar ((p : ZMod m) * liftMod m' m a) = ZMod.stdAddChar a := by
  have hnat : (p : ZMod m) * liftMod m' m a = (((p * a.val : ℕ) : ℤ) : ZMod m) := by
    rw [liftMod, Int.cast_natCast, Nat.cast_mul]
  have ha_int : (((a.val : ℕ) : ℤ) : ZMod m') = a := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hp_ne : (p : ℂ) ≠ 0 := by
    have hmpos : 0 < m := NeZero.pos m
    have hp_pos : 0 < p := by
      by_contra h
      have hp0 : p = 0 := by omega
      rw [hp0, zero_mul] at hmp
      omega
    exact_mod_cast hp_pos.ne'
  have hm'ne : (m' : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m'
  conv_lhs => rw [hnat]
  conv_rhs => rw [← ha_int]
  rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, hmp]
  congr 1
  push_cast
  field_simp

end Cslib.Probability.ModCompositePolyPRG
