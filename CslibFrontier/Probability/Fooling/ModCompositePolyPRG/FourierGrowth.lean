/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.Data.BitString.ZModSpace
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Data.Nat.Prime.Basic
import CslibFrontier.Foundations.Algebra.Group.AddChar
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Algebra
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier growth bounds for low-degree modular polynomials

Clean-room formalization of the Fourier growth bounds for low-degree modular polynomials
following the public ECCC TR26-251 abstract of Lee, Lovett, Nareddy, and Viola
[LeeLovettNareddyViola2026] (internal paper theorem/lemma numbering is not verified against the
primary PDF): for every modulus `m ≥ 2` (prime or composite), alphabet size `2 ≤ r ≤ m.minFac`,
degree `d : ℕ`, level `k : ℕ`, and degree-`≤ d` polynomial `P : (ι → ZMod r) → ZMod m`, the
complex phase function `x ↦ ZMod.stdAddChar (P x)` satisfies the `L_{1,k}` Fourier growth bound

```
  ∑ α with #(fourierSupport α) = k, ‖zmodFourierCoeff r (fun x => ZMod.stdAddChar (P x)) α‖
    ≤ (2 ^ (2 * m ^ 2 * d)) ^ k.
```

In particular, on the Boolean cube (`r = 2`), every `P ∈ lowDegree (ZMod m) (Fin n) d` has
level-`k` Fourier `L_1` norm at most `(2 ^ (2 * m ^ 2 * d)) ^ k`, independent of `n`.

## Proof architecture

1. **Short-interval interpolation** (`exists_poly_eval_eq_of_le_minFac`): when `p ≤ m.minFac`,
   every difference `a - b` of distinct elements of `{0, …, p - 1}` is coprime to `m`, hence a
   unit in `ZMod m`, so Lagrange interpolation represents every map `ZMod p → ZMod m` by a
   polynomial of degree at most `p - 1`.
2. **Modulus reduction via `d`-th iterated derivatives**
   (`iterDeriv_eq_const_add_mul_modLowDegree`):
   for `m = p * m'` with `p = m.minFac`, the `d`-th iterated `ZMod p`-derivative of
   `P ∈ modLowDegree p m ι d` splits into a constant plus `p` times a polynomial in
   `modLowDegree p m' ι (d * (p - 1))`, reducing the phase modulus from `m` to `m' = m / p`.
3. **One-step derivative-graded Fourier growth** (`levelOneNorm_step_le`): decomposing
   `L_{1,k}(F) ^ 2` by the support intersection `I = supp(α) ∩ supp(β)`, bounding each `I`-slice by
   the geometric mean of its `L_1` marginal `T_I ^ 2` and the restricted disjoint-support derivative
   bound `((r - 1) ^ |I| * (2 B) ^ (k - |I|)) ^ 2`, and summing via
   `∑_{|I| = j} T_I = C(k, j) L_{1,k}(F)` yields `L_{1,k}(F) ≤ ((r - 1) + 2 B) ^ k`.
4. **Domain reduction for Fourier growth** (`levelOneNorm_domain_reduction`): embedding `ZMod r`
   into `ZMod p` via the truncated coordinate map `φ(u) = u` (`u < r`) / `0` (`u ≥ r`) with a
   random `ZMod r`-shift gives
   `L_{1,k}(Poly(r, m, d)) ≤ (p (r - 1))^k L_{1,k}(Poly(p, m, d(p - 1)))`.
5. **Strong induction on `m`** (`levelOneNorm_modLowDegree_le`, `levelOneNorm_bool_lowDegree_le`):
   combines the prime base case, modulus reduction, and domain reduction with the invariant
   `B(p, m, d) ≤ 2 ^ (2 * m * (m / p) * d)` and `B(r, m, d) ≤ 2 ^ (2 * m ^ 2 * d)`.

## Main definitions

* `Cslib.Probability.ModCompositePolyPRG.liftMod`: canonical integer lift `ZMod r → ZMod m`.
* `Cslib.Probability.ModCompositePolyPRG.modLowDegree`: degree-`≤ d` functions
  `(ι → ZMod r) → ZMod m`.
* `Cslib.Probability.ModCompositePolyPRG.iterDeriv`: `k`-th iterated directional derivative.
* `Cslib.Probability.ModCompositePolyPRG.zmodChi`,
  `Cslib.Probability.ModCompositePolyPRG.zmodFourierCoeff`,
  `Cslib.Probability.ModCompositePolyPRG.fourierSupport`,
  `Cslib.Probability.ModCompositePolyPRG.levelOneNorm`: complex Fourier analysis and level-`k`
  `L_1` norm over `(ι → ZMod r)`.

## Main results

* `Cslib.Probability.ModCompositePolyPRG.exists_poly_eval_eq_of_le_minFac`: short-interval
  interpolation over `ZMod m`.
* `Cslib.Probability.ModCompositePolyPRG.comp_coordwise_mem_modLowDegree`: coordinatewise
  alphabet lifting multiplies degree by at most `p - 1`.
* `Cslib.Probability.ModCompositePolyPRG.iterDeriv_eq_const_add_mul_modLowDegree`: modulus
  reduction by `d` directional derivatives.
* `Cslib.Probability.ModCompositePolyPRG.levelOneNorm_step_le`: one-step derivative-graded
  Fourier growth bound.
* `Cslib.Probability.ModCompositePolyPRG.levelOneNorm_modLowDegree_le`: general `L_{1,k}`
  Fourier growth bound.
* `Cslib.Probability.ModCompositePolyPRG.levelOneNorm_bool_lowDegree_le`: Boolean-cube
  specialization for `lowDegree (ZMod m) ι d`.

## References

* [C. H. Lee, S. Lovett, T. Nareddy, E. Viola, *Pseudorandom Bits for Low-Degree Modular
  Polynomials*][LeeLovettNareddyViola2026], ECCC TR26-251 (2026).
-/

public section

namespace Cslib.Probability.ModCompositePolyPRG

open Finset Cslib.BitString
open scoped BigOperators

/-! ### 1. Modular low-degree polynomials and short-interval interpolation -/

/-- Canonical integer lift `ZMod r → ZMod m` sending `a` to `(a.val : ZMod m)`. -/
@[expose] def liftMod (r m : ℕ) (a : ZMod r) : ZMod m :=
  (a.val : ZMod m)

@[simp] theorem liftMod_self (m : ℕ) [NeZero m] (a : ZMod m) : liftMod m m a = a :=
  ZMod.natCast_zmod_val a

@[simp] theorem liftMod_zero (r m : ℕ) : liftMod r m 0 = 0 := by
  simp [liftMod]

private theorem mvPoly_aeval_pi_apply {R : Type*} [CommRing R] {ι α : Type*}
    (f : ι → α → R) (Q : MvPolynomial ι R) (x : α) :
    MvPolynomial.aeval f Q x = MvPolynomial.aeval (fun i => f i x) Q := by
  induction Q using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, Pi.add_apply, hp, hq]
  | mul_X p i hp => simp only [map_mul, Pi.mul_apply, MvPolynomial.aeval_X, hp]

private theorem mvPoly_aeval_aeval {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {ι κ : Type*} (f : κ → S) (g : ι → MvPolynomial κ R) (Q : MvPolynomial ι R) :
    MvPolynomial.aeval f (MvPolynomial.aeval g Q) =
      MvPolynomial.aeval (fun i => MvPolynomial.aeval f (g i)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, hp]

private theorem totalDegree_X_le {R : Type*} [CommRing R] {ι : Type*} (i : ι) :
    (MvPolynomial.X i : MvPolynomial ι R).totalDegree ≤ 1 := by
  rw [MvPolynomial.X]
  exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)

private theorem totalDegree_map_le {R S : Type*} [CommRing R] [CommRing S] {ι : Type*}
    (φ : R →+* S) (Q : MvPolynomial ι R) :
    (MvPolynomial.map φ Q).totalDegree ≤ Q.totalDegree := by
  classical
  conv_lhs => rw [Q.as_sum, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun s hs => ?_
  rw [MvPolynomial.map_monomial]
  exact (MvPolynomial.totalDegree_monomial_le s (φ (Q.coeff s))).trans
    (MvPolynomial.le_totalDegree hs)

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

theorem mem_modLowDegree_iff {r m : ℕ} {ι : Type*} {d : ℕ} {P : (ι → ZMod r) → ZMod m} :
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

theorem modLowDegree_mono {r m : ℕ} {ι : Type*} {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    modLowDegree r m ι d₁ ≤ modLowDegree r m ι d₂ := by
  intro P hP
  obtain ⟨Q, hQ, hQx⟩ := mem_modLowDegree_iff.1 hP
  exact mem_modLowDegree_iff.2 ⟨Q, hQ.trans h, hQx⟩

theorem const_mem_modLowDegree (r m : ℕ) (ι : Type*) (d : ℕ) (c : ZMod m) :
    (fun _ : ι → ZMod r => c) ∈ modLowDegree r m ι d :=
  mem_modLowDegree_iff.2 ⟨MvPolynomial.C c, by simp, fun _ => by simp⟩

theorem modLowDegree_zero_const {r m : ℕ} {ι : Type*} {P : (ι → ZMod r) → ZMod m}
    (hP : P ∈ modLowDegree r m ι 0) : ∃ c : ZMod m, ∀ x, P x = c := by
  obtain ⟨Q, hQ, hQx⟩ := mem_modLowDegree_iff.1 hP
  refine ⟨Q.coeff 0, fun x => ?_⟩
  rw [← hQx x, MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (Nat.eq_zero_of_le_zero hQ)]
  simp

private theorem liftMod_bitEquiv_symm (m : ℕ) (b : Bool) :
    liftMod 2 m (bitEquiv.symm b) = bitVal (ZMod m) b := by
  cases b
  · simp [liftMod, bitVal]
  · change (((1 : ZMod 2).val : ℕ) : ZMod m) = 1
    rw [show (1 : ZMod 2).val = 1 from rfl, Nat.cast_one]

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
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    refine ⟨Q, hQ, fun x => ?_⟩
    rw [mvPoly_aeval_pi_apply]
    exact congrArg (fun f => MvPolynomial.aeval (R := ZMod m) f Q)
      (funext fun i => (bitVal_bitEquiv m (x i)).symm)
  · rintro ⟨Q, hQ, hQx⟩
    refine ⟨Q, hQ, funext fun y => ?_⟩
    have hy := hQx (toZModSpace ι y)
    rw [LinearEquiv.symm_apply_apply] at hy
    rw [← hy, mvPoly_aeval_pi_apply]
    exact congrArg (fun f => MvPolynomial.aeval (R := ZMod m) f Q)
      (funext fun i => (liftMod_bitEquiv_symm m (y i)).symm)

/-- Any positive integer strictly below `m.minFac` is coprime to `m`. -/
private theorem coprime_of_pos_of_lt_minFac {m k : ℕ} (hk0 : 0 < k) (hkm : k < m.minFac) :
    Nat.Coprime k m := by
  by_contra h
  have hg_ne : Nat.gcd k m ≠ 1 := h
  have hp : (Nat.gcd k m).minFac.Prime := Nat.minFac_prime hg_ne
  have hdvd_g : (Nat.gcd k m).minFac ∣ Nat.gcd k m := Nat.minFac_dvd _
  have hdvd_k : (Nat.gcd k m).minFac ∣ k := hdvd_g.trans (Nat.gcd_dvd_left k m)
  have hdvd_m : (Nat.gcd k m).minFac ∣ m := hdvd_g.trans (Nat.gcd_dvd_right k m)
  have hle_k : (Nat.gcd k m).minFac ≤ k := Nat.le_of_dvd hk0 hdvd_k
  have hm_le : m.minFac ≤ (Nat.gcd k m).minFac := Nat.minFac_le_of_dvd hp.two_le hdvd_m
  omega

/-- Distinct elements of `{0, …, p - 1}` have unit difference in `ZMod m` when `p ≤ m.minFac`. -/
private theorem isUnit_sub_natCast_of_le_minFac {m p : ℕ} [NeZero p]
    (hpm : p ≤ m.minFac) {a b : ZMod p} (hab : a ≠ b) :
    IsUnit ((a.val : ZMod m) - (b.val : ZMod m)) := by
  have hval_ne : a.val ≠ b.val := fun h => hab ((ZMod.val_injective p) h)
  have ha : a.val < p := ZMod.val_lt a
  have hb : b.val < p := ZMod.val_lt b
  rcases lt_or_gt_of_ne hval_ne with hlt | hgt
  · have hcop : Nat.Coprime (b.val - a.val) m := coprime_of_pos_of_lt_minFac (by omega) (by omega)
    have hu : IsUnit (((b.val - a.val : ℕ) : ZMod m)) := (ZMod.isUnit_iff_coprime _ m).2 hcop
    have heq : (a.val : ZMod m) - (b.val : ZMod m) = -(((b.val - a.val : ℕ) : ZMod m)) := by
      rw [Nat.cast_sub hlt.le, neg_sub]
    rw [heq]
    exact hu.neg
  · have hcop : Nat.Coprime (a.val - b.val) m := coprime_of_pos_of_lt_minFac (by omega) (by omega)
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
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have hterm (b : ZMod p) :
        (Polynomial.C (invDiff a b) * (Polynomial.X - Polynomial.C (b.val : ZMod m))).natDegree ≤
          1 := by
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_C, zero_add]
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le Polynomial.natDegree_X_le ?_)
      simp
    have hsum_le :
        ∑ b ∈ univ.erase a,
            (Polynomial.C (invDiff a b) * (Polynomial.X - Polynomial.C (b.val : ZMod m))).natDegree
          ≤ ∑ _b ∈ univ.erase a, (1 : ℕ) :=
      sum_le_sum fun b _ => hterm b
    calc ∑ b ∈ univ.erase a,
          (Polynomial.C (invDiff a b) * (Polynomial.X - Polynomial.C (b.val : ZMod m))).natDegree
        ≤ ∑ _b ∈ univ.erase a, (1 : ℕ) := hsum_le
      _ = #(univ.erase a) := by simp
      _ = p - 1 := by rw [card_erase_of_mem (mem_univ a), card_univ, ZMod.card]
  have hevalL_self (a : ZMod p) : (L a).eval (a.val : ZMod m) = 1 := by
    simp only [L, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X]
    exact prod_eq_one fun b hb => hinv_mul (mem_erase.1 hb).1.symm
  have hevalL_ne {a c : ZMod p} (hca : c ≠ a) : (L a).eval (c.val : ZMod m) = 0 := by
    simp only [L, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X]
    exact prod_eq_zero (mem_erase.2 ⟨hca, mem_univ c⟩) (by simp)
  refine ⟨∑ a : ZMod p, Polynomial.C (φ a) * L a, ?_, fun c => ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun a _ => ?_
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    exact hdegL a
  · simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    rw [Finset.sum_eq_single c]
    · rw [hevalL_self, mul_one]
    · intro a _ hac
      rw [hevalL_ne hac.symm, mul_zero]
    · intro hc; exact absurd (mem_univ c) hc

private theorem totalDegree_aeval_X_le {R : Type*} [CommRing R] {ι : Type*} (i : ι)
    (H : Polynomial R) :
    (Polynomial.aeval (MvPolynomial.X i) H : MvPolynomial ι R).totalDegree ≤ H.natDegree := by
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow H, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun k hk => ?_
  rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hC : ((algebraMap R (MvPolynomial ι R)) (H.coeff k)).totalDegree = 0 := by
    change (MvPolynomial.C (H.coeff k)).totalDegree = 0
    exact MvPolynomial.totalDegree_C _
  have hpow : ((MvPolynomial.X i : MvPolynomial ι R) ^ k).totalDegree ≤ k :=
    (MvPolynomial.totalDegree_pow _ _).trans (by
      have := totalDegree_X_le (R := R) i
      simpa using Nat.mul_le_mul_left k this)
  have hk_le : k ≤ H.natDegree := Nat.le_of_lt_succ (mem_range.1 hk)
  rw [hC, zero_add]
  exact hpow.trans hk_le

private theorem totalDegree_aeval_le_mul {R : Type*} [CommRing R] {ι κ : Type*} {d k : ℕ}
    (G : ι → MvPolynomial κ R) (hG : ∀ i, (G i).totalDegree ≤ k)
    (Q : MvPolynomial ι R) (hQ : Q.totalDegree ≤ d) :
    (MvPolynomial.aeval G Q).totalDegree ≤ d * k := by
  rw [Q.as_sum, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun s hs => ?_
  rw [MvPolynomial.aeval_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hC : ((algebraMap R (MvPolynomial κ R)) (Q.coeff s)).totalDegree = 0 := by
    change (MvPolynomial.C (Q.coeff s)).totalDegree = 0
    exact MvPolynomial.totalDegree_C _
  rw [hC, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  have hsum : ∑ i ∈ s.support, (G i ^ s i).totalDegree ≤ ∑ i ∈ s.support, s i * k :=
    sum_le_sum fun i _ =>
      (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hG i))
  refine hsum.trans ?_
  rw [← sum_mul]
  exact Nat.mul_le_mul_right k ((MvPolynomial.le_totalDegree hs).trans hQ)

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
  refine mem_modLowDegree_iff.2
    ⟨MvPolynomial.aeval G Q, totalDegree_aeval_le_mul G hGdeg Q hQ, fun x => ?_⟩
  rw [← hQx (fun i => ψ i (x i)), mvPoly_aeval_aeval]
  refine congrArg (fun f => MvPolynomial.aeval (R := ZMod m) f Q) (funext fun i => ?_)
  change MvPolynomial.aeval (fun j => liftMod p m (x j)) (Polynomial.aeval (MvPolynomial.X i) (H i))
    = liftMod r m (ψ i (x i))
  rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X, Polynomial.aeval_def,
    Polynomial.eval₂_eq_eval_map, Algebra.algebraMap_self, Polynomial.map_id]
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
  have hGdeg (i : ι) : (G i).totalDegree ≤ 1 := by
    dsimp only [G]
    split_ifs
    · simp
    · exact totalDegree_X_le _
  have hQ'deg : (MvPolynomial.aeval G Q).totalDegree ≤ d := by
    simpa using totalDegree_aeval_le_mul G hGdeg Q hQ
  refine mem_modLowDegree_iff.2 ⟨MvPolynomial.aeval G Q, hQ'deg, fun x => ?_⟩
  rw [← hQx, mvPoly_aeval_aeval]
  refine congrArg (fun f => MvPolynomial.aeval (R := ZMod m) f Q) (funext fun i => ?_)
  dsimp only [G, spliceFinset]
  split_ifs <;> simp

/-! ### 2. Iterated directional derivatives and modulus reduction -/

/-- `k`-th iterated directional derivative `Δ_{y_0} ⋯ Δ_{y_{k-1}} f` on an additive group. -/
def iterDeriv {G A : Type*} [AddCommGroup G] [AddCommGroup A] :
    ∀ {k : ℕ}, (Fin k → G) → (G → A) → (G → A)
  | 0, _, f => f
  | _ + 1, y, f => iterDeriv (fun j => y j.succ) (fun x => f (x + y 0) - f x)

@[simp] theorem iterDeriv_zero {G A : Type*} [AddCommGroup G] [AddCommGroup A]
    (y : Fin 0 → G) (f : G → A) : iterDeriv y f = f := by rfl

theorem iterDeriv_succ {G A : Type*} [AddCommGroup G] [AddCommGroup A] {k : ℕ}
    (y : Fin (k + 1) → G) (f : G → A) :
    iterDeriv y f = iterDeriv (fun j => y j.succ) (fun x => f (x + y 0) - f x) := by rfl

/-- Alternating subset-sum expansion of the `k`-th iterated directional derivative. -/
theorem iterDeriv_eq_sum_powerset {G A : Type*} [AddCommGroup G] [AddCommGroup A] :
    ∀ {k : ℕ} (y : Fin k → G) (f : G → A) (x : G),
      iterDeriv y f x = ∑ I : Finset (Fin k), (-1 : ℤ) ^ (k - #I) • f (x + ∑ j ∈ I, y j)
  | 0, y, f, x => by
    have huniv : (univ : Finset (Finset (Fin 0))) = {∅} := by decide
    rw [huniv]
    simp [iterDeriv]
  | k + 1, y, f, x => by
    rw [iterDeriv_succ, iterDeriv_eq_sum_powerset]
    have hsplit : (univ : Finset (Finset (Fin (k + 1)))) =
        (univ.image fun J : Finset (Fin k) => insert 0 (J.map (Fin.succEmb k))) ∪
        (univ.image fun J : Finset (Fin k) => J.map (Fin.succEmb k)) := by
      ext I
      simp only [mem_univ, mem_union, mem_image, true_and, true_iff]
      by_cases h0 : (0 : Fin (k + 1)) ∈ I
      · left
        refine ⟨(I.erase 0).preimage (Fin.succEmb k) (Set.injOn_of_injective (Fin.succEmb k).inj'),
          ?_⟩
        ext a
        refine a.cases ?_ ?_
        · simp [h0]
        · intro j; simp [Fin.succEmb]
      · right
        refine ⟨I.preimage (Fin.succEmb k) (Set.injOn_of_injective (Fin.succEmb k).inj'), ?_⟩
        ext a
        refine a.cases ?_ ?_
        · simp [h0]
        · intro j; simp [Fin.succEmb]
    have hdisj : Disjoint
        (univ.image fun J : Finset (Fin k) => insert 0 (J.map (Fin.succEmb k)))
        (univ.image fun J : Finset (Fin k) => J.map (Fin.succEmb k)) := by
      rw [Finset.disjoint_left]
      intro I h1 h2
      rcases mem_image.1 h1 with ⟨J₁, _, rfl⟩
      rcases mem_image.1 h2 with ⟨J₂, _, hEq⟩
      have h0 : (0 : Fin (k + 1)) ∈ J₂.map (Fin.succEmb k) := hEq ▸ mem_insert_self 0 _
      simp [Fin.succEmb] at h0
    have hinj1 : Function.Injective
        (fun J : Finset (Fin k) => insert (0 : Fin (k + 1)) (J.map (Fin.succEmb k))) := by
      intro J₁ J₂ hEq
      dsimp only at hEq
      ext j
      have hmem : Fin.succ j ∈ insert (0 : Fin (k + 1)) (J₁.map (Fin.succEmb k)) ↔
          Fin.succ j ∈ insert (0 : Fin (k + 1)) (J₂.map (Fin.succEmb k)) := by rw [hEq]
      simpa [Fin.succEmb] using hmem
    have hinj2 : Function.Injective (fun J : Finset (Fin k) => J.map (Fin.succEmb k)) := by
      intro J₁ J₂ hEq
      dsimp only at hEq
      ext j
      have hmem : Fin.succ j ∈ J₁.map (Fin.succEmb k) ↔ Fin.succ j ∈ J₂.map (Fin.succEmb k) := by
        rw [hEq]
      simpa [Fin.succEmb] using hmem
    rw [hsplit, sum_union hdisj, sum_image (fun _ _ _ _ h => hinj1 h),
      sum_image (fun _ _ _ _ h => hinj2 h)]
    simp_rw [smul_sub, sum_sub_distrib]
    rw [sub_eq_add_neg]
    congr 1
    · refine sum_congr rfl fun J _ => ?_
      have h0not : (0 : Fin (k + 1)) ∉ J.map (Fin.succEmb k) := by simp [Fin.succEmb]
      rw [card_insert_of_notMem h0not, card_map, Nat.add_sub_add_right,
        sum_insert h0not, sum_map]
      simp only [Fin.coe_succEmb]
      rw [add_left_comm, add_comm (y 0)]
    · rw [← sum_neg_distrib]
      refine sum_congr rfl fun J _ => ?_
      have hle : #J ≤ k := (card_le_univ J).trans (by simp)
      rw [card_map, sum_map, show k + 1 - #J = (k - #J) + 1 by omega, pow_succ, mul_neg_one,
        neg_zsmul]
      simp [Fin.coe_succEmb]

/-- Shifting a multivariate polynomial by a constant vector drops its total degree by at least
one after subtracting the original polynomial. -/
private theorem totalDegree_shift_sub_le {R : Type*} [CommRing R] {ι : Type*} {d : ℕ}
    (u : ι → R) (Q : MvPolynomial ι R) (hQ : Q.totalDegree ≤ d + 1) :
    (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (u i)) Q - Q).totalDegree ≤
      d := by
  classical
  have hpow (i : ι) (e : ℕ) :
      ((MvPolynomial.X i + MvPolynomial.C (u i)) ^ e - (MvPolynomial.X i) ^ e).totalDegree ≤
        e - 1 := by
    induction e with
    | zero => simp
    | succ e ih =>
      have hid : (MvPolynomial.X i + MvPolynomial.C (u i)) ^ (e + 1) - (MvPolynomial.X i) ^ (e + 1)
          = MvPolynomial.X i * ((MvPolynomial.X i + MvPolynomial.C (u i)) ^ e -
              (MvPolynomial.X i) ^ e) +
            MvPolynomial.C (u i) * (MvPolynomial.X i + MvPolynomial.C (u i)) ^ e := by ring
      rw [hid]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · rcases e with _ | e
        · simp
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          have hX : (MvPolynomial.X i : MvPolynomial ι R).totalDegree ≤ 1 := totalDegree_X_le i
          omega
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        refine (MvPolynomial.totalDegree_pow _ _).trans ?_
        have hlin : (MvPolynomial.X i + MvPolynomial.C (u i)).totalDegree ≤ 1 :=
          (MvPolynomial.totalDegree_add _ _).trans (max_le (totalDegree_X_le i) (by simp))
        have hmul := Nat.mul_le_mul_left e hlin
        omega
  have hprod (s : ι →₀ ℕ) (T : Finset ι) :
      (∏ i ∈ T, (MvPolynomial.X i + MvPolynomial.C (u i)) ^ s i -
        ∏ i ∈ T, (MvPolynomial.X i) ^ s i).totalDegree ≤ (∑ i ∈ T, s i) - 1 := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih =>
      rw [prod_insert ha, prod_insert ha, sum_insert ha]
      set A := (MvPolynomial.X a + MvPolynomial.C (u a)) ^ s a
      set B := (MvPolynomial.X a : MvPolynomial ι R) ^ s a
      set P := ∏ i ∈ T, (MvPolynomial.X i + MvPolynomial.C (u i)) ^ s i
      set Qp := ∏ i ∈ T, (MvPolynomial.X i : MvPolynomial ι R) ^ s i
      have hid : A * P - B * Qp = (A - B) * P + B * (P - Qp) := by ring
      rw [hid]
      have hdegP : P.totalDegree ≤ ∑ i ∈ T, s i := by
        refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
        refine sum_le_sum fun i _ => (MvPolynomial.totalDegree_pow _ _).trans ?_
        have hlin : (MvPolynomial.X i + MvPolynomial.C (u i)).totalDegree ≤ 1 :=
          (MvPolynomial.totalDegree_add _ _).trans (max_le (totalDegree_X_le i) (by simp))
        simpa using Nat.mul_le_mul_left (s i) hlin
      have hdegB : B.totalDegree ≤ s a := by
        refine (MvPolynomial.totalDegree_pow _ _).trans ?_
        simpa using Nat.mul_le_mul_left (s a) (totalDegree_X_le (R := R) a)
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · rcases Nat.eq_zero_or_pos (s a) with h0 | hpos
        · have : A - B = 0 := by simp [A, B, h0]
          simp [this]
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          have hAB : (A - B).totalDegree ≤ s a - 1 := hpow a (s a)
          have hpos' : 1 ≤ s a := hpos
          omega
      · rcases Nat.eq_zero_or_pos (∑ i ∈ T, s i) with h0 | hpos
        · have hzero : ∀ i ∈ T, s i = 0 := fun i hi =>
            Nat.eq_zero_of_le_zero (h0 ▸ single_le_sum (fun _ _ => Nat.zero_le _) hi)
          have hP1 : P = 1 := prod_eq_one fun i hi => by simp [hzero i hi]
          have hQ1 : Qp = 1 := prod_eq_one fun i hi => by simp [hzero i hi]
          simp [hP1, hQ1]
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          have hpos' : 1 ≤ ∑ i ∈ T, s i := hpos
          have hih := ih
          omega
  have hrewrite : MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (u i)) Q - Q =
      ∑ s ∈ Q.support, MvPolynomial.C (Q.coeff s) *
        (∏ i ∈ s.support, (MvPolynomial.X i + MvPolynomial.C (u i)) ^ s i -
          ∏ i ∈ s.support, (MvPolynomial.X i) ^ s i) := by
    conv_lhs => rw [Q.as_sum]
    rw [map_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq]
    change MvPolynomial.C (Q.coeff s) * _ - MvPolynomial.C (Q.coeff s) * _ = _
    rw [Finsupp.prod, Finsupp.prod, mul_sub]
  rw [hrewrite]
  refine MvPolynomial.totalDegree_finsetSum_le fun s hs => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  have hle : s.sum (fun _ n => n) ≤ d + 1 := (MvPolynomial.le_totalDegree hs).trans hQ
  exact (hprod s s.support).trans (by change (s.sum fun _ n => n) - 1 ≤ d; omega)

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
    let sh (u : ι → R) (P : MvPolynomial ι R) : MvPolynomial ι R :=
      MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (u i)) P
    have hsh_add (u₁ u₂ : ι → R) (P : MvPolynomial ι R) :
        sh (u₁ + u₂) P = sh u₁ (sh u₂ P) := by
      dsimp only [sh]
      rw [mvPoly_aeval_aeval]
      refine congrArg (fun f => MvPolynomial.aeval (R := R) f P) (funext fun i => ?_)
      simp only [Pi.add_apply, map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_C, add_assoc]
      rfl
    let Q' : MvPolynomial ι R := sh (v 0) Q - Q
    have hQ' : Q'.totalDegree ≤ d := totalDegree_shift_sub_le (v 0) Q hQ
    obtain ⟨c, hc⟩ := mvPoly_iterDeriv_eq_const Q' hQ' (fun j => v j.succ) w
    refine ⟨c, ?_⟩
    have hderiv := iterDeriv_eq_sum_powerset (G := ι → R) (A := MvPolynomial ι R) v
      (fun u => sh u Q) w
    have hderiv' := iterDeriv_eq_sum_powerset (G := ι → R) (A := MvPolynomial ι R)
      (fun j => v j.succ) (fun u => sh u Q') w
    have hfun : (fun u => sh (u + v 0) Q - sh u Q) = fun u => sh u Q' := by
      funext u
      rw [hsh_add]
      exact (map_sub (MvPolynomial.aeval fun i => MvPolynomial.X i + MvPolynomial.C (u i))
        (sh (v 0) Q) Q).symm
    have hlhs : ∑ I : Finset (Fin (d + 1)), (-1 : ℤ) ^ (d + 1 - #I) •
        MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (w i + ∑ j ∈ I, v j i)) Q =
        iterDeriv v (fun u => sh u Q) w := by
      rw [hderiv]
      refine sum_congr rfl fun I _ => congrArg ((-1 : ℤ) ^ (d + 1 - #I) • ·) ?_
      refine congrArg (fun f => MvPolynomial.aeval (R := R) f Q) (funext fun i => ?_)
      simp [Pi.add_apply, Finset.sum_apply]
    have hrhs : iterDeriv (fun j => v j.succ) (fun u => sh u Q') w = MvPolynomial.C c := by
      rw [hderiv', ← hc]
      refine sum_congr rfl fun I _ => congrArg ((-1 : ℤ) ^ (d - #I) • ·) ?_
      refine congrArg (fun f => MvPolynomial.aeval (R := R) f Q') (funext fun i => ?_)
      simp [Pi.add_apply, Finset.sum_apply]
    rw [hlhs, iterDeriv_succ, hfun, hrhs]

/-- Perturbing the inputs of a degree-`≤ d` polynomial by `p * B_i` changes the output by `p` times
a polynomial of total degree at most `d * k` when `deg A_i, deg B_i ≤ k`. -/
private theorem mvPoly_aeval_add_mul_sub {R : Type*} [CommRing R] {ι : Type*} {d k : ℕ}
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
      · have hA_pow : (A i ^ e).totalDegree ≤ e * k :=
          (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left e (hA i))
        have hCpT : (MvPolynomial.C p * T).totalDegree ≤ e * k :=
          (MvPolynomial.totalDegree_mul _ _).trans
            (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hTdeg)
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          have := hA i; nlinarith
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          have hsum := (MvPolynomial.totalDegree_add _ _).trans (max_le hA_pow hCpT)
          have := hB i; nlinarith
      · rw [pow_succ', pow_succ', hTeq]; ring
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
      · have hAa : (A a ^ s a).totalDegree ≤ s a * k :=
          (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hA a))
        have hPS : (∏ i ∈ S, A i ^ s i).totalDegree ≤ (∑ i ∈ S, s i) * k := by
          refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
          rw [sum_mul]
          exact sum_le_sum fun i _ =>
            (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hA i))
        rw [sum_insert ha, add_mul]
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
          · exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hAa hT₂deg)
          · exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hT₁deg hPS)
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_C, zero_add]
          exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hT₁deg hT₂deg)
      · rw [prod_insert ha, prod_insert ha, hT₁eq, hT₂eq]; ring
  choose Ts hTsdeg hTseq using fun s : ι →₀ ℕ => hprod s s.support
  refine ⟨∑ s ∈ Q.support, MvPolynomial.C (Q.coeff s) * Ts s, ?_, ?_⟩
  · refine MvPolynomial.totalDegree_finsetSum_le fun s hs => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    have hle : s.sum (fun _ n => n) ≤ d := (MvPolynomial.le_totalDegree hs).trans hQ
    exact (hTsdeg s).trans (Nat.mul_le_mul_right k hle)
  · conv_lhs => rw [Q.as_sum, map_sum]
    conv_rhs => arg 1; rw [Q.as_sum, map_sum]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial]
    change MvPolynomial.C (Q.coeff s) * _ = MvPolynomial.C (Q.coeff s) * _ + _
    rw [Finsupp.prod, Finsupp.prod, hTseq s]
    ring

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
theorem iterDeriv_eq_const_add_mul_modLowDegree {m p m' : ℕ} [NeZero m] [NeZero p] [NeZero m']
    (hm : 2 ≤ m) (hp : p = m.minFac) (hmp : m = p * m') {ι : Type*} {d : ℕ}
    {P : (ι → ZMod p) → ZMod m} (hP : P ∈ modLowDegree p m ι d)
    (y : Fin d → ι → ZMod p) (z : ι → ZMod p) :
    ∃ (c : ZMod m) (R : (ι → ZMod p) → ZMod m'),
      R ∈ modLowDegree p m' ι (d * (p - 1)) ∧
        ∀ x : ι → ZMod p, iterDeriv y P (x + z) = c + (p : ZMod m) * liftMod m' m (R x) := by
  classical
  have hp_prime : p.Prime := hp ▸ Nat.minFac_prime (by omega)
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hpm : p ≤ m.minFac := hp.le
  obtain ⟨Q, hQ, hQx⟩ := mem_modLowDegree_iff.1 hP
  let v : Fin d → ι → ℕ := fun j i => (y j i).val
  let w : ι → ℕ := fun i => (z i).val
  let vI (I : Finset (Fin d)) (i : ι) : ℕ := w i + ∑ j ∈ I, v j i
  let uI (I : Finset (Fin d)) (i : ι) : ZMod p := z i + ∑ j ∈ I, y j i
  have huI_cast (I : Finset (Fin d)) (i : ι) : (vI I i : ZMod p) = uI I i := by
    simp only [vI, uI, w, v, Nat.cast_add, Nat.cast_sum, ZMod.natCast_zmod_val]
  have hcarry (I : Finset (Fin d)) (i : ι) (a : ZMod p) :
      ((a + uI I i).val : ZMod m) =
        (a.val : ZMod m) + (vI I i : ZMod m) +
          (p : ZMod m) * (-(((a.val + vI I i) / p : ℕ) : ZMod m)) := by
    have hmod : (a + uI I i).val = (a.val + vI I i) % p := by
      have hcast : ((a.val + vI I i : ℕ) : ZMod p) = a + uI I i := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val, huI_cast]
      rw [← hcast, ZMod.val_natCast]
    have hdiv : (a.val + vI I i) % p + p * ((a.val + vI I i) / p) = a.val + vI I i :=
      Nat.mod_add_div (a.val + vI I i) p
    have hcast_m : (((a.val + vI I i) % p : ℕ) : ZMod m) +
        (p : ZMod m) * (((a.val + vI I i) / p : ℕ) : ZMod m) =
        (a.val : ZMod m) + (vI I i : ZMod m) := by
      have hc := congrArg (Nat.cast : ℕ → ZMod m) hdiv
      push_cast at hc
      exact hc
    rw [hmod]
    linear_combination hcast_m
  -- Interpolate the carry term on `{0, …, p - 1}` for each `(I, i)`.
  let carryMap (I : Finset (Fin d)) (i : ι) (a : ZMod p) : ZMod m :=
    -(((a.val + vI I i) / p : ℕ) : ZMod m)
  choose H hHdeg hHeval using fun I i =>
    exists_poly_eval_eq_of_le_minFac (m := m) (p := p) hpm (carryMap I i)
  let A (I : Finset (Fin d)) (i : ι) : MvPolynomial ι (ZMod m) :=
    MvPolynomial.X i + MvPolynomial.C (vI I i : ZMod m)
  let B (I : Finset (Fin d)) (i : ι) : MvPolynomial ι (ZMod m) :=
    Polynomial.aeval (MvPolynomial.X i) (H I i)
  have hAdeg (I : Finset (Fin d)) (i : ι) : (A I i).totalDegree ≤ p - 1 := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_X_le i).trans (by omega)
    · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _
  have hBdeg (I : Finset (Fin d)) (i : ι) : (B I i).totalDegree ≤ p - 1 :=
    (totalDegree_aeval_X_le i (H I i)).trans (hHdeg I i)
  choose T hTdeg hTeq using fun I : Finset (Fin d) =>
    mvPoly_aeval_add_mul_sub (p : ZMod m) (A I) (B I) (hAdeg I) (hBdeg I) Q hQ
  obtain ⟨c, hc⟩ := mvPoly_iterDeriv_eq_const Q hQ
    (fun j i => (v j i : ZMod m)) (fun i => (w i : ZMod m))
  let Rpoly : MvPolynomial ι (ZMod m) :=
    ∑ I : Finset (Fin d), (-1 : ℤ) ^ (d - #I) • T I
  have hRpoly_deg : Rpoly.totalDegree ≤ d * (p - 1) := by
    refine MvPolynomial.totalDegree_finsetSum_le fun I _ => ?_
    have hzsmul : ((-1 : ℤ) ^ (d - #I) : ℤ) • T I =
        MvPolynomial.C (((-1 : ℤ) ^ (d - #I) : ℤ) : ZMod m) * T I := by
      rw [← Int.cast_smul_eq_zsmul (ZMod m), MvPolynomial.smul_eq_C_mul]
    rw [hzsmul]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact hTdeg I
  have hm'm : m' ∣ m := hmp ▸ dvd_mul_left m' p
  let φ : ZMod m →+* ZMod m' := ZMod.castHom hm'm (ZMod m')
  let Rpoly' : MvPolynomial ι (ZMod m') := MvPolynomial.map φ Rpoly
  have hRpoly'_deg : Rpoly'.totalDegree ≤ d * (p - 1) :=
    (totalDegree_map_le φ Rpoly).trans hRpoly_deg
  let R : (ι → ZMod p) → ZMod m' := fun x => MvPolynomial.aeval (fun i => liftMod p m' (x i)) Rpoly'
  refine ⟨c, R, mem_modLowDegree_iff.2 ⟨Rpoly', hRpoly'_deg, fun _ => rfl⟩, fun x => ?_⟩
  have hR_eq : R x = φ (MvPolynomial.aeval (fun i => liftMod p m (x i)) Rpoly) := by
    have hmap (P0 : MvPolynomial ι (ZMod m)) :
        MvPolynomial.aeval (fun i => liftMod p m' (x i)) (MvPolynomial.map φ P0) =
          φ (MvPolynomial.aeval (fun i => liftMod p m (x i)) P0) := by
      induction P0 using MvPolynomial.induction_on with
      | C r => simp
      | add p₁ p₂ h1 h2 => simp only [map_add, h1, h2]
      | mul_X p₁ i h1 =>
        simp only [map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X]
        rw [h1]
        congr 1
        dsimp only [φ, liftMod]
        rw [map_natCast]
    exact hmap Rpoly
  have hterm (I : Finset (Fin d)) :
      P (x + z + ∑ j ∈ I, y j) =
        MvPolynomial.aeval (fun i => liftMod p m (x i)) (MvPolynomial.aeval (A I) Q) +
          (p : ZMod m) * MvPolynomial.aeval (fun i => liftMod p m (x i)) (T I) := by
    have heval := congrArg (MvPolynomial.aeval (fun i => liftMod p m (x i))) (hTeq I)
    simp only [map_add, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply] at heval
    rw [← heval, ← hQx, mvPoly_aeval_aeval]
    refine congrArg (fun f => MvPolynomial.aeval (R := ZMod m) f Q) (funext fun i => ?_)
    simp only [A, B, map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      Algebra.algebraMap_self, RingHom.id_apply]
    have hBval : MvPolynomial.aeval (fun j => liftMod p m (x j)) (B I i) = carryMap I i (x i) := by
      dsimp only [B]
      rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X, Polynomial.aeval_def,
        Polynomial.eval₂_eq_eval_map]
      rw [show algebraMap (ZMod m) (ZMod m) = RingHom.id (ZMod m) from rfl, Polynomial.map_id]
      exact hHeval I i (x i)
    rw [show MvPolynomial.aeval (fun j => liftMod p m (x j))
        (Polynomial.aeval (MvPolynomial.X i) (H I i)) = carryMap I i (x i) from hBval]
    have hxi : (x + z + ∑ j ∈ I, y j) i = x i + uI I i := by
      simp [uI, Pi.add_apply, Finset.sum_apply, add_assoc]
    rw [hxi, liftMod, hcarry I i (x i)]
    rfl
  rw [iterDeriv_eq_sum_powerset]
  have hsum_eq : ∑ I : Finset (Fin d), (-1 : ℤ) ^ (d - #I) • P (x + z + ∑ j ∈ I, y j) =
      MvPolynomial.aeval (fun i => liftMod p m (x i))
        (∑ I : Finset (Fin d), (-1 : ℤ) ^ (d - #I) • MvPolynomial.aeval (A I) Q) +
      (p : ZMod m) * MvPolynomial.aeval (fun i => liftMod p m (x i)) Rpoly := by
    dsimp only [Rpoly]
    simp_rw [hterm, smul_add, sum_add_distrib]
    rw [map_sum, map_sum, Finset.mul_sum]
    refine congrArg₂ (· + ·)
      (sum_congr rfl fun I _ => by rw [map_zsmul])
      (sum_congr rfl fun I _ => by rw [map_zsmul, mul_smul_comm])
  rw [hsum_eq, hR_eq, mul_liftMod_castHom hmp]
  congr 1
  have hA_eq : (∑ I : Finset (Fin d), (-1 : ℤ) ^ (d - #I) • MvPolynomial.aeval (A I) Q) =
      MvPolynomial.C c := by
    rw [← hc]
    refine sum_congr rfl fun I _ => congrArg ((-1 : ℤ) ^ (d - #I) • ·) ?_
    refine congrArg (fun f => MvPolynomial.aeval (R := ZMod m) f Q) (funext fun i => ?_)
    simp [A, vI, w, v, Nat.cast_add, Nat.cast_sum]
  rw [hA_eq, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]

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
    have : 0 < p := by
      by_contra h
      have hp0 : p = 0 := by omega
      rw [hp0, zero_mul] at hmp
      omega
    exact_mod_cast this.ne'
  have hm'ne : (m' : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m'
  conv_lhs => rw [hnat]
  conv_rhs => rw [← ha_int]
  rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, hmp]
  congr 1
  push_cast
  field_simp

/-! ### 3. Complex Fourier analysis over `(ι → ZMod r)` and `L_{1,k}` norm -/

section FourierZMod

variable {ι : Type*} [Fintype ι]

/-- Complex additive character `χ_α(x) = e_r(∑ i, α i * x i)` on `ι → ZMod r`. -/
@[expose] noncomputable def zmodChi (r : ℕ) [NeZero r] (α x : ι → ZMod r) : ℂ :=
  ZMod.stdAddChar (∑ i, α i * x i)

theorem zmodChi_zero_left (r : ℕ) [NeZero r] (x : ι → ZMod r) : zmodChi r 0 x = 1 := by
  simp [zmodChi]

theorem zmodChi_zero_right (r : ℕ) [NeZero r] (α : ι → ZMod r) : zmodChi r α 0 = 1 := by
  simp [zmodChi]

theorem zmodChi_add_right (r : ℕ) [NeZero r] (α x y : ι → ZMod r) :
    zmodChi r α (x + y) = zmodChi r α x * zmodChi r α y := by
  simp only [zmodChi, Pi.add_apply, mul_add, sum_add_distrib, AddChar.map_add_eq_mul]

theorem zmodChi_add_left (r : ℕ) [NeZero r] (α β x : ι → ZMod r) :
    zmodChi r (α + β) x = zmodChi r α x * zmodChi r β x := by
  simp only [zmodChi, Pi.add_apply, add_mul, sum_add_distrib, AddChar.map_add_eq_mul]

theorem zmodChi_neg_left (r : ℕ) [NeZero r] (α x : ι → ZMod r) :
    zmodChi r (-α) x = star (zmodChi r α x) := by
  simp only [zmodChi, Pi.neg_apply, neg_mul, sum_neg_distrib, Complex.star_def,
    AddChar.map_neg_eq_conj]

theorem zmodChi_sub_left (r : ℕ) [NeZero r] (α β x : ι → ZMod r) :
    zmodChi r (α - β) x = zmodChi r α x * star (zmodChi r β x) := by
  rw [sub_eq_add_neg, zmodChi_add_left, zmodChi_neg_left]

theorem norm_zmodChi (r : ℕ) [NeZero r] (α x : ι → ZMod r) : ‖zmodChi r α x‖ = 1 :=
  AddChar.norm_apply (ZMod.stdAddChar (N := r)) (∑ i, α i * x i)

theorem zmodChi_eq_prod (r : ℕ) [NeZero r] (α x : ι → ZMod r) :
    zmodChi r α x = ∏ i, ZMod.stdAddChar (α i * x i) :=
  AddChar.map_sum_eq_prod ZMod.stdAddChar univ _

/-- Orthogonality of `ZMod.stdAddChar` on a single coordinate. -/
theorem sum_stdAddChar_mul (r : ℕ) [NeZero r] (a : ZMod r) :
    ∑ x : ZMod r, ZMod.stdAddChar (a * x) = if a = 0 then (r : ℂ) else 0 := by
  simpa only [mul_comm a, ZMod.card, Nat.cast_ite, Nat.cast_zero] using
    AddChar.sum_mulShift a (ZMod.isPrimitive_stdAddChar r)

variable [DecidableEq ι]

/-- Character orthogonality on `ι → ZMod r`. -/
theorem sum_zmodChi (r : ℕ) [NeZero r] (α : ι → ZMod r) :
    ∑ x : ι → ZMod r, zmodChi r α x = if α = 0 then (Fintype.card (ι → ZMod r) : ℂ) else 0 := by
  have hprod : ∑ x : ι → ZMod r, zmodChi r α x =
      ∏ i : ι, ∑ a : ZMod r, ZMod.stdAddChar (α i * a) := by
    simp_rw [zmodChi_eq_prod]
    exact (Fintype.prod_sum (fun i a => ZMod.stdAddChar (α i * a))).symm
  rw [hprod]
  simp_rw [sum_stdAddChar_mul]
  by_cases hα : α = 0
  · subst hα; simp [Fintype.card_pi]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hα
    rw [ite_eq_right hα, prod_eq_zero (mem_univ i) (ite_eq_right (hi : α i ≠ 0))]

/-- Complex Fourier coefficient `f̂(α) = 𝔼_x [f(x) · conj(χ_α(x))]` on `ι → ZMod r`. -/
noncomputable def zmodFourierCoeff (r : ℕ) [NeZero r] (F : (ι → ZMod r) → ℂ)
    (α : ι → ZMod r) : ℂ :=
  (Fintype.card (ι → ZMod r) : ℂ)⁻¹ * ∑ x : ι → ZMod r, F x * star (zmodChi r α x)

theorem zmodFourierCoeff_apply (r : ℕ) [NeZero r] (F : (ι → ZMod r) → ℂ) (α : ι → ZMod r) :
    zmodFourierCoeff r F α =
      (Fintype.card (ι → ZMod r) : ℂ)⁻¹ * ∑ x : ι → ZMod r, F x * star (zmodChi r α x) := by rfl

theorem norm_zmodFourierCoeff_le (r : ℕ) [NeZero r] {F : (ι → ZMod r) → ℂ} {M : ℝ}
    (hF : ∀ x, ‖F x‖ ≤ M) (α : ι → ZMod r) : ‖zmodFourierCoeff r F α‖ ≤ M := by
  have hcard_pos : (0 : ℝ) < Fintype.card (ι → ZMod r) := by
    exact_mod_cast Fintype.card_pos
  rw [zmodFourierCoeff, norm_mul, norm_inv, Complex.norm_natCast]
  calc (Fintype.card (ι → ZMod r) : ℝ)⁻¹ * ‖∑ x : ι → ZMod r, F x * star (zmodChi r α x)‖
      ≤ (Fintype.card (ι → ZMod r) : ℝ)⁻¹ *
          ∑ x : ι → ZMod r, ‖F x * star (zmodChi r α x)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (Fintype.card (ι → ZMod r) : ℝ)⁻¹ * ∑ _x : ι → ZMod r, M := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (by positivity)
        rw [norm_mul, norm_star, norm_zmodChi, mul_one]
        exact hF x
    _ = M := by
        rw [sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_pos.ne']

/-- Fourier inversion on `ι → ZMod r`. -/
theorem sum_zmodFourierCoeff_mul_chi (r : ℕ) [NeZero r] (F : (ι → ZMod r) → ℂ)
    (x : ι → ZMod r) :
    ∑ α : ι → ZMod r, zmodFourierCoeff r F α * zmodChi r α x = F x := by
  have hcard_ne : (Fintype.card (ι → ZMod r) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp only [zmodFourierCoeff, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner (y : ι → ZMod r) :
      ∑ α : ι → ZMod r, F y * (star (zmodChi r α y) * zmodChi r α x) =
        if x = y then (Fintype.card (ι → ZMod r) : ℂ) * F y else 0 := by
    have hchi (α : ι → ZMod r) : star (zmodChi r α y) * zmodChi r α x = zmodChi r (x - y) α := by
      have hsymm (a b : ι → ZMod r) : zmodChi r a b = zmodChi r b a := by
        simp only [zmodChi]; congr 1; exact sum_congr rfl fun i _ => mul_comm _ _
      rw [hsymm α x, hsymm α y, mul_comm, ← zmodChi_sub_left]
    simp_rw [hchi, ← Finset.mul_sum, sum_zmodChi]
    by_cases hxy : x = y
    · subst hxy; simp [mul_comm]
    · have hne : x - y ≠ 0 := sub_ne_zero.2 hxy
      simp [hxy, hne]
  simp_rw [hinner]
  rw [Finset.sum_ite_eq, ite_eq_left (mem_univ x), inv_mul_cancel_left₀ hcard_ne]

/-- Parseval's identity on `ι → ZMod r`. -/
theorem sum_norm_zmodFourierCoeff_sq (r : ℕ) [NeZero r] (F : (ι → ZMod r) → ℂ) :
    ∑ α : ι → ZMod r, ‖zmodFourierCoeff r F α‖ ^ 2 =
      (Fintype.card (ι → ZMod r) : ℝ)⁻¹ * ∑ x : ι → ZMod r, ‖F x‖ ^ 2 := by
  have hC : ((∑ α : ι → ZMod r, ‖zmodFourierCoeff r F α‖ ^ 2 : ℝ) : ℂ) =
      (((Fintype.card (ι → ZMod r) : ℝ)⁻¹ * ∑ x : ι → ZMod r, ‖F x‖ ^ 2 : ℝ) : ℂ) := by
    have hsq (z : ℂ) : (‖z‖ : ℂ) ^ 2 = z * star z := by
      rw [← Complex.ofReal_pow, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    simp_rw [hsq]
    have hstep : ∑ α : ι → ZMod r, zmodFourierCoeff r F α * star (zmodFourierCoeff r F α) =
        (Fintype.card (ι → ZMod r) : ℂ)⁻¹ *
          ∑ x : ι → ZMod r, (∑ α : ι → ZMod r, zmodFourierCoeff r F α * zmodChi r α x) *
            star (F x) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine sum_congr rfl fun α _ => ?_
      have hstar_fc : star (zmodFourierCoeff r F α) =
          (Fintype.card (ι → ZMod r) : ℂ)⁻¹ *
            ∑ x : ι → ZMod r, star (F x) * zmodChi r α x := by
        rw [zmodFourierCoeff, star_mul', star_inv₀, Complex.star_def, map_natCast, map_sum]
        congr 1
        refine sum_congr rfl fun x _ => ?_
        rw [map_mul, ← Complex.star_def, star_star]
      rw [hstar_fc, ← mul_assoc, mul_comm (zmodFourierCoeff r F α), mul_assoc, Finset.mul_sum]
      congr 1
      refine sum_congr rfl fun x _ => by ring
    rw [hstep]
    congr 1
    exact sum_congr rfl fun x _ => by rw [sum_zmodFourierCoeff_mul_chi]
  exact Complex.ofReal_injective hC

omit [DecidableEq ι] in
/-- Support `{i | α i ≠ 0}` of a frequency vector `α : ι → ZMod r`. -/
@[expose] def fourierSupport {r : ℕ} (α : ι → ZMod r) : Finset ι :=
  univ.filter fun i => α i ≠ 0

omit [DecidableEq ι] in
theorem mem_fourierSupport {r : ℕ} {α : ι → ZMod r} {i : ι} :
    i ∈ fourierSupport α ↔ α i ≠ 0 := by
  simp [fourierSupport]

/-- Level-`k` `L_1` Fourier norm `L_{1,k}(F) = ∑_{|supp(α)| = k} ‖F̂(α)‖` on `ι → ZMod r`. -/
noncomputable def levelOneNorm (r : ℕ) [NeZero r] (F : (ι → ZMod r) → ℂ) (k : ℕ) : ℝ :=
  ∑ α : ι → ZMod r with #(fourierSupport α) = k, ‖zmodFourierCoeff r F α‖

theorem levelOneNorm_apply (r : ℕ) [NeZero r] (F : (ι → ZMod r) → ℂ) (k : ℕ) :
    levelOneNorm r F k =
      ∑ α : ι → ZMod r with #(fourierSupport α) = k, ‖zmodFourierCoeff r F α‖ := by rfl

theorem levelOneNorm_nonneg (r : ℕ) [NeZero r] (F : (ι → ZMod r) → ℂ) (k : ℕ) :
    0 ≤ levelOneNorm r F k :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem levelOneNorm_zero (r : ℕ) [NeZero r] (F : (ι → ZMod r) → ℂ) :
    levelOneNorm r F 0 = ‖zmodFourierCoeff r F 0‖ := by
  rw [levelOneNorm, Finset.sum_eq_single 0]
  · intro α hα hne
    have hcard : #(fourierSupport α) = 0 := (mem_filter.1 hα).2
    have hempty : fourierSupport α = ∅ := card_eq_zero.1 hcard
    exfalso
    apply hne
    funext i
    by_contra hi
    have : i ∈ fourierSupport α := mem_fourierSupport.2 hi
    rw [hempty] at this
    exact notMem_empty i this
  · intro h0
    exfalso
    apply h0
    rw [mem_filter]
    exact ⟨mem_univ 0, by simp [fourierSupport]⟩

theorem levelOneNorm_const_mul (r : ℕ) [NeZero r] (c : ℂ) (F : (ι → ZMod r) → ℂ) (k : ℕ) :
    levelOneNorm r (fun x => c * F x) k = ‖c‖ * levelOneNorm r F k := by
  simp only [levelOneNorm, Finset.mul_sum]
  refine sum_congr rfl fun α _ => ?_
  have hfc : zmodFourierCoeff r (fun x => c * F x) α = c * zmodFourierCoeff r F α := by
    simp only [zmodFourierCoeff, mul_assoc, ← Finset.mul_sum]
    ring
  rw [hfc, norm_mul]

theorem levelOneNorm_const (r : ℕ) [NeZero r] (c : ℂ) (k : ℕ) :
    levelOneNorm r (fun _ : ι → ZMod r => c) k = if k = 0 then ‖c‖ else 0 := by
  have hfc (α : ι → ZMod r) :
      zmodFourierCoeff r (fun _ => c) α = if α = 0 then c else 0 := by
    have hcard_ne : (Fintype.card (ι → ZMod r) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [zmodFourierCoeff]
    have hsum : ∑ x : ι → ZMod r, c * star (zmodChi r α x) =
        c * ∑ x : ι → ZMod r, zmodChi r (-α) x := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun x _ => by rw [zmodChi_neg_left]
    rw [hsum, sum_zmodChi]
    by_cases hα : α = 0
    · subst hα
      simp only [neg_zero, ↓reduceIte]
      rw [← mul_assoc, mul_comm _ c, mul_assoc, inv_mul_cancel₀ hcard_ne, mul_one]
    · have hneg : -α ≠ 0 := neg_ne_zero.2 hα
      simp [hα, hneg]
  rcases eq_or_ne k 0 with rfl | hk
  · rw [ite_eq_left rfl, levelOneNorm_zero, hfc 0, ite_eq_left rfl]
  · rw [ite_eq_right hk, levelOneNorm]
    refine sum_eq_zero fun α hα => ?_
    have hne : α ≠ 0 := by
      intro h0
      subst h0
      have := (mem_filter.1 hα).2
      have h0 : #(fourierSupport (0 : ι → ZMod r)) = 0 := by simp [fourierSupport]
      exact hk (h0.symm.trans this).symm
    simp [hfc α, hne]

/-! ### 4. One-step derivative-graded Fourier growth bound -/

/-- Exact product-of-Fourier-coefficients identity via averaged multiplicative derivatives:
`f̂(α) · conj(ĝ(β)) = 𝔼_y [(f(· + y) · conj(g(·)))^(α - β) · conj(χ_α(y))]`. -/
private theorem zmodFourierCoeff_mul_star_eq_avg_deriv {κ : Type*} [Fintype κ] [DecidableEq κ]
    (r : ℕ) [NeZero r] (f g : (κ → ZMod r) → ℂ) (α β : κ → ZMod r) :
    zmodFourierCoeff r f α * star (zmodFourierCoeff r g β) =
      (Fintype.card (κ → ZMod r) : ℂ)⁻¹ *
        ∑ y : κ → ZMod r,
          zmodFourierCoeff r (fun x => f (x + y) * star (g x)) (α - β) * star (zmodChi r α y) := by
  have hrhs : (Fintype.card (κ → ZMod r) : ℂ)⁻¹ *
      ∑ y : κ → ZMod r,
        zmodFourierCoeff r (fun x => f (x + y) * star (g x)) (α - β) *
          star (zmodChi r α y) =
      ((Fintype.card (κ → ZMod r) : ℂ)⁻¹ * (Fintype.card (κ → ZMod r) : ℂ)⁻¹) *
        ∑ x : κ → ZMod r, ∑ y : κ → ZMod r,
          (f (x + y) * star (zmodChi r α (x + y))) * (star (g x) * zmodChi r β x) := by
    simp only [zmodFourierCoeff]
    rw [mul_assoc]
    congr 1
    have hpull (y : κ → ZMod r) :
        (Fintype.card (κ → ZMod r) : ℂ)⁻¹ *
            (∑ x : κ → ZMod r, f (x + y) * star (g x) * star (zmodChi r (α - β) x)) *
          star (zmodChi r α y) =
        (Fintype.card (κ → ZMod r) : ℂ)⁻¹ *
          ∑ x : κ → ZMod r, (f (x + y) * star (g x) * star (zmodChi r (α - β) x) *
            star (zmodChi r α y)) := by
      rw [mul_assoc, Finset.sum_mul]
    simp_rw [hpull, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    have hchi : star (zmodChi r (α - β) x) * star (zmodChi r α y) =
        star (zmodChi r α (x + y)) * zmodChi r β x := by
      rw [zmodChi_sub_left, zmodChi_add_right, star_mul', star_mul', star_star]
      ring
    calc f (x + y) * star (g x) * star (zmodChi r (α - β) x) * star (zmodChi r α y)
        = f (x + y) * star (g x) * (star (zmodChi r (α - β) x) * star (zmodChi r α y)) := by ring
      _ = f (x + y) * star (g x) * (star (zmodChi r α (x + y)) * zmodChi r β x) := by rw [hchi]
      _ = (f (x + y) * star (zmodChi r α (x + y))) * (star (g x) * zmodChi r β x) := by ring
  rw [hrhs]
  have hshift (x : κ → ZMod r) :
      ∑ y : κ → ZMod r,
        (f (x + y) * star (zmodChi r α (x + y))) * (star (g x) * zmodChi r β x) =
      (∑ u : κ → ZMod r, f u * star (zmodChi r α u)) * (star (g x) * zmodChi r β x) := by
    rw [Finset.sum_mul]
    exact Fintype.sum_equiv (Equiv.addLeft x) _ _ fun y => rfl
  simp_rw [hshift, ← Finset.mul_sum]
  have hstar_coeff : star (zmodFourierCoeff r g β) =
      (Fintype.card (κ → ZMod r) : ℂ)⁻¹ * ∑ x : κ → ZMod r, star (g x) * zmodChi r β x := by
    rw [zmodFourierCoeff, star_mul', star_inv₀, Complex.star_def, map_natCast, map_sum]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [map_mul, ← Complex.star_def, star_star]
  rw [hstar_coeff, zmodFourierCoeff]
  ring

/-- Disjoint-support sum of `‖f̂(α)‖ * ‖ĝ(β)‖` bounded by `C(2t, t) * B ^ (2t)` via averaged
multiplicative derivatives. -/
private theorem sum_disjoint_norm_mul_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (r : ℕ) [NeZero r] (f g : (κ → ZMod r) → ℂ) {B : ℝ} (t : ℕ)
    (hderiv : ∀ y : κ → ZMod r,
      levelOneNorm r (fun x => f (x + y) * star (g x)) (2 * t) ≤ B ^ (2 * t)) :
    ∑ α : κ → ZMod r with #(fourierSupport α) = t,
      ∑ β : κ → ZMod r with
          #(fourierSupport β) = t ∧ Disjoint (fourierSupport α) (fourierSupport β),
        ‖zmodFourierCoeff r f α‖ * ‖zmodFourierCoeff r g β‖ ≤
      ((2 * t).choose t : ℝ) * B ^ (2 * t) := by
  have hcard_pos : (0 : ℝ) < Fintype.card (κ → ZMod r) := by exact_mod_cast Fintype.card_pos
  have hpt (α β : κ → ZMod r) :
      ‖zmodFourierCoeff r f α‖ * ‖zmodFourierCoeff r g β‖ ≤
        (Fintype.card (κ → ZMod r) : ℝ)⁻¹ *
          ∑ y : κ → ZMod r,
            ‖zmodFourierCoeff r (fun x => f (x + y) * star (g x)) (α - β)‖ := by
    have h := zmodFourierCoeff_mul_star_eq_avg_deriv r f g α β
    calc ‖zmodFourierCoeff r f α‖ * ‖zmodFourierCoeff r g β‖
        = ‖zmodFourierCoeff r f α * star (zmodFourierCoeff r g β)‖ := by
          rw [norm_mul, norm_star]
      _ = ‖(Fintype.card (κ → ZMod r) : ℂ)⁻¹ *
            ∑ y : κ → ZMod r,
              zmodFourierCoeff r (fun x => f (x + y) * star (g x)) (α - β) *
                star (zmodChi r α y)‖ := by rw [h]
      _ ≤ (Fintype.card (κ → ZMod r) : ℝ)⁻¹ *
            ∑ y : κ → ZMod r,
              ‖zmodFourierCoeff r (fun x => f (x + y) * star (g x)) (α - β) *
                star (zmodChi r α y)‖ := by
          rw [norm_mul, norm_inv, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ = _ := by
          congr 1
          refine sum_congr rfl fun y _ => ?_
          rw [norm_mul, norm_star, norm_zmodChi, mul_one]
  -- Swap the `y`-average outside the `(α, β)` sum.
  let Pset : Finset ((κ → ZMod r) × (κ → ZMod r)) :=
    univ.filter fun p =>
      #(fourierSupport p.1) = t ∧ #(fourierSupport p.2) = t ∧
        Disjoint (fourierSupport p.1) (fourierSupport p.2)
  have hpair_sum :
      ∑ α : κ → ZMod r with #(fourierSupport α) = t,
        ∑ β : κ → ZMod r with
            #(fourierSupport β) = t ∧ Disjoint (fourierSupport α) (fourierSupport β),
          ‖zmodFourierCoeff r f α‖ * ‖zmodFourierCoeff r g β‖ =
      ∑ p ∈ Pset, ‖zmodFourierCoeff r f p.1‖ * ‖zmodFourierCoeff r g p.2‖ := by
    have hleft :
        ∑ α : κ → ZMod r with #(fourierSupport α) = t,
          ∑ β : κ → ZMod r with
              #(fourierSupport β) = t ∧ Disjoint (fourierSupport α) (fourierSupport β),
            ‖zmodFourierCoeff r f α‖ * ‖zmodFourierCoeff r g β‖ =
        ∑ α : κ → ZMod r, ∑ β : κ → ZMod r,
          if #(fourierSupport α) = t ∧ #(fourierSupport β) = t ∧
              Disjoint (fourierSupport α) (fourierSupport β)
          then ‖zmodFourierCoeff r f α‖ * ‖zmodFourierCoeff r g β‖ else 0 := by
      simp_rw [Finset.sum_filter]
      refine sum_congr rfl fun α _ => ?_
      by_cases hα : #(fourierSupport α) = t
      · simp [hα]
      · simp [hα]
    rw [hleft, ← Fintype.sum_prod_type', Finset.sum_filter]
  rw [hpair_sum]
  calc ∑ p ∈ Pset, ‖zmodFourierCoeff r f p.1‖ * ‖zmodFourierCoeff r g p.2‖
      ≤ ∑ p ∈ Pset, (Fintype.card (κ → ZMod r) : ℝ)⁻¹ *
          ∑ y : κ → ZMod r,
            ‖zmodFourierCoeff r (fun x => f (x + y) * star (g x)) (p.1 - p.2)‖ :=
        sum_le_sum fun p _ => hpt p.1 p.2
    _ = (Fintype.card (κ → ZMod r) : ℝ)⁻¹ *
          ∑ y : κ → ZMod r, ∑ p ∈ Pset,
            ‖zmodFourierCoeff r (fun x => f (x + y) * star (g x)) (p.1 - p.2)‖ := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (Fintype.card (κ → ZMod r) : ℝ)⁻¹ *
          ∑ y : κ → ZMod r, ((2 * t).choose t : ℝ) * B ^ (2 * t) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => ?_) (by positivity)
        let G : (κ → ZMod r) → ℂ := fun x => f (x + y) * star (g x)
        have hsupp_sub {α β : κ → ZMod r}
            (hdisj : Disjoint (fourierSupport α) (fourierSupport β)) :
            fourierSupport (α - β) = fourierSupport α ∪ fourierSupport β := by
          ext i
          simp only [mem_fourierSupport, mem_union, Pi.sub_apply]
          constructor
          · intro hne
            by_contra h
            push Not at h
            rw [h.1, h.2, sub_self] at hne
            exact hne rfl
          · rintro (ha | hb)
            · have hb0 : β i = 0 := by
                by_contra hbn
                exact Finset.disjoint_left.1 hdisj (mem_fourierSupport.2 ha)
                  (mem_fourierSupport.2 hbn)
              simpa [hb0] using ha
            · have ha0 : α i = 0 := by
                by_contra han
                exact Finset.disjoint_left.1 hdisj (mem_fourierSupport.2 han)
                  (mem_fourierSupport.2 hb)
              simpa [ha0] using hb
        have hmaps : ∀ p ∈ Pset, p.1 - p.2 ∈ univ.filter (fun γ : κ → ZMod r =>
            #(fourierSupport γ) = 2 * t) := by
          intro p hp
          obtain ⟨h1, h2, hdisj⟩ := (mem_filter.1 hp).2
          rw [mem_filter]
          refine ⟨mem_univ _, ?_⟩
          rw [hsupp_sub hdisj, card_union_of_disjoint hdisj, h1, h2, two_mul]
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        calc ∑ γ with #(fourierSupport γ) = 2 * t,
              ∑ p ∈ Pset with p.1 - p.2 = γ, ‖zmodFourierCoeff r G (p.1 - p.2)‖
            = ∑ γ with #(fourierSupport γ) = 2 * t,
                (#(Pset.filter fun p => p.1 - p.2 = γ) : ℝ) * ‖zmodFourierCoeff r G γ‖ := by
              refine sum_congr rfl fun γ _ => ?_
              have hcongr : ∑ p ∈ Pset with p.1 - p.2 = γ, ‖zmodFourierCoeff r G (p.1 - p.2)‖ =
                  ∑ _p ∈ Pset with _p.1 - _p.2 = γ, ‖zmodFourierCoeff r G γ‖ :=
                sum_congr rfl fun p hp => by rw [(mem_filter.1 hp).2]
              rw [hcongr, sum_const, nsmul_eq_mul]
          _ ≤ ∑ γ with #(fourierSupport γ) = 2 * t,
                ((2 * t).choose t : ℝ) * ‖zmodFourierCoeff r G γ‖ := by
              refine sum_le_sum fun γ hγ => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              have hγ_card : #(fourierSupport γ) = 2 * t := (mem_filter.1 hγ).2
              have hcard_fiber : #(Pset.filter fun p => p.1 - p.2 = γ) ≤ (2 * t).choose t := by
                have hinj : Set.InjOn (fun p : (κ → ZMod r) × (κ → ZMod r) => fourierSupport p.1)
                    ↑(Pset.filter fun p => p.1 - p.2 = γ) := by
                  intro p₁ hp₁ p₂ hp₂ hEq
                  rw [mem_coe, mem_filter] at hp₁ hp₂
                  obtain ⟨h1₁, _, hdisj₁⟩ := (mem_filter.1 hp₁.1).2
                  obtain ⟨h1₂, _, hdisj₂⟩ := (mem_filter.1 hp₂.1).2
                  have hsub₁ := hp₁.2
                  have hsub₂ := hp₂.2
                  have hrec (p : (κ → ZMod r) × (κ → ZMod r))
                      (hdisj : Disjoint (fourierSupport p.1) (fourierSupport p.2))
                      (hsub : p.1 - p.2 = γ) (i : κ) :
                      p.1 i = (if i ∈ fourierSupport p.1 then γ i else 0) ∧
                      p.2 i = (if i ∈ fourierSupport p.1 then 0 else -γ i) := by
                    by_cases hi : i ∈ fourierSupport p.1
                    · have h20 : p.2 i = 0 := by
                        by_contra h2n
                        exact Finset.disjoint_left.1 hdisj hi (mem_fourierSupport.2 h2n)
                      have hγi : γ i = p.1 i := by rw [← hsub, Pi.sub_apply, h20, sub_zero]
                      simp [hi, h20, hγi]
                    · have h10 : p.1 i = 0 := by
                        by_contra h1n
                        exact hi (mem_fourierSupport.2 h1n)
                      have hγi : γ i = -p.2 i := by rw [← hsub, Pi.sub_apply, h10, zero_sub]
                      simp [hi, h10, hγi]
                  have hEq' : fourierSupport p₁.1 = fourierSupport p₂.1 := hEq
                  ext i
                  · rw [(hrec p₁ hdisj₁ hsub₁ i).1, (hrec p₂ hdisj₂ hsub₂ i).1, hEq']
                  · rw [(hrec p₁ hdisj₁ hsub₁ i).2, (hrec p₂ hdisj₂ hsub₂ i).2, hEq']
                have hmaps_pow : ∀ p ∈ Pset.filter (fun p => p.1 - p.2 = γ),
                    fourierSupport p.1 ∈ (fourierSupport γ).powersetCard t := by
                  intro p hp
                  rw [mem_filter] at hp
                  obtain ⟨h1, _, hdisj⟩ := (mem_filter.1 hp.1).2
                  rw [mem_powersetCard, ← hp.2, hsupp_sub hdisj]
                  exact ⟨subset_union_left, h1⟩
                calc #(Pset.filter fun p => p.1 - p.2 = γ)
                    ≤ #((fourierSupport γ).powersetCard t) :=
                      Finset.card_le_card_of_injOn _ hmaps_pow hinj
                  _ = (#(fourierSupport γ)).choose t := card_powersetCard _ _
                  _ = (2 * t).choose t := by rw [hγ_card]
              exact_mod_cast hcard_fiber
          _ = ((2 * t).choose t : ℝ) * levelOneNorm r G (2 * t) := by
              rw [levelOneNorm, Finset.mul_sum]
          _ ≤ ((2 * t).choose t : ℝ) * B ^ (2 * t) :=
              mul_le_mul_of_nonneg_left (hderiv y) (by positivity)
    _ = ((2 * t).choose t : ℝ) * B ^ (2 * t) := by
        rw [sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_pos.ne']

/-- Fourier coefficient of `F` factored through fixing coordinates `I` and taking Fourier
transform on the complement `{i // i ∉ I}`. -/
private theorem zmodFourierCoeff_eq_avg_splice (r : ℕ) [NeZero r] (F : (ι → ZMod r) → ℂ)
    (I : Finset ι) (α : ι → ZMod r) :
    zmodFourierCoeff r F α =
      (Fintype.card (I → ZMod r) : ℂ)⁻¹ *
        ∑ z : I → ZMod r,
          zmodFourierCoeff r (fun x' : {i // i ∉ I} → ZMod r => F (spliceFinset I z x'))
            (fun j => α j.val) * star (zmodChi r (fun i : I => α i.val) z) := by
  let e : (I → ZMod r) × ({i // i ∉ I} → ZMod r) ≃ (ι → ZMod r) :=
    { toFun p := spliceFinset I p.1 p.2
      invFun x := (fun i => x i.val, fun j => x j.val)
      left_inv p := by
        ext i
        · simp [spliceFinset, i.property]
        · simp [spliceFinset, i.property]
      right_inv x := by
        funext i
        dsimp only [spliceFinset]
        split_ifs <;> rfl }
  have hcard : Fintype.card (ι → ZMod r) =
      Fintype.card (I → ZMod r) * Fintype.card ({i // i ∉ I} → ZMod r) := by
    rw [← Fintype.card_prod, Fintype.card_congr e]
  have hchi (z : I → ZMod r) (x' : {i // i ∉ I} → ZMod r) :
      zmodChi r α (spliceFinset I z x') =
        zmodChi r (fun i : I => α i.val) z * zmodChi r (fun j : {i // i ∉ I} => α j.val) x' := by
    simp only [zmodChi, ← AddChar.map_add_eq_mul]
    congr 1
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ I) (fun i => α i * spliceFinset I z x' i)]
    congr 1
    · refine Finset.sum_congr (by ext x; simp) fun (i : {x // x ∈ I}) _ => ?_
      simp [spliceFinset, i.property]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp [spliceFinset, j.property]
  rw [zmodFourierCoeff, hcard, Nat.cast_mul, mul_inv]
  rw [← Fintype.sum_equiv e (fun p => F (spliceFinset I p.1 p.2) *
      star (zmodChi r α (spliceFinset I p.1 p.2)))
    (fun x => F x * star (zmodChi r α x)) (fun _ => rfl)]
  rw [Fintype.sum_prod_type, mul_assoc, Finset.mul_sum]
  simp_rw [zmodFourierCoeff, hchi, star_mul']
  refine congrArg _ (sum_congr rfl fun z _ => ?_)
  rw [Finset.mul_sum]
  conv_rhs => rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
  refine sum_congr rfl fun x' _ => ?_
  ring

private theorem choose_two_mul_le_four_pow (t : ℕ) : ((2 * t).choose t : ℝ) ≤ (4 : ℝ) ^ t := by
  have hnat : (2 * t).choose t ≤ 2 ^ (2 * t) := by
    have hsum := Nat.sum_range_choose (2 * t)
    calc (2 * t).choose t
        ≤ ∑ m ∈ range (2 * t + 1), (2 * t).choose m :=
          single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))
      _ = 2 ^ (2 * t) := hsum
  have h4 : (2 : ℝ) ^ (2 * t) = (4 : ℝ) ^ t := by
    rw [pow_mul]
    norm_num
  exact_mod_cast (hnat.trans_eq (by rw [pow_mul]; norm_num))

/-- **One-step derivative-graded Fourier growth bound**: if every restricted multiplicative
derivative `(x' ↦ F(splice I z (x' + y)) · conj(F(splice I w x')))` on `{i // i ∉ I}` has
level-`2t` `L_1` norm at most `B ^ (2t)` (for `B ≥ 0`), then `F` satisfies
`L_{1,k}(F) ≤ ((r - 1) + 2 * B) ^ k`. -/
theorem levelOneNorm_step_le (r : ℕ) [NeZero r] (F : (ι → ZMod r) → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hderiv : ∀ (I : Finset ι) (z w : I → ZMod r) (y : {i // i ∉ I} → ZMod r) (t : ℕ),
      levelOneNorm r (fun x' => F (spliceFinset I z (x' + y)) * star (F (spliceFinset I w x')))
        (2 * t) ≤ B ^ (2 * t))
    (k : ℕ) :
    levelOneNorm r F k ≤ ((r - 1 : ℝ) + 2 * B) ^ k := by
  have hr1 : (0 : ℝ) ≤ (r : ℝ) - 1 := by
    have : 1 ≤ r := NeZero.pos r
    have : (1 : ℝ) ≤ r := by exact_mod_cast this
    linarith
  set L : ℝ := levelOneNorm r F k
  have hL_nonneg : 0 ≤ L := levelOneNorm_nonneg r F k
  -- Decompose `L^2` by `I = fourierSupport α ∩ fourierSupport β`.
  let S (I : Finset ι) : ℝ :=
    ∑ α : ι → ZMod r with #(fourierSupport α) = k,
      ∑ β : ι → ZMod r with
          #(fourierSupport β) = k ∧ fourierSupport α ∩ fourierSupport β = I,
        ‖zmodFourierCoeff r F α‖ * ‖zmodFourierCoeff r F β‖
  let T (I : Finset ι) : ℝ :=
    ∑ α : ι → ZMod r with #(fourierSupport α) = k ∧ I ⊆ fourierSupport α,
      ‖zmodFourierCoeff r F α‖
  have hS_nonneg (I : Finset ι) : 0 ≤ S I :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hT_nonneg (I : Finset ι) : 0 ≤ T I := sum_nonneg fun _ _ => norm_nonneg _
  -- Bound 1: `S I ≤ (T I)^2`.
  have hbound1 (I : Finset ι) : S I ≤ T I ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
    have hrewrite : S I =
        ∑ α : ι → ZMod r with #(fourierSupport α) = k ∧ I ⊆ fourierSupport α,
          ∑ β : ι → ZMod r with
              #(fourierSupport β) = k ∧ fourierSupport α ∩ fourierSupport β = I,
            ‖zmodFourierCoeff r F α‖ * ‖zmodFourierCoeff r F β‖ := by
      simp only [S]
      rw [Finset.sum_filter, Finset.sum_filter]
      refine sum_congr rfl fun α _ => ?_
      by_cases hα : #(fourierSupport α) = k
      · by_cases hI : I ⊆ fourierSupport α
        · simp [hα, hI]
        · simp only [hα, hI, and_false, ↓reduceIte]
          refine sum_eq_zero fun β hβ => ?_
          exfalso
          have hinter := (mem_filter.1 hβ).2.2
          exact hI (hinter ▸ inter_subset_left)
      · simp [hα]
    rw [hrewrite]
    refine sum_le_sum fun α _ => ?_
    refine sum_le_sum_of_subset_of_nonneg (fun β hβ => ?_)
      (fun _ _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [mem_filter] at hβ ⊢
    exact ⟨mem_univ _, hβ.2.1, hβ.2.2 ▸ inter_subset_right⟩
  -- Bound 2: for `#I ≤ k`, `S I ≤ ((r - 1)^#I * (2 * B)^(k - #I))^2`.
  have hbound2 (I : Finset ι) (hIk : #I ≤ k) :
      S I ≤ (((r : ℝ) - 1) ^ #I * (2 * B) ^ (k - #I)) ^ 2 := by
    let e_freq : (I → ZMod r) × ({i // i ∉ I} → ZMod r) ≃ (ι → ZMod r) :=
      { toFun p := spliceFinset I p.1 p.2
        invFun α := (fun i => α i.val, fun j => α j.val)
        left_inv p := by
          ext i
          · simp [spliceFinset, i.property]
          · simp [spliceFinset, i.property]
        right_inv α := by
          funext i
          dsimp only [spliceFinset]
          split_ifs <;> rfl }
    have hsupp_out (α : ι → ZMod r) (hIsub : I ⊆ fourierSupport α) :
        #(fourierSupport (fun j : {i // i ∉ I} => α j.val)) = #(fourierSupport α) - #I := by
      have hcard_diff : #(fourierSupport α \ I) = #(fourierSupport α) - #I :=
        card_sdiff_of_subset hIsub
      rw [← hcard_diff]
      refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
      · intro j hj
        rw [mem_sdiff, mem_fourierSupport]
        exact ⟨(mem_fourierSupport (α := fun j : {i // i ∉ I} => α j.val)).1 hj, j.property⟩
      · intro j₁ _ j₂ _ hEq; exact Subtype.ext hEq
      · intro i hi
        rw [mem_sdiff, mem_fourierSupport] at hi
        exact ⟨⟨i, hi.2⟩,
          (mem_fourierSupport (α := fun j : {i // i ∉ I} => α j.val)).2 hi.1, rfl⟩
    have hdisj_out {α β : ι → ZMod r} (hinter : fourierSupport α ∩ fourierSupport β = I) :
        Disjoint (fourierSupport (fun j : {i // i ∉ I} => α j.val))
          (fourierSupport (fun j : {i // i ∉ I} => β j.val)) := by
      rw [Finset.disjoint_left]
      intro j hjα hjβ
      have hαj : α j.val ≠ 0 :=
        (mem_fourierSupport (α := fun j : {i // i ∉ I} => α j.val)).1 hjα
      have hβj : β j.val ≠ 0 :=
        (mem_fourierSupport (α := fun j : {i // i ∉ I} => β j.val)).1 hjβ
      have hmem : j.val ∈ fourierSupport α ∩ fourierSupport β :=
        mem_inter.2 ⟨mem_fourierSupport.2 hαj, mem_fourierSupport.2 hβj⟩
      rw [hinter] at hmem
      exact j.property hmem
    have havg_norm (α : ι → ZMod r) :
        ‖zmodFourierCoeff r F α‖ ≤
          (Fintype.card (I → ZMod r) : ℝ)⁻¹ *
            ∑ z : I → ZMod r,
              ‖zmodFourierCoeff r (fun x' => F (spliceFinset I z x')) (fun j => α j.val)‖ := by
      rw [zmodFourierCoeff_eq_avg_splice r F I α, norm_mul, norm_inv, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq ?_) (by positivity)
      refine sum_congr rfl fun z _ => by rw [norm_mul, norm_star, norm_zmodChi, mul_one]
    let nzI : Finset (I → ZMod r) := univ.filter fun αI => ∀ i : I, αI i ≠ 0
    have hcard_nzI : (#nzI : ℝ) = ((r : ℝ) - 1) ^ #I := by
      have hnz : nzI = Fintype.piFinset fun _ : I => (univ.erase (0 : ZMod r)) := by
        ext αI
        simp [nzI, Fintype.mem_piFinset]
      rw [hnz, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_coe,
        card_erase_of_mem (mem_univ (0 : ZMod r)), card_univ, ZMod.card]
      have hr1_nat : 1 ≤ r := NeZero.pos r
      rw [Nat.cast_pow, Nat.cast_sub hr1_nat, Nat.cast_one]
    let t := k - #I
    -- Rewrite `S I` via `e_freq` and bound each term by `havg_norm`.
    have hSI_le : S I ≤
        ∑ αI ∈ nzI, ∑ βI ∈ nzI,
          ∑ α' : {i // i ∉ I} → ZMod r with #(fourierSupport α') = t,
            ∑ β' : {i // i ∉ I} → ZMod r with
                #(fourierSupport β') = t ∧ Disjoint (fourierSupport α') (fourierSupport β'),
              ((Fintype.card (I → ZMod r) : ℝ)⁻¹ *
                ∑ z : I → ZMod r, ‖zmodFourierCoeff r (fun x' => F (spliceFinset I z x')) α'‖) *
              ((Fintype.card (I → ZMod r) : ℝ)⁻¹ *
                ∑ w : I → ZMod r, ‖zmodFourierCoeff r (fun x' => F (spliceFinset I w x')) β'‖) := by
      -- Map `(α, β)` via `e_freq.symm`.
      have hsum_α : S I =
          ∑ p : (I → ZMod r) × ({i // i ∉ I} → ZMod r),
            ∑ q : (I → ZMod r) × ({i // i ∉ I} → ZMod r),
              if #(fourierSupport (e_freq p)) = k ∧ #(fourierSupport (e_freq q)) = k ∧
                  fourierSupport (e_freq p) ∩ fourierSupport (e_freq q) = I
              then ‖zmodFourierCoeff r F (e_freq p)‖ * ‖zmodFourierCoeff r F (e_freq q)‖
              else 0 := by
        simp only [S, Finset.sum_filter]
        rw [← Fintype.sum_equiv e_freq _ _ (fun _ => rfl)]
        refine sum_congr rfl fun p _ => ?_
        rw [← Fintype.sum_equiv e_freq _ _ (fun _ => rfl)]
        by_cases hp : #(fourierSupport (e_freq p)) = k
        · simp [hp]
        · simp [hp]
      rw [hsum_α, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have hrhs_filt :
          ∑ αI ∈ nzI, ∑ βI ∈ nzI,
            ∑ α' : {i // i ∉ I} → ZMod r with #(fourierSupport α') = t,
              ∑ β' : {i // i ∉ I} → ZMod r with
                  #(fourierSupport β') = t ∧ Disjoint (fourierSupport α') (fourierSupport β'),
                ((Fintype.card (I → ZMod r) : ℝ)⁻¹ *
                  ∑ z : I → ZMod r, ‖zmodFourierCoeff r (fun x' => F (spliceFinset I z x')) α'‖) *
                ((Fintype.card (I → ZMod r) : ℝ)⁻¹ *
                  ∑ w : I → ZMod r, ‖zmodFourierCoeff r (fun x' => F (spliceFinset I w x')) β'‖) =
          ∑ αI : I → ZMod r, ∑ βI : I → ZMod r,
            if (∀ i : I, αI i ≠ 0) ∧ (∀ i : I, βI i ≠ 0) then
              ∑ α' : {i // i ∉ I} → ZMod r with #(fourierSupport α') = t,
                ∑ β' : {i // i ∉ I} → ZMod r with
                    #(fourierSupport β') = t ∧ Disjoint (fourierSupport α') (fourierSupport β'),
                  ((Fintype.card (I → ZMod r) : ℝ)⁻¹ *
                    ∑ z : I → ZMod r, ‖zmodFourierCoeff r (fun x' => F (spliceFinset I z x')) α'‖) *
                  ((Fintype.card (I → ZMod r) : ℝ)⁻¹ *
                    ∑ w : I → ZMod r, ‖zmodFourierCoeff r (fun x' => F (spliceFinset I w x')) β'‖)
            else 0 := by
        simp_rw [nzI, Finset.sum_filter]
        refine sum_congr rfl fun αI _ => ?_
        by_cases hαI : ∀ i : I, αI i ≠ 0
        · simp [hαI]
        · simp only [hαI, ↓reduceIte, false_and, sum_const_zero]
      rw [hrhs_filt]
      refine sum_le_sum fun αI _ => ?_
      rw [Finset.sum_comm]
      refine sum_le_sum fun βI _ => ?_
      by_cases hαI : ∀ i : I, αI i ≠ 0
      · by_cases hβI : ∀ i : I, βI i ≠ 0
        · rw [ite_eq_left ⟨hαI, hβI⟩]
          have hrhs_in :
              ∑ α' : {i // i ∉ I} → ZMod r with #(fourierSupport α') = t,
                ∑ β' : {i // i ∉ I} → ZMod r with
                    #(fourierSupport β') = t ∧ Disjoint (fourierSupport α') (fourierSupport β'),
                  ((Fintype.card (I → ZMod r) : ℝ)⁻¹ *
                    ∑ z : I → ZMod r, ‖zmodFourierCoeff r (fun x' => F (spliceFinset I z x')) α'‖) *
                  ((Fintype.card (I → ZMod r) : ℝ)⁻¹ *
                    ∑ w : I → ZMod r, ‖zmodFourierCoeff r (fun x' => F (spliceFinset I w x')) β'‖) =
              ∑ α' : {i // i ∉ I} → ZMod r, ∑ β' : {i // i ∉ I} → ZMod r,
                if #(fourierSupport α') = t ∧ #(fourierSupport β') = t ∧
                    Disjoint (fourierSupport α') (fourierSupport β') then
                  ((Fintype.card (I → ZMod r) : ℝ)⁻¹ *
                    ∑ z : I → ZMod r, ‖zmodFourierCoeff r (fun x' => F (spliceFinset I z x')) α'‖) *
                  ((Fintype.card (I → ZMod r) : ℝ)⁻¹ *
                    ∑ w : I → ZMod r, ‖zmodFourierCoeff r (fun x' => F (spliceFinset I w x')) β'‖)
                else 0 := by
            simp_rw [Finset.sum_filter]
            refine sum_congr rfl fun α' _ => ?_
            by_cases hα' : #(fourierSupport α') = t
            · simp [hα']
            · simp only [hα', ↓reduceIte, false_and, sum_const_zero]
          rw [hrhs_in]
          refine sum_le_sum fun α' _ => sum_le_sum fun β' _ => ?_
          split_ifs with hcond hcond'
          · obtain ⟨_, _, _⟩ := hcond
            have h1 := havg_norm (e_freq (αI, α'))
            have h2 := havg_norm (e_freq (βI, β'))
            have hα'_eq : (fun j : {i // i ∉ I} => e_freq (αI, α') j.val) = α' := by
              funext j; simp [e_freq, spliceFinset, j.property]
            have hβ'_eq : (fun j : {i // i ∉ I} => e_freq (βI, β') j.val) = β' := by
              funext j; simp [e_freq, spliceFinset, j.property]
            rw [hα'_eq] at h1
            rw [hβ'_eq] at h2
            exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          · exfalso
            obtain ⟨h1, h2, hinter⟩ := hcond
            have hα'_eq : (fun j : {i // i ∉ I} => e_freq (αI, α') j.val) = α' := by
              funext j; simp [e_freq, spliceFinset, j.property]
            have hβ'_eq : (fun j : {i // i ∉ I} => e_freq (βI, β') j.val) = β' := by
              funext j; simp [e_freq, spliceFinset, j.property]
            have hc1 : #(fourierSupport α') = t := by
              rw [← hα'_eq, hsupp_out _ ((le_of_eq hinter.symm).trans inter_subset_left), h1]
            have hc2 : #(fourierSupport β') = t := by
              rw [← hβ'_eq, hsupp_out _ ((le_of_eq hinter.symm).trans inter_subset_right), h2]
            have hd : Disjoint (fourierSupport α') (fourierSupport β') := by
              rw [← hα'_eq, ← hβ'_eq]
              exact hdisj_out hinter
            exact hcond' ⟨hc1, hc2, hd⟩
          · positivity
          · exact le_rfl
        · simp only [hβI, and_false, ↓reduceIte]
          refine sum_nonpos fun α' _ => sum_nonpos fun β' _ => ?_
          split_ifs with hcond
          · exfalso
            obtain ⟨i, hi⟩ := not_forall.1 hβI
            push Not at hi
            have hsub : I ⊆ fourierSupport (e_freq (βI, β')) :=
              (le_of_eq hcond.2.2.symm).trans inter_subset_right
            have hmem : i.val ∈ fourierSupport (e_freq (βI, β')) := hsub i.property
            rw [mem_fourierSupport] at hmem
            simp [e_freq, spliceFinset, i.property, hi] at hmem
          · exact le_rfl
      · simp only [hαI, false_and, ↓reduceIte]
        refine sum_nonpos fun α' _ => sum_nonpos fun β' _ => ?_
        split_ifs with hcond
        · exfalso
          obtain ⟨i, hi⟩ := not_forall.1 hαI
          push Not at hi
          have hsub : I ⊆ fourierSupport (e_freq (αI, α')) :=
            (le_of_eq hcond.2.2.symm).trans inter_subset_left
          have hmem : i.val ∈ fourierSupport (e_freq (αI, α')) := hsub i.property
          rw [mem_fourierSupport] at hmem
          simp [e_freq, spliceFinset, i.property, hi] at hmem
        · exact le_rfl
    have hcardI_pos : (0 : ℝ) < Fintype.card (I → ZMod r) := by exact_mod_cast Fintype.card_pos
    -- Pull the `z, w` averages outside and apply `sum_disjoint_norm_mul_le`.
    have hinner_le :
        ∑ α' : {i // i ∉ I} → ZMod r with #(fourierSupport α') = t,
          ∑ β' : {i // i ∉ I} → ZMod r with
              #(fourierSupport β') = t ∧ Disjoint (fourierSupport α') (fourierSupport β'),
            ((Fintype.card (I → ZMod r) : ℝ)⁻¹ *
              ∑ z : I → ZMod r, ‖zmodFourierCoeff r (fun x' => F (spliceFinset I z x')) α'‖) *
            ((Fintype.card (I → ZMod r) : ℝ)⁻¹ *
              ∑ w : I → ZMod r, ‖zmodFourierCoeff r (fun x' => F (spliceFinset I w x')) β'‖) ≤
        ((2 * t).choose t : ℝ) * B ^ (2 * t) := by
      have hswap :
          ∑ α' : {i // i ∉ I} → ZMod r with #(fourierSupport α') = t,
            ∑ β' : {i // i ∉ I} → ZMod r with
                #(fourierSupport β') = t ∧ Disjoint (fourierSupport α') (fourierSupport β'),
              ((Fintype.card (I → ZMod r) : ℝ)⁻¹ *
                ∑ z : I → ZMod r, ‖zmodFourierCoeff r (fun x' => F (spliceFinset I z x')) α'‖) *
              ((Fintype.card (I → ZMod r) : ℝ)⁻¹ *
                ∑ w : I → ZMod r, ‖zmodFourierCoeff r (fun x' => F (spliceFinset I w x')) β'‖) =
          (Fintype.card (I → ZMod r) : ℝ)⁻¹ * ∑ z : I → ZMod r,
            (Fintype.card (I → ZMod r) : ℝ)⁻¹ * ∑ w : I → ZMod r,
              ∑ α' : {i // i ∉ I} → ZMod r with #(fourierSupport α') = t,
                ∑ β' : {i // i ∉ I} → ZMod r with
                    #(fourierSupport β') = t ∧ Disjoint (fourierSupport α') (fourierSupport β'),
                  ‖zmodFourierCoeff r (fun x' => F (spliceFinset I z x')) α'‖ *
                    ‖zmodFourierCoeff r (fun x' => F (spliceFinset I w x')) β'‖ := by
        let Qset : Finset (({i // i ∉ I} → ZMod r) × ({i // i ∉ I} → ZMod r)) :=
          univ.filter fun p =>
            #(fourierSupport p.1) = t ∧ #(fourierSupport p.2) = t ∧
              Disjoint (fourierSupport p.1) (fourierSupport p.2)
        have hpair (h : ({i // i ∉ I} → ZMod r) → ({i // i ∉ I} → ZMod r) → ℝ) :
            ∑ α' : {i // i ∉ I} → ZMod r with #(fourierSupport α') = t,
              ∑ β' : {i // i ∉ I} → ZMod r with
                  #(fourierSupport β') = t ∧ Disjoint (fourierSupport α') (fourierSupport β'),
                h α' β' =
            ∑ p ∈ Qset, h p.1 p.2 := by
          have h1 :
              ∑ α' : {i // i ∉ I} → ZMod r with #(fourierSupport α') = t,
                ∑ β' : {i // i ∉ I} → ZMod r with
                    #(fourierSupport β') = t ∧ Disjoint (fourierSupport α') (fourierSupport β'),
                  h α' β' =
              ∑ α' : {i // i ∉ I} → ZMod r, ∑ β' : {i // i ∉ I} → ZMod r,
                if #(fourierSupport α') = t ∧ #(fourierSupport β') = t ∧
                    Disjoint (fourierSupport α') (fourierSupport β')
                then h α' β' else 0 := by
            simp_rw [Finset.sum_filter]
            refine sum_congr rfl fun α' _ => ?_
            by_cases hα' : #(fourierSupport α') = t <;> simp [hα']
          rw [h1, ← Fintype.sum_prod_type', Finset.sum_filter]
        rw [hpair]
        simp_rw [hpair]
        have hrhs :
            (Fintype.card (I → ZMod r) : ℝ)⁻¹ * ∑ z : I → ZMod r,
              (Fintype.card (I → ZMod r) : ℝ)⁻¹ * ∑ w : I → ZMod r,
                ∑ p ∈ Qset,
                  ‖zmodFourierCoeff r (fun x' => F (spliceFinset I z x')) p.1‖ *
                    ‖zmodFourierCoeff r (fun x' => F (spliceFinset I w x')) p.2‖ =
            ∑ p ∈ Qset,
              ((Fintype.card (I → ZMod r) : ℝ)⁻¹ *
                ∑ z : I → ZMod r, ‖zmodFourierCoeff r (fun x' => F (spliceFinset I z x')) p.1‖) *
              ((Fintype.card (I → ZMod r) : ℝ)⁻¹ *
                ∑ w : I → ZMod r,
                  ‖zmodFourierCoeff r (fun x' => F (spliceFinset I w x')) p.2‖) := by
          have hinner_w (z : I → ZMod r) :
              ∑ w : I → ZMod r, ∑ p ∈ Qset,
                ‖zmodFourierCoeff r (fun x' => F (spliceFinset I z x')) p.1‖ *
                  ‖zmodFourierCoeff r (fun x' => F (spliceFinset I w x')) p.2‖ =
              ∑ p ∈ Qset, ∑ w : I → ZMod r,
                ‖zmodFourierCoeff r (fun x' => F (spliceFinset I z x')) p.1‖ *
                  ‖zmodFourierCoeff r (fun x' => F (spliceFinset I w x')) p.2‖ :=
            Finset.sum_comm
          have hmul_eq (p : ({i // i ∉ I} → ZMod r) × ({i // i ∉ I} → ZMod r)) :
              (Fintype.card (I → ZMod r) : ℝ)⁻¹ * ∑ z : I → ZMod r,
                (Fintype.card (I → ZMod r) : ℝ)⁻¹ * ∑ w : I → ZMod r,
                  ‖zmodFourierCoeff r (fun x' => F (spliceFinset I z x')) p.1‖ *
                    ‖zmodFourierCoeff r (fun x' => F (spliceFinset I w x')) p.2‖ =
              ((Fintype.card (I → ZMod r) : ℝ)⁻¹ *
                ∑ z : I → ZMod r, ‖zmodFourierCoeff r (fun x' => F (spliceFinset I z x')) p.1‖) *
              ((Fintype.card (I → ZMod r) : ℝ)⁻¹ *
                ∑ w : I → ZMod r,
                  ‖zmodFourierCoeff r (fun x' => F (spliceFinset I w x')) p.2‖) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
            refine sum_congr rfl fun z _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            conv_rhs => rw [Finset.mul_sum, Finset.mul_sum]
            refine sum_congr rfl fun w _ => by ring
          have hpull :
              (Fintype.card (I → ZMod r) : ℝ)⁻¹ * ∑ z : I → ZMod r,
                (Fintype.card (I → ZMod r) : ℝ)⁻¹ * ∑ w : I → ZMod r,
                  ∑ p ∈ Qset,
                    ‖zmodFourierCoeff r (fun x' => F (spliceFinset I z x')) p.1‖ *
                      ‖zmodFourierCoeff r (fun x' => F (spliceFinset I w x')) p.2‖ =
              ∑ p ∈ Qset,
                (Fintype.card (I → ZMod r) : ℝ)⁻¹ * ∑ z : I → ZMod r,
                  (Fintype.card (I → ZMod r) : ℝ)⁻¹ * ∑ w : I → ZMod r,
                    ‖zmodFourierCoeff r (fun x' => F (spliceFinset I z x')) p.1‖ *
                      ‖zmodFourierCoeff r (fun x' => F (spliceFinset I w x')) p.2‖ := by
            have h1 (z : I → ZMod r) :
                (Fintype.card (I → ZMod r) : ℝ)⁻¹ * ∑ w : I → ZMod r,
                  ∑ p ∈ Qset,
                    ‖zmodFourierCoeff r (fun x' => F (spliceFinset I z x')) p.1‖ *
                      ‖zmodFourierCoeff r (fun x' => F (spliceFinset I w x')) p.2‖ =
                ∑ p ∈ Qset, (Fintype.card (I → ZMod r) : ℝ)⁻¹ * ∑ w : I → ZMod r,
                  ‖zmodFourierCoeff r (fun x' => F (spliceFinset I z x')) p.1‖ *
                    ‖zmodFourierCoeff r (fun x' => F (spliceFinset I w x')) p.2‖ := by
              rw [hinner_w z, Finset.mul_sum]
            simp_rw [h1]
            rw [Finset.sum_comm, Finset.mul_sum]
          exact hpull.trans (sum_congr rfl fun p _ => hmul_eq p)
        exact hrhs.symm
      rw [hswap]
      calc (Fintype.card (I → ZMod r) : ℝ)⁻¹ * ∑ z : I → ZMod r,
            (Fintype.card (I → ZMod r) : ℝ)⁻¹ * ∑ w : I → ZMod r,
              ∑ α' : {i // i ∉ I} → ZMod r with #(fourierSupport α') = t,
                ∑ β' : {i // i ∉ I} → ZMod r with
                    #(fourierSupport β') = t ∧ Disjoint (fourierSupport α') (fourierSupport β'),
                  ‖zmodFourierCoeff r (fun x' => F (spliceFinset I z x')) α'‖ *
                    ‖zmodFourierCoeff r (fun x' => F (spliceFinset I w x')) β'‖
          ≤ (Fintype.card (I → ZMod r) : ℝ)⁻¹ * ∑ z : I → ZMod r,
              (Fintype.card (I → ZMod r) : ℝ)⁻¹ * ∑ w : I → ZMod r,
                ((2 * t).choose t : ℝ) * B ^ (2 * t) := by
            refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ =>
              mul_le_mul_of_nonneg_left (sum_le_sum fun w _ => ?_) (by positivity))
              (by positivity)
            exact sum_disjoint_norm_mul_le r
              (fun x' => F (spliceFinset I z x')) (fun x' => F (spliceFinset I w x')) t
              (fun y => hderiv I z w y t)
        _ = ((2 * t).choose t : ℝ) * B ^ (2 * t) := by
            simp only [sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcardI_pos.ne']
    calc S I
        ≤ ∑ _αI ∈ nzI, ∑ _βI ∈ nzI, ((2 * t).choose t : ℝ) * B ^ (2 * t) :=
          hSI_le.trans (sum_le_sum fun _ _ => sum_le_sum fun _ _ => hinner_le)
      _ = (#nzI : ℝ) ^ 2 * (((2 * t).choose t : ℝ) * B ^ (2 * t)) := by
          simp [sum_const, nsmul_eq_mul, sq]; ring
      _ ≤ (((r : ℝ) - 1) ^ #I) ^ 2 * ((4 : ℝ) ^ t * B ^ (2 * t)) := by
          rw [hcard_nzI]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (choose_two_mul_le_four_pow t) (by positivity)) (by positivity)
      _ = (((r : ℝ) - 1) ^ #I * (2 * B) ^ (k - #I)) ^ 2 := by
          change (((r : ℝ) - 1) ^ #I) ^ 2 * ((4 : ℝ) ^ t * B ^ (2 * t)) =
            (((r : ℝ) - 1) ^ #I * (2 * B) ^ t) ^ 2
          have h4 : (4 : ℝ) ^ t * B ^ (2 * t) = ((2 * B) ^ t) ^ 2 := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 t]
            have h2 : ((2 : ℝ) ^ (t * 2)) = (4 : ℝ) ^ t := by rw [mul_comm, pow_mul]; norm_num
            rw [h2]
          rw [h4, ← mul_pow]
  -- Geometric mean of Bound 1 and Bound 2 for every `#I ≤ k`.
  have hgeom (I : Finset ι) (hIk : #I ≤ k) :
      S I ≤ T I * (((r : ℝ) - 1) ^ #I * (2 * B) ^ (k - #I)) := by
    set U : ℝ := ((r : ℝ) - 1) ^ #I * (2 * B) ^ (k - #I)
    have hU : 0 ≤ U := by positivity
    have hsq : S I ^ 2 ≤ (T I * U) ^ 2 := by
      rw [sq, mul_pow]
      exact mul_le_mul (hbound1 I) (hbound2 I hIk) (hS_nonneg I) (sq_nonneg _)
    have hTU : 0 ≤ T I * U := mul_nonneg (hT_nonneg I) hU
    nlinarith [hS_nonneg I]
  -- Partition `L^2` over `I = fourierSupport α ∩ fourierSupport β` with `#I ≤ k`.
  have hLsq : L ^ 2 = ∑ j ∈ range (k + 1), ∑ I : Finset ι with #I = j, S I := by
    dsimp only [L]
    rw [sq, levelOneNorm, Finset.sum_mul_sum]
    have hpart :
        ∑ α : ι → ZMod r with #(fourierSupport α) = k,
          ∑ β : ι → ZMod r with #(fourierSupport β) = k,
            ‖zmodFourierCoeff r F α‖ * ‖zmodFourierCoeff r F β‖ =
        ∑ I : Finset ι with #I ≤ k, S I := by
      symm
      simp only [S]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun α hα => ?_
      have hα_card : #(fourierSupport α) = k := (mem_filter.1 hα).2
      have hmaps : ∀ β ∈ univ.filter (fun β : ι → ZMod r => #(fourierSupport β) = k),
          fourierSupport α ∩ fourierSupport β ∈ univ.filter (fun I : Finset ι => #I ≤ k) := by
        intro β _
        rw [mem_filter]
        exact ⟨mem_univ _, (card_le_card inter_subset_left).trans_eq hα_card⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine sum_congr rfl fun I _ => ?_
      refine sum_congr (by ext β; simp) fun _ _ => rfl
    rw [hpart]
    have hmaps_j : ∀ I ∈ univ.filter (fun I : Finset ι => #I ≤ k),
        #I ∈ range (k + 1) := fun I hI => mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hI).2)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_j]
    refine sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := Nat.le_of_lt_succ (mem_range.1 hj)
    refine sum_congr
      (by
        ext I
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hjk, h⟩⟩)
      fun _ _ => rfl
  -- Exact sum of `T I` over `#I = j`: `∑_{|I| = j} T I = C(k, j) * L`.
  have hsumT (j : ℕ) : ∑ I : Finset ι with #I = j, T I = (k.choose j : ℝ) * L := by
    simp only [T]
    have hswap :
        ∑ I : Finset ι with #I = j,
          ∑ α : ι → ZMod r with #(fourierSupport α) = k ∧ I ⊆ fourierSupport α,
            ‖zmodFourierCoeff r F α‖ =
        ∑ α : ι → ZMod r with #(fourierSupport α) = k,
          ∑ I : Finset ι with #I = j ∧ I ⊆ fourierSupport α,
            ‖zmodFourierCoeff r F α‖ := by
      have hlhs :
          ∑ I : Finset ι with #I = j,
            ∑ α : ι → ZMod r with #(fourierSupport α) = k ∧ I ⊆ fourierSupport α,
              ‖zmodFourierCoeff r F α‖ =
          ∑ I : Finset ι, ∑ α : ι → ZMod r,
            if #I = j ∧ #(fourierSupport α) = k ∧ I ⊆ fourierSupport α
            then ‖zmodFourierCoeff r F α‖ else 0 := by
        simp_rw [Finset.sum_filter]
        refine sum_congr rfl fun I _ => ?_
        by_cases hI : #I = j <;> simp [hI]
      have hrhs :
          ∑ α : ι → ZMod r with #(fourierSupport α) = k,
            ∑ I : Finset ι with #I = j ∧ I ⊆ fourierSupport α,
              ‖zmodFourierCoeff r F α‖ =
          ∑ α : ι → ZMod r, ∑ I : Finset ι,
            if #I = j ∧ #(fourierSupport α) = k ∧ I ⊆ fourierSupport α
            then ‖zmodFourierCoeff r F α‖ else 0 := by
        simp_rw [Finset.sum_filter]
        refine sum_congr rfl fun α _ => ?_
        by_cases hα : #(fourierSupport α) = k <;> simp [hα]
      rw [hlhs, hrhs, Finset.sum_comm]
    rw [hswap]
    dsimp only [L]
    rw [levelOneNorm, Finset.mul_sum]
    refine sum_congr rfl fun α hα => ?_
    have hα_card : #(fourierSupport α) = k := (mem_filter.1 hα).2
    have hset : (univ.filter fun I : Finset ι => #I = j ∧ I ⊆ fourierSupport α) =
        (fourierSupport α).powersetCard j := by
      ext I; simp [mem_powersetCard, and_comm]
    rw [hset, sum_const, card_powersetCard, hα_card, nsmul_eq_mul]
  -- Combine via binomial expansion.
  have hLsq_le : L ^ 2 ≤ L * ((r - 1 : ℝ) + 2 * B) ^ k := by
    rw [hLsq]
    calc ∑ j ∈ range (k + 1), ∑ I : Finset ι with #I = j, S I
        ≤ ∑ j ∈ range (k + 1), ∑ I : Finset ι with #I = j,
            T I * (((r : ℝ) - 1) ^ j * (2 * B) ^ (k - j)) := by
          refine sum_le_sum fun j hj => sum_le_sum fun I hI => ?_
          have hIj : #I = j := (mem_filter.1 hI).2
          have hjk : j ≤ k := Nat.le_of_lt_succ (mem_range.1 hj)
          simpa only [hIj] using hgeom I (hIj ▸ hjk)
      _ = ∑ j ∈ range (k + 1),
            ((k.choose j : ℝ) * L) * (((r : ℝ) - 1) ^ j * (2 * B) ^ (k - j)) := by
          refine sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_mul, hsumT j]
      _ = L * ∑ j ∈ range (k + 1),
            ((r : ℝ) - 1) ^ j * (2 * B) ^ (k - j) * (k.choose j : ℝ) := by
          rw [Finset.mul_sum]
          refine sum_congr rfl fun j _ => by ring
      _ = L * ((r - 1 : ℝ) + 2 * B) ^ k := by rw [← add_pow]
  rcases hL_nonneg.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · nlinarith

/-! ### 5. Iterated modulus reduction and domain reduction for Fourier growth -/

/-- Relabelling coordinates by an equivalence preserves `levelOneNorm`. -/
private theorem levelOneNorm_comp_equiv {κ : Type*} [Fintype κ] [DecidableEq κ]
    (r : ℕ) [NeZero r] (e : ι ≃ κ) (F : (κ → ZMod r) → ℂ) (k : ℕ) :
    levelOneNorm r (fun x : ι → ZMod r => F (x ∘ e.symm)) k = levelOneNorm r F k := by
  let ef : (ι → ZMod r) ≃ (κ → ZMod r) := Equiv.arrowCongr e (Equiv.refl (ZMod r))
  have hcoeff (α : ι → ZMod r) :
      zmodFourierCoeff r (fun x => F (x ∘ e.symm)) α = zmodFourierCoeff r F (ef α) := by
    simp only [zmodFourierCoeff]
    have hcard : Fintype.card (ι → ZMod r) = Fintype.card (κ → ZMod r) := Fintype.card_congr ef
    rw [hcard]
    congr 1
    refine Fintype.sum_equiv ef _ _ fun x => ?_
    have hx : x ∘ e.symm = ef x := rfl
    rw [hx]
    congr 2
    simp only [zmodChi]
    congr 1
    exact Fintype.sum_equiv e _ _ fun i => by simp [ef]
  have hsupp (α : ι → ZMod r) : #(fourierSupport (ef α)) = #(fourierSupport α) := by
    refine Finset.card_bij (fun j _ => e.symm j) ?_ ?_ ?_
    · intro j hj
      rw [mem_fourierSupport] at hj ⊢
      simpa [ef] using hj
    · intro j₁ _ j₂ _ hEq; exact e.symm.injective hEq
    · intro i hi
      refine ⟨e i, ?_, e.symm_apply_apply i⟩
      rw [mem_fourierSupport] at hi ⊢
      simpa [ef] using hi
  simp only [levelOneNorm, Finset.sum_filter]
  exact Fintype.sum_equiv ef
    (fun α =>
      if #(fourierSupport α) = k then ‖zmodFourierCoeff r (fun x => F (x ∘ e.symm)) α‖ else 0)
    (fun β => if #(fourierSupport β) = k then ‖zmodFourierCoeff r F β‖ else 0)
    fun α => by rw [hcoeff α, hsupp α]

private theorem iterDeriv_cast {G A : Type*} [AddCommGroup G] [AddCommGroup A] {k₁ k₂ : ℕ}
    (h : k₁ = k₂) (y : Fin k₁ → G) (f : G → A) (x : G) :
    iterDeriv (y ∘ finCongr h.symm) f x = iterDeriv y f x := by
  subst h
  rfl

/-- `iterDeriv` is linear in its function argument and commutes with directional differences. -/
theorem iterDeriv_sub_shift {G A : Type*} [AddCommGroup G] [AddCommGroup A] :
    ∀ {k : ℕ} (y : Fin k → G) (v : G) (f : G → A) (x : G),
      iterDeriv y f (x + v) - iterDeriv y f x = iterDeriv (Fin.cons v y) f x
  | 0, y, v, f, x => by
    simp [iterDeriv]
  | k + 1, y, v, f, x => by
    rw [iterDeriv_succ, iterDeriv_succ, iterDeriv_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [iterDeriv_sub_shift (fun j => y j.succ) v (fun u => f (u + y 0) - f u) x]
    rw [iterDeriv_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [iterDeriv_eq_sum_powerset, iterDeriv_eq_sum_powerset]
    refine sum_congr rfl fun I _ => ?_
    congr 1
    have hswap_xy : (x + ∑ j ∈ I, y j.succ) + y 0 + v = (x + ∑ j ∈ I, y j.succ) + v + y 0 := by
      abel
    rw [hswap_xy]
    abel

/-- **Modulus reduction for Fourier growth** (original clean-room proof after the abstract of
[LeeLovettNareddyViola2026]):
for `m = p * m'` (`2 ≤ m`, `p = m.minFac`, `1 ≤ m'`), if every
`R ∈ modLowDegree p m' κ (d * (p - 1))` (over any finite coordinate type `κ`) satisfies
`levelOneNorm p (fun x => ZMod.stdAddChar (R x)) k ≤ B₀ ^ k` with `1 ≤ B₀`, then every
`P ∈ modLowDegree p m ι d` satisfies
`levelOneNorm p (fun x => ZMod.stdAddChar (P x)) k ≤ (2 ^ d * p * B₀) ^ k`. -/
theorem levelOneNorm_modulus_reduction {m p m' : ℕ} [NeZero m] [NeZero p] [NeZero m']
    (hm : 2 ≤ m) (hp : p = m.minFac) (hmp : m = p * m') {d : ℕ} {B₀ : ℝ} (hB₀ : 1 ≤ B₀)
    (hbase : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (R : (κ → ZMod p) → ZMod m'),
      R ∈ modLowDegree p m' κ (d * (p - 1)) → ∀ k,
        levelOneNorm p (fun x => ZMod.stdAddChar (R x)) k ≤ B₀ ^ k)
    {ι : Type} [Fintype ι] [DecidableEq ι] {P : (ι → ZMod p) → ZMod m}
    (hP : P ∈ modLowDegree p m ι d) (k : ℕ) :
    levelOneNorm p (fun x => ZMod.stdAddChar (P x)) k ≤ (2 ^ d * (p : ℝ) * B₀) ^ k := by
  have hp_prime : p.Prime := hp ▸ Nat.minFac_prime (by omega)
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_prime.two_le
  -- Inductive bound `C t = 2 ^ t * B₀ + (2 ^ t - 1) * (p - 1)` above `d`-th derivatives.
  let C (t : ℕ) : ℝ := 2 ^ t * B₀ + (2 ^ t - 1) * ((p : ℝ) - 1)
  have hC_nonneg (t : ℕ) : 0 ≤ C t := by
    have h1 : (1 : ℝ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
    dsimp only [C]
    nlinarith
  have hC_succ (t : ℕ) : ((p : ℝ) - 1) + 2 * C t = C (t + 1) := by
    dsimp only [C]
    rw [pow_succ']
    ring
  have hind : ∀ t ≤ d, ∀ (I : Finset ι) (y : Fin (d - t) → ι → ZMod p)
      (z : ι → ZMod p) (w : I → ZMod p) (k : ℕ),
      levelOneNorm p (fun x' : {i // i ∉ I} → ZMod p =>
        ZMod.stdAddChar (iterDeriv y P (spliceFinset I w x' + z))) k ≤ (C t) ^ k := by
    intro t
    induction t with
    | zero =>
      intro _ I y z w k
      have hC0 : C 0 = B₀ := by simp [C]
      rw [hC0]
      obtain ⟨c, R, hR, hReq⟩ :=
        iterDeriv_eq_const_add_mul_modLowDegree hm hp hmp hP y z
      have hfun : (fun x' : {i // i ∉ I} → ZMod p =>
          ZMod.stdAddChar (iterDeriv y P (spliceFinset I w x' + z))) =
          fun x' => ZMod.stdAddChar c * ZMod.stdAddChar (R (spliceFinset I w x')) := by
        funext x'
        rw [hReq, AddChar.map_add_eq_mul, stdAddChar_mul_liftMod hmp]
      rw [hfun, levelOneNorm_const_mul, AddChar.norm_apply, one_mul]
      exact hbase {i // i ∉ I} (fun x' => R (spliceFinset I w x'))
        (spliceFinset_mem_modLowDegree I w hR) k
    | succ t ih =>
      intro ht I y z w k
      rw [← hC_succ t]
      refine levelOneNorm_step_le p _ (hC_nonneg t) (fun J u₁ u₂ δ s => ?_) k
      -- Collapse the nested restriction `I` then `J` into a single restriction on `I' = I ∪ J`.
      let I' : Finset ι := I ∪ J.map (Function.Embedding.subtype _)
      let eComp : {j : {i // i ∉ I} // j ∉ J} ≃ {i : ι // i ∉ I'} :=
        { toFun a := ⟨a.val.val, by
            simp only [I', mem_union, mem_map, Function.Embedding.subtype_apply, not_or, not_exists,
              not_and]
            refine ⟨a.val.property, fun b hb hEq => a.property (Subtype.ext hEq ▸ hb)⟩⟩
          invFun b := ⟨⟨b.val, fun hI => b.property (mem_union_left _ hI)⟩, fun hJ =>
            b.property (mem_union_right _ (mem_map.2 ⟨⟨b.val, _⟩, hJ, rfl⟩))⟩
          left_inv a := by ext; rfl
          right_inv b := by ext; rfl }
      let w' : I' → ZMod p := fun i =>
        if hI : i.val ∈ I then w ⟨i.val, hI⟩
        else u₂ ⟨⟨i.val, hI⟩, by
          have hi := i.property
          simp only [I', mem_union, hI, false_or, mem_map, Function.Embedding.subtype_apply] at hi
          rcases hi with ⟨b, hb, hEq⟩
          have hb' : b = ⟨i.val, hI⟩ := Subtype.ext hEq
          exact hb' ▸ hb⟩
      let Δy : ι → ZMod p := fun i =>
        if hI : i ∈ I then 0
        else if hJ : (⟨i, hI⟩ : {i // i ∉ I}) ∈ J then u₁ ⟨⟨i, hI⟩, hJ⟩ - u₂ ⟨⟨i, hI⟩, hJ⟩
        else δ ⟨⟨i, hI⟩, hJ⟩
      have hsplice2 (x'' : {j : {i // i ∉ I} // j ∉ J} → ZMod p) :
          spliceFinset I w (spliceFinset J u₂ x'') = spliceFinset I' w' (x'' ∘ eComp.symm) := by
        funext i
        dsimp only [spliceFinset, w', eComp, Function.comp_apply]
        by_cases hI : i ∈ I
        · have hI' : i ∈ I' := mem_union_left _ hI
          simp [hI, hI']
        · by_cases hJ : (⟨i, hI⟩ : {i // i ∉ I}) ∈ J
          · have hI' : i ∈ I' := mem_union_right _ (mem_map.2 ⟨⟨i, hI⟩, hJ, rfl⟩)
            simp [hI, hJ, hI']
          · have hI' : i ∉ I' := by
              simp only [I', mem_union, hI, false_or, mem_map, Function.Embedding.subtype_apply,
                not_exists, not_and]
              intro b hb hEq
              have hb' : b = ⟨i, hI⟩ := Subtype.ext hEq
              exact hJ (hb' ▸ hb)
            simp [hI, hJ, hI']
      have hsplice1 (x'' : {j : {i // i ∉ I} // j ∉ J} → ZMod p) :
          spliceFinset I w (spliceFinset J u₁ (x'' + δ)) =
            spliceFinset I' w' (x'' ∘ eComp.symm) + Δy := by
        funext i
        rw [Pi.add_apply, ← hsplice2 x'']
        dsimp only [spliceFinset, Δy]
        by_cases hI : i ∈ I
        · simp [hI]
        · by_cases hJ : (⟨i, hI⟩ : {i // i ∉ I}) ∈ J
          · simp [hI, hJ]
          · simp [hI, hJ, Pi.add_apply]
      have hlen : d - (t + 1) + 1 = d - t := by omega
      let y' : Fin (d - t) → ι → ZMod p := (Fin.cons Δy y) ∘ finCongr hlen.symm
      have hderiv_eq (x'' : {j : {i // i ∉ I} // j ∉ J} → ZMod p) :
          ZMod.stdAddChar (iterDeriv y P (spliceFinset I w (spliceFinset J u₁ (x'' + δ)) + z)) *
            star (ZMod.stdAddChar (iterDeriv y P (spliceFinset I w (spliceFinset J u₂ x'') + z))) =
          ZMod.stdAddChar (iterDeriv y' P (spliceFinset I' w' (x'' ∘ eComp.symm) + z)) := by
        rw [Complex.star_def, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul,
          ← sub_eq_add_neg, hsplice1, hsplice2]
        congr 1
        rw [add_right_comm, iterDeriv_sub_shift]
        exact (iterDeriv_cast hlen (Fin.cons Δy y) P _).symm
      have hfun_eq :
          (fun x'' : {j : {i // i ∉ I} // j ∉ J} → ZMod p =>
            ZMod.stdAddChar (iterDeriv y P (spliceFinset I w (spliceFinset J u₁ (x'' + δ)) + z)) *
              star (ZMod.stdAddChar
                (iterDeriv y P (spliceFinset I w (spliceFinset J u₂ x'') + z)))) =
          fun x'' => ZMod.stdAddChar (iterDeriv y' P (spliceFinset I' w' (x'' ∘ eComp.symm) + z)) :=
        funext hderiv_eq
      rw [hfun_eq, levelOneNorm_comp_equiv p eComp
        (fun x => ZMod.stdAddChar (iterDeriv y' P (spliceFinset I' w' x + z)))]
      exact ih (by omega) I' y' z w' (2 * s)
  -- Specialize `hind` to `t = d`, `I = ∅`, `z = 0`.
  let y0 : Fin (d - d) → ι → ZMod p := Fin.elim0 ∘ finCongr (Nat.sub_self d)
  have hd := hind d le_rfl ∅ y0 0 (fun i => absurd i.property (notMem_empty _)) k
  let eEmpty : ι ≃ {i : ι // i ∉ (∅ : Finset ι)} :=
    { toFun i := ⟨i, notMem_empty i⟩
      invFun j := j.val
      left_inv _ := rfl
      right_inv _ := rfl }
  have hfn : (fun x : ι → ZMod p => ZMod.stdAddChar (P x)) =
      fun x => ZMod.stdAddChar
        (iterDeriv y0 P
          (spliceFinset (∅ : Finset ι) (fun i => absurd i.property (notMem_empty _))
            (x ∘ eEmpty.symm) + 0)) := by
    funext x
    congr 1
    rw [add_zero]
    have hiter : iterDeriv y0 P = P := funext fun u => by
      dsimp only [y0]
      rw [iterDeriv_cast (Nat.sub_self d).symm Fin.elim0 P u, iterDeriv_zero]
    rw [hiter]
    exact congrArg P (funext fun i => by simp [spliceFinset, eEmpty])
  rw [hfn, levelOneNorm_comp_equiv p eEmpty
    (fun x => ZMod.stdAddChar (iterDeriv y0 P
      (spliceFinset (∅ : Finset ι) (fun i => absurd i.property (notMem_empty _)) x + 0)))]
  refine hd.trans (pow_le_pow_left₀ (hC_nonneg d) ?_ k)
  have hpow1 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have hnonneg : 0 ≤ ((2 : ℝ) ^ d * (B₀ - 1) + 1) * ((p : ℝ) - 1) :=
    mul_nonneg (by nlinarith) (by linarith)
  dsimp only [C]
  linarith

/-- Truncated coordinate embedding `ZMod p → ZMod r` sending `u` with `u.val < r` to
`(u.val : ZMod r)` and `u` with `r ≤ u.val` to `0`. -/
@[expose] def truncMod (p r : ℕ) (u : ZMod p) : ZMod r :=
  if u.val < r then (u.val : ZMod r) else 0

/-- Sum of `ZMod.stdAddChar (a * truncMod p r u)` over `u : ZMod p` equals `p - r` for `a ≠ 0`
and `r ≤ p`. -/
theorem sum_stdAddChar_truncMod {p r : ℕ} [NeZero p] [NeZero r] (hrp : r ≤ p)
    {a : ZMod r} (ha : a ≠ 0) :
    ∑ u : ZMod p, ZMod.stdAddChar (a * truncMod p r u) = ((p - r : ℕ) : ℂ) := by
  rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset (ZMod p)) (fun u => u.val < r)]
  have hlt : ∑ u : ZMod p with u.val < r, ZMod.stdAddChar (a * truncMod p r u) = 0 := by
    have hbij : ∑ u : ZMod p with u.val < r, ZMod.stdAddChar (a * truncMod p r u) =
        ∑ b : ZMod r, ZMod.stdAddChar (a * b) := by
      refine Finset.sum_bij (fun u _ => (u.val : ZMod r)) ?_ ?_ ?_ ?_
      · intro _ _; exact mem_univ _
      · intro u₁ hu₁ u₂ hu₂ hEq
        have h1 : u₁.val < r := (mem_filter.1 hu₁).2
        have h2 : u₂.val < r := (mem_filter.1 hu₂).2
        have hval := congrArg ZMod.val hEq
        rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval
        exact ZMod.val_injective p hval
      · intro b _
        refine ⟨(b.val : ZMod p), mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
        · have hb : b.val < r := ZMod.val_lt b
          rw [ZMod.val_natCast_of_lt (hb.trans_le hrp)]
          exact hb
        · have hb : b.val < r := ZMod.val_lt b
          rw [ZMod.val_natCast_of_lt (hb.trans_le hrp), ZMod.natCast_zmod_val]
      · intro u hu
        have h1 : u.val < r := (mem_filter.1 hu).2
        simp [truncMod, h1]
    rw [hbij, sum_stdAddChar_mul, ite_eq_right ha]
  have hge : ∑ u : ZMod p with ¬u.val < r, ZMod.stdAddChar (a * truncMod p r u) =
      ((p - r : ℕ) : ℂ) := by
    have hterm : ∑ u : ZMod p with ¬u.val < r, ZMod.stdAddChar (a * truncMod p r u) =
        ∑ _u : ZMod p with ¬_u.val < r, (1 : ℂ) :=
      sum_congr rfl fun u hu => by
        have hnot : ¬u.val < r := (mem_filter.1 hu).2
        rw [truncMod, ite_eq_right hnot, mul_zero, AddChar.map_zero_eq_one]
    rw [hterm, sum_const, nsmul_eq_mul, mul_one]
    have hcard_lt : #(univ.filter fun u : ZMod p => u.val < r) = r := by
      refine (Finset.card_bij (fun u _ => (u.val : ZMod r)) ?_ ?_ ?_).trans
        (by rw [card_univ, ZMod.card])
      · intro _ _; exact mem_univ _
      · intro u₁ hu₁ u₂ hu₂ hEq
        have h1 : u₁.val < r := (mem_filter.1 hu₁).2
        have h2 : u₂.val < r := (mem_filter.1 hu₂).2
        have hval := congrArg ZMod.val hEq
        rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval
        exact ZMod.val_injective p hval
      · intro b _
        have hb : b.val < r := ZMod.val_lt b
        refine ⟨(b.val : ZMod p), mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
        · rw [ZMod.val_natCast_of_lt (hb.trans_le hrp)]; exact hb
        · rw [ZMod.val_natCast_of_lt (hb.trans_le hrp), ZMod.natCast_zmod_val]
    have hadd := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (ZMod p))) (fun u : ZMod p => u.val < r)
    rw [hcard_lt, card_univ, ZMod.card] at hadd
    have hcard_ge : #(univ.filter fun u : ZMod p => ¬u.val < r) = p - r := by omega
    rw [hcard_ge]
  rw [hlt, hge, zero_add]

/-- Every nonzero `a : ZMod r` (`1 ≤ r < p`) has some nonzero frequency `b : ZMod p` whose
1-variable Fourier coefficient of `u ↦ e_r(a * truncMod p r u)` has norm at least `1 / p`. -/
private theorem exists_freq_truncMod_norm_ge {p r : ℕ} [NeZero p] [NeZero r]
    (hr : 1 ≤ r) (hrp : r < p) {a : ZMod r} (ha : a ≠ 0) :
    ∃ b : ZMod p, b ≠ 0 ∧ (p : ℝ)⁻¹ ≤
      ‖(p : ℂ)⁻¹ * ∑ u : ZMod p, ZMod.stdAddChar (a * truncMod p r u) *
        star (ZMod.stdAddChar (b * u))‖ := by
  let f : (Unit → ZMod p) → ℂ := fun x => ZMod.stdAddChar (a * truncMod p r (x ()))
  have hparseval := sum_norm_zmodFourierCoeff_sq (ι := Unit) p f
  have hcard_unit : Fintype.card (Unit → ZMod p) = p := by simp
  have hf_norm : ∑ x : Unit → ZMod p, ‖f x‖ ^ 2 = (p : ℝ) := by
    simp [f]
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  rw [hcard_unit, hf_norm, inv_mul_cancel₀ hp_pos.ne'] at hparseval
  -- Identify `zmodFourierCoeff p f (fun _ => b)` with our 1D coefficient `M b`.
  let M (b : ZMod p) : ℂ :=
    (p : ℂ)⁻¹ * ∑ u : ZMod p, ZMod.stdAddChar (a * truncMod p r u) * star (ZMod.stdAddChar (b * u))
  have hM_eq (b : ZMod p) : zmodFourierCoeff p f (fun _ => b) = M b := by
    simp only [zmodFourierCoeff, M, hcard_unit]
    congr 1
    exact Fintype.sum_equiv (Equiv.funUnique Unit (ZMod p)) _ _ fun x => by
      simp [f, zmodChi]
  have hsum_M : ∑ b : ZMod p, ‖M b‖ ^ 2 = 1 := by
    rw [← hparseval]
    exact Fintype.sum_equiv (Equiv.funUnique Unit (ZMod p)).symm _ _ fun b => by
      rw [← hM_eq b]; rfl
  have hM0 : M 0 = ((p - r : ℕ) : ℂ) / p := by
    simp only [M, zero_mul, AddChar.map_zero_eq_one, star_one, mul_one,
      sum_stdAddChar_truncMod hrp.le ha, div_eq_inv_mul]
  have hnorm_M0 : ‖M 0‖ = ((p - r : ℕ) : ℝ) / p := by
    rw [hM0, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have hsum_nz : ∑ b ∈ univ.erase (0 : ZMod p), ‖M b‖ ^ 2 = 1 - (((p - r : ℕ) : ℝ) / p) ^ 2 := by
    have hsplit := Finset.add_sum_erase (univ : Finset (ZMod p)) (fun b => ‖M b‖ ^ 2) (mem_univ 0)
    rw [hsum_M, hnorm_M0] at hsplit
    linarith
  have hlb : (1 : ℝ) / p ≤ 1 - (((p - r : ℕ) : ℝ) / p) ^ 2 := by
    have hr_r : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hrp_r : (r : ℝ) < p := by exact_mod_cast hrp
    have hsub : ((p - r : ℕ) : ℝ) = (p : ℝ) - r := Nat.cast_sub hrp.le
    rw [hsub]
    have hnum : (p : ℝ) ≤ (p : ℝ) ^ 2 - ((p : ℝ) - r) ^ 2 := by nlinarith
    have hdiv : (p : ℝ) / (p : ℝ) ^ 2 ≤ ((p : ℝ) ^ 2 - ((p : ℝ) - r) ^ 2) / (p : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hnum (by positivity)
    have hl : (1 : ℝ) / p = (p : ℝ) / (p : ℝ) ^ 2 := by field_simp
    have hr' : 1 - (((p : ℝ) - r) / p) ^ 2 = ((p : ℝ) ^ 2 - ((p : ℝ) - r) ^ 2) / (p : ℝ) ^ 2 := by
      field_simp
    linarith
  -- By averaging over the `p - 1` nonzero elements, some `b ≠ 0` has `‖M b‖ ^ 2 ≥ (p⁻¹) ^ 2`.
  by_contra hcontra
  push Not at hcontra
  have hcard_nz : #(univ.erase (0 : ZMod p)) = p - 1 := by
    rw [card_erase_of_mem (mem_univ 0), card_univ, ZMod.card]
  have hupper : ∑ b ∈ univ.erase (0 : ZMod p), ‖M b‖ ^ 2 <
      ∑ _b ∈ univ.erase (0 : ZMod p), ((p : ℝ)⁻¹) ^ 2 := by
    refine Finset.sum_lt_sum_of_nonempty ?_ fun b hb => ?_
    · rw [← Finset.ne_empty_iff_nonempty]
      intro hempty
      have hc := congrArg Finset.card hempty
      rw [hcard_nz, card_empty] at hc
      omega
    · have hb0 : b ≠ 0 := (mem_erase.1 hb).1
      exact sq_lt_sq' (by linarith [norm_nonneg (M b), inv_pos.2 hp_pos]) (hcontra b hb0)
  rw [sum_const, hcard_nz, nsmul_eq_mul, hsum_nz] at hupper
  have hle_inv : ((p - 1 : ℕ) : ℝ) * ((p : ℝ)⁻¹) ^ 2 ≤ 1 / p := by
    have hsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    rw [hsub]
    have : ((p : ℝ) - 1) * ((p : ℝ)⁻¹) ^ 2 = (1 - (p : ℝ)⁻¹) * (1 / p) := by field_simp
    rw [this]
    have h1p : (0 : ℝ) < 1 / p := by positivity
    have : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 hp_pos
    nlinarith
  linarith

/-- **Domain reduction for Fourier growth** (original clean-room proof after the abstract of
[LeeLovettNareddyViola2026]):
if `m ≥ 2`, `p = m.minFac`, `2 ≤ r < p`, and every `Q ∈ modLowDegree p m ι (d * (p - 1))`
satisfies `levelOneNorm p (fun u => ZMod.stdAddChar (Q u)) k ≤ B ^ k`, then every
`P ∈ modLowDegree r m ι d` satisfies
`levelOneNorm r (fun x => ZMod.stdAddChar (P x)) k ≤ (p * (r - 1) * B) ^ k`. -/
theorem levelOneNorm_domain_reduction {m p r : ℕ} [NeZero m] [NeZero p] [NeZero r]
    (hp : p = m.minFac) (hr : 2 ≤ r) (hrp : r < p) {d : ℕ} {B : ℝ} (_hB : 0 ≤ B)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hupper : ∀ Q ∈ modLowDegree p m ι (d * (p - 1)), ∀ k,
      levelOneNorm p (fun u => ZMod.stdAddChar (Q u)) k ≤ B ^ k)
    {P : (ι → ZMod r) → ZMod m} (hP : P ∈ modLowDegree r m ι d) (k : ℕ) :
    levelOneNorm r (fun x => ZMod.stdAddChar (P x)) k ≤ ((p : ℝ) * ((r : ℝ) - 1) * B) ^ k := by
  let F : (ι → ZMod r) → ℂ := fun x => ZMod.stdAddChar (P x)
  let M (a : ZMod r) (b : ZMod p) : ℂ :=
    (p : ℂ)⁻¹ * ∑ u : ZMod p, ZMod.stdAddChar (a * truncMod p r u) * star (ZMod.stdAddChar (b * u))
  have hM00 : M 0 0 = 1 := by
    have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
    simp [M, ZMod.card, inv_mul_cancel₀ hp_ne]
  -- Pick a good nonzero frequency `bfreq a : ZMod p` for each nonzero `a : ZMod r`.
  let bfreq (a : ZMod r) : ZMod p :=
    if h : a ≠ 0 then
      Classical.choose (exists_freq_truncMod_norm_ge (p := p) (r := r) (by omega) hrp h)
    else 0
  have hbfreq_ne {a : ZMod r} (ha : a ≠ 0) : bfreq a ≠ 0 := by
    simp only [bfreq, dite_eq_left ha]
    exact (Classical.choose_spec
      (exists_freq_truncMod_norm_ge (p := p) (r := r) (by omega) hrp ha)).1
  have hbfreq_norm {a : ZMod r} (ha : a ≠ 0) : (p : ℝ)⁻¹ ≤ ‖M a (bfreq a)‖ := by
    simp only [bfreq, dite_eq_left ha]
    exact (Classical.choose_spec
      (exists_freq_truncMod_norm_ge (p := p) (r := r) (by omega) hrp ha)).2
  let liftFreq (α : ι → ZMod r) : ι → ZMod p := fun i => bfreq (α i)
  have hsupp_lift (α : ι → ZMod r) : fourierSupport (liftFreq α) = fourierSupport α := by
    ext i
    simp only [mem_fourierSupport, liftFreq]
    constructor
    · intro hne ha0
      simp [bfreq, ha0] at hne
    · intro ha; exact hbfreq_ne ha
  -- Shifted lifted phase `G z u = F (z + truncMod p r ∘ u)`.
  let G (z : ι → ZMod r) (u : ι → ZMod p) : ℂ := F (z + fun i => truncMod p r (u i))
  have hG_deg (z : ι → ZMod r) :
      (fun u : ι → ZMod p => P (z + fun i => truncMod p r (u i))) ∈
        modLowDegree p m ι (d * (p - 1)) := by
    have hcomp := comp_coordwise_mem_modLowDegree (r := r) (m := m) (p := p) hp.le
      (fun i a => z i + truncMod p r a) hP
    convert hcomp using 1
  -- Exact averaging identity over `z : ι → ZMod r`.
  have havg_id (α : ι → ZMod r) (β : ι → ZMod p) :
      (Fintype.card (ι → ZMod r) : ℂ)⁻¹ *
        ∑ z : ι → ZMod r, zmodFourierCoeff p (G z) β * star (zmodChi r α z) =
      zmodFourierCoeff r F α * ∏ i : ι, M (α i) (β i) := by
    have hcard_r_ne : (Fintype.card (ι → ZMod r) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hcard_p_eq : (Fintype.card (ι → ZMod p) : ℂ) = (p : ℂ) ^ Fintype.card ι := by
      simp [Fintype.card_pi]
    have hG_coeff (z : ι → ZMod r) :
        zmodFourierCoeff p (G z) β =
          ∑ γ : ι → ZMod r, zmodFourierCoeff r F γ * zmodChi r γ z * ∏ i : ι, M (γ i) (β i) := by
      rw [zmodFourierCoeff]
      have hexp (u : ι → ZMod p) :
          G z u = ∑ γ : ι → ZMod r,
            zmodFourierCoeff r F γ * zmodChi r γ z *
              ∏ i : ι, ZMod.stdAddChar (γ i * truncMod p r (u i)) := by
        dsimp only [G]
        rw [← sum_zmodFourierCoeff_mul_chi r F]
        refine sum_congr rfl fun γ _ => ?_
        rw [zmodChi_add_right, zmodChi_eq_prod r γ (fun i => truncMod p r (u i)), mul_assoc]
      simp_rw [hexp, Finset.sum_mul]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine sum_congr rfl fun γ _ => ?_
      have hprod_u :
          ∑ u : ι → ZMod p,
            (zmodFourierCoeff r F γ * zmodChi r γ z *
              ∏ i : ι, ZMod.stdAddChar (γ i * truncMod p r (u i))) * star (zmodChi p β u) =
          (zmodFourierCoeff r F γ * zmodChi r γ z) *
            ∏ i : ι, ∑ a : ZMod p,
              ZMod.stdAddChar (γ i * truncMod p r a) * star (ZMod.stdAddChar (β i * a)) := by
        have hterm (u : ι → ZMod p) :
            (zmodFourierCoeff r F γ * zmodChi r γ z *
              ∏ i : ι, ZMod.stdAddChar (γ i * truncMod p r (u i))) * star (zmodChi p β u) =
            (zmodFourierCoeff r F γ * zmodChi r γ z) *
              ∏ i : ι, (ZMod.stdAddChar (γ i * truncMod p r (u i)) *
                star (ZMod.stdAddChar (β i * u i))) := by
          rw [zmodChi_eq_prod p β u, star_prod, mul_assoc, ← Finset.prod_mul_distrib]
        simp_rw [hterm, ← Finset.mul_sum]
        congr 1
        exact (Fintype.prod_sum fun i a =>
          ZMod.stdAddChar (γ i * truncMod p r a) * star (ZMod.stdAddChar (β i * a))).symm
      rw [hprod_u, hcard_p_eq, ← inv_pow, ← mul_assoc, mul_comm ((p : ℂ)⁻¹ ^ Fintype.card ι),
        mul_assoc]
      congr 1
      simp only [M, Finset.prod_mul_distrib, Finset.prod_const, card_univ]
    simp_rw [hG_coeff, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    rw [Finset.sum_eq_single α]
    · have hchi_mul (z : ι → ZMod r) : zmodChi r α z * star (zmodChi r α z) = 1 := by
        rw [← zmodChi_neg_left, ← zmodChi_add_left, add_neg_cancel, zmodChi_zero_left]
      have hterm (z : ι → ZMod r) :
          zmodFourierCoeff r F α * zmodChi r α z * (∏ i, M (α i) (β i)) * star (zmodChi r α z) =
          zmodFourierCoeff r F α * ∏ i, M (α i) (β i) := by
        calc zmodFourierCoeff r F α * zmodChi r α z * (∏ i, M (α i) (β i)) * star (zmodChi r α z)
            = (zmodFourierCoeff r F α * ∏ i, M (α i) (β i)) *
                (zmodChi r α z * star (zmodChi r α z)) := by ring
          _ = zmodFourierCoeff r F α * ∏ i, M (α i) (β i) := by rw [hchi_mul, mul_one]
      simp_rw [hterm, sum_const, card_univ, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hcard_r_ne, one_mul]
    · intro γ _ hγα
      have hterm (z : ι → ZMod r) :
          zmodFourierCoeff r F γ * zmodChi r γ z * (∏ i, M (γ i) (β i)) * star (zmodChi r α z) =
          (zmodFourierCoeff r F γ * ∏ i, M (γ i) (β i)) * zmodChi r (γ - α) z := by
        rw [zmodChi_sub_left]; ring
      have hsum0 : ∑ z : ι → ZMod r,
          zmodFourierCoeff r F γ * zmodChi r γ z * (∏ i, M (γ i) (β i)) * star (zmodChi r α z) =
          0 := by
        simp_rw [hterm, ← Finset.mul_sum, sum_zmodChi]
        have hne : γ - α ≠ 0 := sub_ne_zero.2 hγα
        simp [hne]
      rw [hsum0, mul_zero]
    · intro hα; exact absurd (mem_univ α) hα
  -- Lower bound `‖∏ i, M (α i) (liftFreq α i)‖ ≥ (p⁻¹) ^ k` when `#(fourierSupport α) = k`.
  have hprod_lb (α : ι → ZMod r) (hα : #(fourierSupport α) = k) :
      ((p : ℝ)⁻¹) ^ k ≤ ‖∏ i : ι, M (α i) (liftFreq α i)‖ := by
    rw [norm_prod]
    have hfilt : ∏ i : ι, ‖M (α i) (liftFreq α i)‖ =
        ∏ i ∈ fourierSupport α, ‖M (α i) (bfreq (α i))‖ := by
      rw [← Finset.prod_filter_mul_prod_filter_not univ (fun i => α i ≠ 0)]
      have h0 : ∏ i ∈ univ.filter (fun i => ¬α i ≠ 0), ‖M (α i) (liftFreq α i)‖ = 1 := by
        refine prod_eq_one fun i hi => ?_
        have hαi : α i = 0 := not_not.1 (mem_filter.1 hi).2
        simp [hαi, liftFreq, bfreq, hM00]
      rw [h0, mul_one]
      rfl
    rw [hfilt, ← hα, ← prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity)
      fun i hi => hbfreq_norm (mem_fourierSupport.1 hi)
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  have hcard_r_pos : (0 : ℝ) < Fintype.card (ι → ZMod r) := by exact_mod_cast Fintype.card_pos
  have hpt (α : ι → ZMod r) (hα : #(fourierSupport α) = k) :
      ‖zmodFourierCoeff r F α‖ ≤ (p : ℝ) ^ k *
        ((Fintype.card (ι → ZMod r) : ℝ)⁻¹ *
          ∑ z : ι → ZMod r, ‖zmodFourierCoeff p (G z) (liftFreq α)‖) := by
    have hmul : ((p : ℝ)⁻¹) ^ k * ‖zmodFourierCoeff r F α‖ ≤
        (Fintype.card (ι → ZMod r) : ℝ)⁻¹ *
          ∑ z : ι → ZMod r, ‖zmodFourierCoeff p (G z) (liftFreq α)‖ := by
      calc ((p : ℝ)⁻¹) ^ k * ‖zmodFourierCoeff r F α‖
          ≤ ‖∏ i : ι, M (α i) (liftFreq α i)‖ * ‖zmodFourierCoeff r F α‖ :=
            mul_le_mul_of_nonneg_right (hprod_lb α hα) (norm_nonneg _)
        _ = ‖zmodFourierCoeff r F α * ∏ i : ι, M (α i) (liftFreq α i)‖ := by
            rw [norm_mul, mul_comm]
        _ = ‖(Fintype.card (ι → ZMod r) : ℂ)⁻¹ *
              ∑ z : ι → ZMod r, zmodFourierCoeff p (G z) (liftFreq α) * star (zmodChi r α z)‖ := by
            rw [havg_id α (liftFreq α)]
        _ ≤ (Fintype.card (ι → ZMod r) : ℝ)⁻¹ *
              ∑ z : ι → ZMod r,
                ‖zmodFourierCoeff p (G z) (liftFreq α) * star (zmodChi r α z)‖ := by
            rw [norm_mul, norm_inv, Complex.norm_natCast]
            exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ = _ := by
            congr 1
            refine sum_congr rfl fun z _ => by rw [norm_mul, norm_star, norm_zmodChi, mul_one]
    have hcancel : (p : ℝ) ^ k * (((p : ℝ)⁻¹) ^ k * ‖zmodFourierCoeff r F α‖) =
        ‖zmodFourierCoeff r F α‖ := by
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hp_pos.ne', one_pow, one_mul]
    rw [← hcancel]
    exact mul_le_mul_of_nonneg_left hmul (by positivity)
  -- Sum over `#(fourierSupport α) = k` and count at most `(r - 1) ^ k` preimages per `β`.
  have hmaps : ∀ α ∈ univ.filter (fun α : ι → ZMod r => #(fourierSupport α) = k),
      liftFreq α ∈ univ.filter (fun β : ι → ZMod p => #(fourierSupport β) = k) := by
    intro α hα
    rw [mem_filter] at hα ⊢
    exact ⟨mem_univ _, by rw [hsupp_lift, hα.2]⟩
  have hfiber_card (β : ι → ZMod p) (hβ : #(fourierSupport β) = k) :
      #((univ.filter fun α : ι → ZMod r => #(fourierSupport α) = k).filter
        fun α => liftFreq α = β) ≤ (r - 1) ^ k := by
    let S := fourierSupport β
    have hinj : Set.InjOn (fun α : ι → ZMod r => fun i : S => α i.val)
        ↑((univ.filter fun α : ι → ZMod r => #(fourierSupport α) = k).filter
          fun α => liftFreq α = β) := by
      intro α₁ hα₁ α₂ hα₂ hEq
      rw [mem_coe, mem_filter] at hα₁ hα₂
      have hs1 : fourierSupport α₁ = S := by rw [← hsupp_lift, hα₁.2]
      have hs2 : fourierSupport α₂ = S := by rw [← hsupp_lift, hα₂.2]
      funext i
      by_cases hi : i ∈ S
      · exact congrFun hEq ⟨i, hi⟩
      · have h10 : α₁ i = 0 := by
          by_contra hne; exact hi (hs1 ▸ mem_fourierSupport.2 hne)
        have h20 : α₂ i = 0 := by
          by_contra hne; exact hi (hs2 ▸ mem_fourierSupport.2 hne)
        rw [h10, h20]
    let target : Finset (S → ZMod r) := Fintype.piFinset fun _ : S => univ.erase (0 : ZMod r)
    have hmaps_t : ∀ α ∈ (univ.filter fun α : ι → ZMod r => #(fourierSupport α) = k).filter
        (fun α => liftFreq α = β), (fun i : S => α i.val) ∈ target := by
      intro α hα
      rw [mem_filter] at hα
      have hs : fourierSupport α = S := by rw [← hsupp_lift, hα.2]
      rw [Fintype.mem_piFinset]
      intro i
      rw [mem_erase]
      refine ⟨?_, mem_univ _⟩
      exact mem_fourierSupport.1 (hs.symm ▸ i.property)
    calc #((univ.filter fun α : ι → ZMod r => #(fourierSupport α) = k).filter
            fun α => liftFreq α = β)
        ≤ #target := Finset.card_le_card_of_injOn _ hmaps_t hinj
      _ = (r - 1) ^ k := by
          simp only [target, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_coe,
            card_erase_of_mem (mem_univ (0 : ZMod r)), ZMod.card, S, hβ]
  rw [levelOneNorm]
  calc ∑ α with #(fourierSupport α) = k, ‖zmodFourierCoeff r F α‖
      ≤ ∑ α with #(fourierSupport α) = k,
          (p : ℝ) ^ k * ((Fintype.card (ι → ZMod r) : ℝ)⁻¹ *
            ∑ z : ι → ZMod r, ‖zmodFourierCoeff p (G z) (liftFreq α)‖) :=
        sum_le_sum fun α hα => hpt α (mem_filter.1 hα).2
    _ = (p : ℝ) ^ k * ((Fintype.card (ι → ZMod r) : ℝ)⁻¹ *
          ∑ z : ι → ZMod r, ∑ α with #(fourierSupport α) = k,
            ‖zmodFourierCoeff p (G z) (liftFreq α)‖) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (p : ℝ) ^ k * ((Fintype.card (ι → ZMod r) : ℝ)⁻¹ *
          ∑ z : ι → ZMod r, (((r : ℝ) - 1) ^ k * levelOneNorm p (G z) k)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => ?_)
          (by positivity)) (by positivity)
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        rw [levelOneNorm, Finset.mul_sum]
        refine sum_le_sum fun β hβ => ?_
        have hcongr : ∑ α ∈ (univ.filter fun α : ι → ZMod r => #(fourierSupport α) = k).filter
              (fun α => liftFreq α = β), ‖zmodFourierCoeff p (G z) (liftFreq α)‖ =
            (#((univ.filter fun α : ι → ZMod r => #(fourierSupport α) = k).filter
              fun α => liftFreq α = β) : ℝ) * ‖zmodFourierCoeff p (G z) β‖ := by
          rw [← nsmul_eq_mul, ← sum_const]
          exact sum_congr rfl fun α hα => by rw [(mem_filter.1 hα).2]
        rw [hcongr]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hcast : (((r - 1) ^ k : ℕ) : ℝ) = ((r : ℝ) - 1) ^ k := by
          rw [Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one]
        rw [← hcast]
        exact_mod_cast hfiber_card β (mem_filter.1 hβ).2
    _ ≤ (p : ℝ) ^ k * ((Fintype.card (ι → ZMod r) : ℝ)⁻¹ *
          ∑ _z : ι → ZMod r, (((r : ℝ) - 1) ^ k * B ^ k)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => ?_)
          (by positivity)) (by positivity)
        have hr1 : (0 : ℝ) ≤ (r : ℝ) - 1 := by
          have : (2 : ℝ) ≤ r := by exact_mod_cast hr
          linarith
        exact mul_le_mul_of_nonneg_left (hupper _ (hG_deg z) k) (pow_nonneg hr1 k)
    _ = ((p : ℝ) * ((r : ℝ) - 1) * B) ^ k := by
        rw [sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_r_pos.ne',
          mul_pow, mul_pow, mul_assoc]

/-! ### 6. Main Fourier growth theorem and Boolean specialization -/

private theorem nat_le_two_pow (n : ℕ) : n ≤ 2 ^ n :=
  Nat.lt_two_pow_self.le

/-- **Fourier growth for modular polynomials** (original clean-room proof after the abstract of
[LeeLovettNareddyViola2026]):
for every modulus `m ≥ 2`, alphabet `2 ≤ r ≤ m.minFac`, degree `d : ℕ`, level `k : ℕ`, and
`P ∈ modLowDegree r m ι d`, the phase `x ↦ ZMod.stdAddChar (P x)` satisfies
`levelOneNorm r (fun x => ZMod.stdAddChar (P x)) k ≤ (2 ^ (2 * m ^ 2 * d)) ^ k`. -/
theorem levelOneNorm_modLowDegree_le :
    ∀ (m : ℕ) (hm : 2 ≤ m) [NeZero m],
      (∀ (d : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (P : (ι → ZMod m.minFac) → ZMod m),
        P ∈ modLowDegree m.minFac m ι d → ∀ k,
          haveI : NeZero m.minFac := ⟨(Nat.minFac_prime (by omega)).ne_zero⟩
          levelOneNorm m.minFac (fun x => ZMod.stdAddChar (P x)) k ≤
            ((2 : ℝ) ^ (2 * m * (m / m.minFac) * d)) ^ k) ∧
      (∀ (r : ℕ) [NeZero r], 2 ≤ r → r ≤ m.minFac →
        ∀ (d : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (P : (ι → ZMod r) → ZMod m),
          P ∈ modLowDegree r m ι d → ∀ k,
            levelOneNorm r (fun x => ZMod.stdAddChar (P x)) k ≤
              ((2 : ℝ) ^ (2 * m ^ 2 * d)) ^ k) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm _
    set p := m.minFac
    have hp_prime : p.Prime := Nat.minFac_prime (by omega)
    have hp2 : 2 ≤ p := hp_prime.two_le
    have : NeZero p := ⟨hp_prime.ne_zero⟩
    have hpdvd : p ∣ m := Nat.minFac_dvd m
    set m' := m / p
    have hmp : m = p * m' := (Nat.mul_div_cancel' hpdvd).symm
    have hm'_pos : 1 ≤ m' := Nat.div_pos (Nat.minFac_le (by omega)) hp_prime.pos
    have : NeZero m' := ⟨by omega⟩
    -- Part 1: bound at alphabet `p = m.minFac` with exponent `2 * m * m' * d`.
    have hpart1 :
        ∀ (d : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (P : (ι → ZMod p) → ZMod m),
          P ∈ modLowDegree p m ι d → ∀ k,
            levelOneNorm p (fun x => ZMod.stdAddChar (P x)) k ≤
              ((2 : ℝ) ^ (2 * m * m' * d)) ^ k := by
      intro d ι _ _ P hP k
      rcases eq_or_ne d 0 with rfl | hd0
      · obtain ⟨c, hc⟩ := modLowDegree_zero_const hP
        have hfun : (fun x : ι → ZMod p => (ZMod.stdAddChar (P x) : ℂ)) =
            fun _ => ZMod.stdAddChar c := funext fun x => by rw [hc x]
        rw [hfun, levelOneNorm_const, AddChar.norm_apply]
        simp only [mul_zero, pow_zero, one_pow]
        split_ifs <;> norm_num
      · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
        rcases eq_or_lt_of_le hm'_pos with hm'1 | hm'2
        · -- Base case: `m = p` is prime (`m' = 1`).
          have hbase : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (R : (κ → ZMod p) → ZMod m'),
              R ∈ modLowDegree p m' κ (d * (p - 1)) → ∀ s,
                levelOneNorm p (fun x => ZMod.stdAddChar (R x)) s ≤ (1 : ℝ) ^ s := by
            intro κ _ _ R _ s
            have : Subsingleton (ZMod m') :=
              Fintype.card_le_one_iff_subsingleton.1 (by rw [ZMod.card, ← hm'1])
            have hR0 : ∀ x, R x = 0 := fun x => Subsingleton.elim (R x) 0
            have hfun : (fun x : κ → ZMod p => (ZMod.stdAddChar (R x) : ℂ)) = fun _ => 1 :=
              funext fun x => by rw [hR0 x, AddChar.map_zero_eq_one]
            rw [hfun, levelOneNorm_const, norm_one, one_pow]
            split_ifs <;> norm_num
          have hmod := levelOneNorm_modulus_reduction (m := m) (p := p) (m' := m') hm rfl hmp
            le_rfl hbase hP k
          refine hmod.trans (pow_le_pow_left₀ (by positivity) ?_ k)
          rw [mul_one]
          have hpm_eq : m = p := by rw [hmp, ← hm'1, mul_one]
          have hp_le : (p : ℝ) ≤ (2 : ℝ) ^ p := by exact_mod_cast nat_le_two_pow p
          have hexp : d + p ≤ 2 * m * m' * d := by
            rw [hpm_eq, ← hm'1, mul_one]
            nlinarith
          calc (2 : ℝ) ^ d * (p : ℝ)
              ≤ (2 : ℝ) ^ d * (2 : ℝ) ^ p := mul_le_mul_of_nonneg_left hp_le (by positivity)
            _ = (2 : ℝ) ^ (d + p) := (pow_add 2 d p).symm
            _ ≤ (2 : ℝ) ^ (2 * m * m' * d) := pow_le_pow_right₀ (by norm_num) hexp
        · -- Composite case: `2 ≤ m' < m`, apply strong IH to `m'` with alphabet `p ≤ m'.minFac`.
          have hm'_lt : m' < m := by nlinarith
          have hp_le_minFac : p ≤ m'.minFac := by
            have hm'_prime : m'.minFac.Prime := Nat.minFac_prime (by omega)
            have hdvd_m : m'.minFac ∣ m := (Nat.minFac_dvd m').trans (hmp ▸ dvd_mul_left m' p)
            exact Nat.minFac_le_of_dvd hm'_prime.two_le hdvd_m
          have hpm'_le : p ≤ m' := hp_le_minFac.trans (Nat.minFac_le (by omega))
          have hbase := (ih m' hm'_lt hm'2).2 p hp2 hp_le_minFac (d * (p - 1))
          have hB₀ : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * m' ^ 2 * (d * (p - 1))) :=
            one_le_pow₀ (by norm_num)
          have hmod := levelOneNorm_modulus_reduction (m := m) (p := p) (m' := m') hm rfl hmp
            hB₀ (fun κ _ _ R hR s => hbase κ R hR s) hP k
          refine hmod.trans (pow_le_pow_left₀ (by positivity) ?_ k)
          have hp_le : (p : ℝ) ≤ (2 : ℝ) ^ p := by exact_mod_cast nat_le_two_pow p
          have hexp : d + p + 2 * m' ^ 2 * (d * (p - 1)) ≤ 2 * m * m' * d := by
            have hp_split : (p - 1) + 1 = p := by omega
            have hm_eq : 2 * m * m' * d = 2 * m' ^ 2 * (d * (p - 1)) + 2 * m' ^ 2 * d := by
              calc 2 * m * m' * d = 2 * (p * m') * m' * d := by rw [hmp]
                _ = 2 * (((p - 1) + 1) * m') * m' * d := by rw [hp_split]
                _ = 2 * m' ^ 2 * (d * (p - 1)) + 2 * m' ^ 2 * d := by ring
            have hpm2 : p ≤ m' ^ 2 := by nlinarith
            have hm2 : 2 ≤ m' ^ 2 := by nlinarith
            have hdp : d + p ≤ 2 * m' ^ 2 * d := by nlinarith
            omega
          calc (2 : ℝ) ^ d * (p : ℝ) * (2 : ℝ) ^ (2 * m' ^ 2 * (d * (p - 1)))
              ≤ (2 : ℝ) ^ d * (2 : ℝ) ^ p * (2 : ℝ) ^ (2 * m' ^ 2 * (d * (p - 1))) := by gcongr
            _ = (2 : ℝ) ^ (d + p + 2 * m' ^ 2 * (d * (p - 1))) := by rw [← pow_add, ← pow_add]
            _ ≤ (2 : ℝ) ^ (2 * m * m' * d) := pow_le_pow_right₀ (by norm_num) hexp
    -- Part 2: lift from `p = m.minFac` to any `2 ≤ r ≤ p` via domain reduction.
    refine ⟨hpart1, fun r _ hr hrp d ι _ _ P hP k => ?_⟩
    rcases eq_or_ne d 0 with rfl | hd0
    · obtain ⟨c, hc⟩ := modLowDegree_zero_const hP
      have hfun : (fun x : ι → ZMod r => (ZMod.stdAddChar (P x) : ℂ)) =
          fun _ => ZMod.stdAddChar c := funext fun x => by rw [hc x]
      rw [hfun, levelOneNorm_const, AddChar.norm_apply]
      simp only [mul_zero, pow_zero, one_pow]
      split_ifs <;> norm_num
    · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
      rcases eq_or_lt_of_le hrp with rfl | hr_lt
      · refine (hpart1 d ι P hP k).trans (pow_le_pow_left₀ (by positivity) ?_ k)
        refine pow_le_pow_right₀ (by norm_num) ?_
        have hm'_le_m : m' ≤ m := Nat.div_le_self m p
        rw [sq, ← mul_assoc 2 m m]
        gcongr
      · have hdom := levelOneNorm_domain_reduction (m := m) (p := p) (r := r) rfl hr hr_lt
          (B := (2 : ℝ) ^ (2 * m * m' * (d * (p - 1)))) (by positivity)
          (fun Q hQ s => hpart1 (d * (p - 1)) ι Q hQ s) hP k
        have hr1_nn : (0 : ℝ) ≤ (r : ℝ) - 1 := by
          have : (2 : ℝ) ≤ r := by exact_mod_cast hr
          linarith
        refine hdom.trans (pow_le_pow_left₀ (by positivity) ?_ k)
        have hpr_le : (p : ℝ) * ((r : ℝ) - 1) ≤ (2 : ℝ) ^ (2 * p) := by
          have hr1_le : (r : ℝ) - 1 ≤ p := by
            have : (r : ℝ) ≤ p := by exact_mod_cast hr_lt.le
            linarith
          have hp_le : (p : ℝ) ≤ (2 : ℝ) ^ p := by exact_mod_cast nat_le_two_pow p
          calc (p : ℝ) * ((r : ℝ) - 1)
              ≤ (p : ℝ) * p := mul_le_mul_of_nonneg_left hr1_le (by positivity)
            _ ≤ (2 : ℝ) ^ p * (2 : ℝ) ^ p :=
                mul_le_mul hp_le hp_le (by positivity) (by positivity)
            _ = (2 : ℝ) ^ (2 * p) := by rw [← pow_add, two_mul]
        have hexp : 2 * p + 2 * m * m' * (d * (p - 1)) ≤ 2 * m ^ 2 * d := by
          have hp_split : (p - 1) + 1 = p := by omega
          have hsplit : 2 * m ^ 2 * d = 2 * m * m' * (d * (p - 1)) + 2 * m * m' * d := by
            calc 2 * m ^ 2 * d = 2 * (m * (p * m')) * d := by rw [sq, ← hmp]
              _ = 2 * (m * (((p - 1) + 1) * m')) * d := by rw [hp_split]
              _ = 2 * m * m' * (d * (p - 1)) + 2 * m * m' * d := by ring
          have hp_le_m : p ≤ m := Nat.minFac_le (by omega)
          have h2p : 2 * p ≤ 2 * m * m' * d := by nlinarith
          omega
        calc (p : ℝ) * ((r : ℝ) - 1) * (2 : ℝ) ^ (2 * m * m' * (d * (p - 1)))
            ≤ (2 : ℝ) ^ (2 * p) * (2 : ℝ) ^ (2 * m * m' * (d * (p - 1))) := by gcongr
          _ = (2 : ℝ) ^ (2 * p + 2 * m * m' * (d * (p - 1))) := (pow_add _ _ _).symm
          _ ≤ (2 : ℝ) ^ (2 * m ^ 2 * d) := pow_le_pow_right₀ (by norm_num) hexp

/-- Boolean-cube character `chi ℂ S x` matches `zmodChi 2` under `Cslib.BitString.toZModSpace`. -/
theorem zmodChi_two_eq_chi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (x : ι → Bool) :
    zmodChi 2 (fun i => if i ∈ S then 1 else 0) (toZModSpace ι x) = chi ℂ S x := by
  have h0 : (ZMod.stdAddChar (0 : ZMod 2) : ℂ) = 1 := ZMod.stdAddChar.map_zero_eq_one
  have h1 : (ZMod.stdAddChar (1 : ZMod 2) : ℂ) = -1 := by
    have hsum := sum_stdAddChar_mul 2 (1 : ZMod 2)
    simp only [one_ne_zero, ↓reduceIte, one_mul] at hsum
    have huniv : (univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [huniv, sum_pair (by decide : (0 : ZMod 2) ≠ 1), h0] at hsum
    linear_combination hsum
  rw [zmodChi_eq_prod, chi_eq_prod_univ]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte, one_mul, toZModSpace_apply]
    cases hxi : x i
    · simp only [bitEquiv_symm_false, Bool.toNat_false, pow_zero]
      exact h0
    · simp only [bitEquiv_symm_true, Bool.toNat_true, pow_one]
      exact h1
  · simp [hi, h0]

/-- **Boolean-cube Fourier growth for degree-`d` mod-`m` polynomials** (original clean-room proof
after the abstract of [LeeLovettNareddyViola2026]): for every modulus `m ≥ 2` (prime or composite),
degree `d`, level `k`, and `P ∈ lowDegree (ZMod m) ι d`,
`∑_{|S| = k} ‖(2 ^ |ι|)⁻¹ ∑_x e_m(P(x)) χ_S(x)‖ ≤ (2 ^ (2 * m ^ 2 * d)) ^ k`. -/
theorem levelOneNorm_bool_lowDegree_le {m : ℕ} [NeZero m] (hm : 2 ≤ m) {d : ℕ}
    {ι : Type} [Fintype ι] [DecidableEq ι] {P : (ι → Bool) → ZMod m}
    (hP : P ∈ lowDegree (ZMod m) ι d) (k : ℕ) :
    ∑ S : Finset ι with #S = k,
      ‖((2 : ℂ) ^ Fintype.card ι)⁻¹ * ∑ x : ι → Bool, ZMod.stdAddChar (P x) * chi ℂ S x‖ ≤
      ((2 : ℝ) ^ (2 * m ^ 2 * d)) ^ k := by
  have h2le : 2 ≤ m.minFac := (Nat.minFac_prime (by omega)).two_le
  have hP2 : (fun y : ι → ZMod 2 => P ((toZModSpace ι).symm y)) ∈ modLowDegree 2 m ι d :=
    mem_lowDegree_iff_comp_mem_modLowDegree.1 hP
  have hbound := (levelOneNorm_modLowDegree_le m hm).2 2 le_rfl h2le d ι _ hP2 k
  -- Identify `Finset ι` with `ι → ZMod 2` via indicator vectors.
  let ind : Finset ι ≃ (ι → ZMod 2) :=
    { toFun S i := if i ∈ S then 1 else 0
      invFun α := fourierSupport α
      left_inv S := by
        ext i; simp [fourierSupport]
      right_inv α := by
        funext i
        simp only [mem_fourierSupport]
        have h01 : α i = 0 ∨ α i = 1 := by
          have hlt := ZMod.val_lt (α i)
          rcases (by omega : (α i).val = 0 ∨ (α i).val = 1) with h | h
          · left; exact (ZMod.val_eq_zero _).1 h
          · right; rw [← ZMod.natCast_zmod_val (α i), h]; simp
        rcases h01 with h | h <;> simp [h] }
  have hcard_eq : (Fintype.card (ι → ZMod 2) : ℂ) = (2 : ℂ) ^ Fintype.card ι := by
    simp [Fintype.card_pi]
  have hterm (S : Finset ι) :
      ((2 : ℂ) ^ Fintype.card ι)⁻¹ * ∑ x : ι → Bool, ZMod.stdAddChar (P x) * chi ℂ S x =
      zmodFourierCoeff 2
        (fun y => ZMod.stdAddChar (P ((toZModSpace ι).symm y))) (ind S) := by
    rw [zmodFourierCoeff, hcard_eq]
    congr 1
    refine Fintype.sum_equiv (toZModSpace ι).toEquiv _ _ fun x => ?_
    change ZMod.stdAddChar (P x) * chi ℂ S x =
      ZMod.stdAddChar (P ((toZModSpace ι).symm (toZModSpace ι x))) *
        star (zmodChi 2 (ind S) (toZModSpace ι x))
    rw [LinearEquiv.symm_apply_apply]
    have hchi_real : star (zmodChi 2 (ind S) (toZModSpace ι x)) = chi ℂ S x := by
      have hindS : ind S = fun i => if i ∈ S then 1 else 0 := rfl
      rw [hindS, zmodChi_two_eq_chi]
      have hchi_pm : chi ℂ S x = 1 ∨ chi ℂ S x = -1 := by
        rw [chi_eq_neg_one_pow_parityOn]
        cases parityOn S x <;> simp
      rcases hchi_pm with h | h <;> simp [h]
    rw [hchi_real]
  have hsum_eq :
      ∑ S : Finset ι with #S = k,
        ‖((2 : ℂ) ^ Fintype.card ι)⁻¹ * ∑ x : ι → Bool, ZMod.stdAddChar (P x) * chi ℂ S x‖ =
      levelOneNorm 2 (fun y => ZMod.stdAddChar (P ((toZModSpace ι).symm y))) k := by
    simp only [levelOneNorm, Finset.sum_filter]
    refine Fintype.sum_equiv ind _ _ fun S => ?_
    have hs : fourierSupport (ind S) = S := ind.left_inv S
    rw [hs, hterm S]
  rw [hsum_eq]
  exact hbound

end FourierZMod

end Cslib.Probability.ModCompositePolyPRG



