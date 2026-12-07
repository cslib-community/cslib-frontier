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
import CslibFrontier.Tactic.LinarithCast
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
    (y : Fin 0 → G) (f : G → A) : iterDeriv y f = f := by
  rw [iterDeriv]

theorem iterDeriv_succ {G A : Type*} [AddCommGroup G] [AddCommGroup A] {k : ℕ}
    (y : Fin (k + 1) → G) (f : G → A) :
    iterDeriv y f = iterDeriv (fun j => y j.succ) (fun x => f (x + y 0) - f x) := by
  rw [iterDeriv]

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
      rw [← show ((a.val + vI I i : ℕ) : ZMod p) = a + uI I i by
        rw [Nat.cast_add, ZMod.natCast_zmod_val, huI_cast], ZMod.val_natCast]
    have hcast_m : (((a.val + vI I i) % p : ℕ) : ZMod m) +
        (p : ZMod m) * (((a.val + vI I i) / p : ℕ) : ZMod m) =
        (a.val : ZMod m) + (vI I i : ZMod m) := by
      have hc := congrArg (Nat.cast : ℕ → ZMod m) (Nat.mod_add_div (a.val + vI I i) p)
      push_cast at hc
      exact hc
    rw [hmod]
    linear_combination hcast_m
  let carryMap (I : Finset (Fin d)) (i : ι) (a : ZMod p) : ZMod m :=
    -(((a.val + vI I i) / p : ℕ) : ZMod m)
  choose H hHdeg hHeval using fun I i =>
    exists_poly_eval_eq_of_le_minFac (m := m) (p := p) hpm (carryMap I i)
  let A (I : Finset (Fin d)) (i : ι) : MvPolynomial ι (ZMod m) :=
    MvPolynomial.X i + MvPolynomial.C (vI I i : ZMod m)
  let B (I : Finset (Fin d)) (i : ι) : MvPolynomial ι (ZMod m) :=
    Polynomial.aeval (MvPolynomial.X i) (H I i)
  have hAdeg (I : Finset (Fin d)) (i : ι) : (A I i).totalDegree ≤ p - 1 :=
    (MvPolynomial.totalDegree_add _ _).trans
      (max_le ((totalDegree_X_le i).trans (by omega)) (by rw [MvPolynomial.totalDegree_C]; omega))
  have hBdeg (I : Finset (Fin d)) (i : ι) : (B I i).totalDegree ≤ p - 1 :=
    (totalDegree_aeval_X_le i (H I i)).trans (hHdeg I i)
  choose T hTdeg hTeq using fun I : Finset (Fin d) =>
    mvPoly_aeval_add_mul_sub (p : ZMod m) (A I) (B I) (hAdeg I) (hBdeg I) Q hQ
  obtain ⟨c, hc⟩ := mvPoly_iterDeriv_eq_const Q hQ
    (fun j i => (v j i : ZMod m)) (fun i => (w i : ZMod m))
  let Rpoly : MvPolynomial ι (ZMod m) := ∑ I : Finset (Fin d), (-1 : ℤ) ^ (d - #I) • T I
  have hRpoly_deg : Rpoly.totalDegree ≤ d * (p - 1) :=
    MvPolynomial.totalDegree_finsetSum_le fun I _ => by
      rw [← Int.cast_smul_eq_zsmul (ZMod m), MvPolynomial.smul_eq_C_mul]
      exact (MvPolynomial.totalDegree_mul _ _).trans
        (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hTdeg I)
  let φ : ZMod m →+* ZMod m' := ZMod.castHom (hmp ▸ dvd_mul_left m' p) (ZMod m')
  let Rpoly' : MvPolynomial ι (ZMod m') := MvPolynomial.map φ Rpoly
  let R : (ι → ZMod p) → ZMod m' := fun x => MvPolynomial.aeval (fun i => liftMod p m' (x i)) Rpoly'
  refine ⟨c, R, mem_modLowDegree_iff.2 ⟨Rpoly', (totalDegree_map_le φ Rpoly).trans hRpoly_deg,
    fun _ => rfl⟩, fun x => ?_⟩
  have hR_eq : R x = φ (MvPolynomial.aeval (fun i => liftMod p m (x i)) Rpoly) := by
    change MvPolynomial.eval₂ (RingHom.id (ZMod m')) (fun i => liftMod p m' (x i))
        (MvPolynomial.map φ Rpoly) =
      φ (MvPolynomial.eval₂ (RingHom.id (ZMod m)) (fun i => liftMod p m (x i)) Rpoly)
    rw [MvPolynomial.eval₂_map, MvPolynomial.hom_eval₂, RingHom.id_comp, RingHom.comp_id]
    exact congrArg (MvPolynomial.eval₂ φ · Rpoly)
      (funext fun i => by simp only [φ, liftMod, map_natCast])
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
      Algebra.algebraMap_self, RingHom.id_apply, liftMod]
    rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X, Polynomial.aeval_def,
      Polynomial.eval₂_eq_eval_map,
      show algebraMap (ZMod m) (ZMod m) = RingHom.id (ZMod m) from rfl,
      Polynomial.map_id, hHeval I i (x i), show (x + z + ∑ j ∈ I, y j) i = x i + uI I i by
        simp [uI, Pi.add_apply, Finset.sum_apply, add_assoc], hcarry I i (x i)]
  rw [iterDeriv_eq_sum_powerset, show ∑ I : Finset (Fin d),
      (-1 : ℤ) ^ (d - #I) • P (x + z + ∑ j ∈ I, y j) =
      MvPolynomial.aeval (fun i => liftMod p m (x i))
        (∑ I : Finset (Fin d), (-1 : ℤ) ^ (d - #I) • MvPolynomial.aeval (A I) Q) +
      (p : ZMod m) * MvPolynomial.aeval (fun i => liftMod p m (x i)) Rpoly by
    simp_rw [Rpoly, hterm, smul_add, sum_add_distrib]
    rw [map_sum, map_sum, Finset.mul_sum]
    exact congrArg₂ (· + ·) (sum_congr rfl fun I _ => by rw [map_zsmul])
      (sum_congr rfl fun I _ => by rw [map_zsmul, mul_smul_comm]),
    hR_eq, mul_liftMod_castHom hmp]
  congr 1
  rw [show (∑ I : Finset (Fin d), (-1 : ℤ) ^ (d - #I) • MvPolynomial.aeval (A I) Q) =
      MvPolynomial.C c by
    rw [← hc]
    exact sum_congr rfl fun I _ => congrArg ((-1 : ℤ) ^ (d - #I) • ·) <|
      congrArg (fun f => MvPolynomial.aeval (R := ZMod m) f Q) <| funext fun i => by
        simp [A, vI, w, v, Nat.cast_add, Nat.cast_sum],
    MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]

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
      (Fintype.card (ι → ZMod r) : ℂ)⁻¹ * ∑ x : ι → ZMod r, F x * star (zmodChi r α x) := by
  rw [zmodFourierCoeff]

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

private theorem star_zmodFourierCoeff {κ : Type*} [Fintype κ] [DecidableEq κ]
    (r : ℕ) [NeZero r] (F : (κ → ZMod r) → ℂ) (α : κ → ZMod r) :
    star (zmodFourierCoeff r F α) =
      (Fintype.card (κ → ZMod r) : ℂ)⁻¹ * ∑ x : κ → ZMod r, star (F x) * zmodChi r α x := by
  rw [zmodFourierCoeff, star_mul', star_inv₀, Complex.star_def, map_natCast, map_sum]
  congr 1
  exact sum_congr rfl fun x _ => by rw [map_mul, ← Complex.star_def, star_star]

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
      rw [star_zmodFourierCoeff, ← mul_assoc, mul_comm (zmodFourierCoeff r F α), mul_assoc,
        Finset.mul_sum]
      congr 1
      exact sum_congr rfl fun x _ => by ring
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
      ∑ α : ι → ZMod r with #(fourierSupport α) = k, ‖zmodFourierCoeff r F α‖ := by
  rw [levelOneNorm]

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
  rw [star_zmodFourierCoeff, zmodFourierCoeff]
  ring

/-- Reindex a nested sum over disjoint level-`t` frequency pairs `(α, β)` as a single sum over the
filtered product finset. -/
private theorem sum_disjointSupport_eq_sum_prod {κ : Type*} [Fintype κ] [DecidableEq κ]
    {r : ℕ} [NeZero r] (t : ℕ) (h : (κ → ZMod r) → (κ → ZMod r) → ℝ) :
    (∑ α : κ → ZMod r with #(fourierSupport α) = t,
      ∑ β : κ → ZMod r with
          #(fourierSupport β) = t ∧ Disjoint (fourierSupport α) (fourierSupport β), h α β) =
      ∑ p ∈ (univ : Finset ((κ → ZMod r) × (κ → ZMod r))).filter (fun p =>
          #(fourierSupport p.1) = t ∧ #(fourierSupport p.2) = t ∧
            Disjoint (fourierSupport p.1) (fourierSupport p.2)), h p.1 p.2 := by
  simp_rw [Finset.sum_filter]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun α _ => ?_
  by_cases hα : #(fourierSupport α) = t
  · simp [hα]
  · simp [hα]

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
    rw [← norm_star (zmodFourierCoeff r g β), ← norm_mul,
      zmodFourierCoeff_mul_star_eq_avg_deriv r f g α β, norm_mul, norm_inv, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq ?_) (by positivity)
    exact sum_congr rfl fun y _ => by rw [norm_mul, norm_star, norm_zmodChi, mul_one]
  let Pset : Finset ((κ → ZMod r) × (κ → ZMod r)) :=
    univ.filter fun p =>
      #(fourierSupport p.1) = t ∧ #(fourierSupport p.2) = t ∧
        Disjoint (fourierSupport p.1) (fourierSupport p.2)
  rw [sum_disjointSupport_eq_sum_prod]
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
          ∑ _y : κ → ZMod r, ((2 * t).choose t : ℝ) * B ^ (2 * t) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => ?_) (by positivity)
        let G : (κ → ZMod r) → ℂ := fun x => f (x + y) * star (g x)
        have hsupp_sub {α β : κ → ZMod r}
            (hdisj : Disjoint (fourierSupport α) (fourierSupport β)) :
            fourierSupport (α - β) = fourierSupport α ∪ fourierSupport β := by
          ext i
          simp only [mem_fourierSupport, mem_union, Pi.sub_apply]
          refine ⟨fun hne => by_contra fun h => by
              push Not at h
              exact hne (by rw [h.1, h.2, sub_self]),
            fun h => h.elim
              (fun ha => by
                have hb0 : β i = 0 := by_contra fun hbn =>
                  Finset.disjoint_left.1 hdisj (mem_fourierSupport.2 ha) (mem_fourierSupport.2 hbn)
                simpa [hb0] using ha)
              (fun hb => by
                have ha0 : α i = 0 := by_contra fun han =>
                  Finset.disjoint_left.1 hdisj (mem_fourierSupport.2 han) (mem_fourierSupport.2 hb)
                simpa [ha0] using hb)⟩
        have hmaps : ∀ p ∈ Pset, p.1 - p.2 ∈ univ.filter (fun γ : κ → ZMod r =>
            #(fourierSupport γ) = 2 * t) := fun p hp => by
          obtain ⟨h1, h2, hdisj⟩ := (mem_filter.1 hp).2
          rw [mem_filter]
          exact ⟨mem_univ _, by rw [hsupp_sub hdisj, card_union_of_disjoint hdisj, h1, h2, two_mul]⟩
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        refine (sum_le_sum (g := fun γ => ((2 * t).choose t : ℝ) * ‖zmodFourierCoeff r G γ‖)
          fun γ hγ => ?_).trans ?_
        · rw [sum_congr rfl fun p hp => by rw [(mem_filter.1 hp).2], sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have hinj : Set.InjOn (fun p : (κ → ZMod r) × (κ → ZMod r) => fourierSupport p.1)
              ↑(Pset.filter fun p => p.1 - p.2 = γ) := fun p₁ hp₁ p₂ hp₂ hEq => by
            rw [mem_coe, mem_filter] at hp₁ hp₂
            have hrec (p : (κ → ZMod r) × (κ → ZMod r))
                (hdisj : Disjoint (fourierSupport p.1) (fourierSupport p.2))
                (hsub : p.1 - p.2 = γ) (i : κ) :
                p.1 i = (if i ∈ fourierSupport p.1 then γ i else 0) ∧
                p.2 i = (if i ∈ fourierSupport p.1 then 0 else -γ i) := by
              by_cases hi : i ∈ fourierSupport p.1
              · have h20 : p.2 i = 0 := by_contra fun h2n =>
                  Finset.disjoint_left.1 hdisj hi (mem_fourierSupport.2 h2n)
                simp [hi, h20, ← hsub]
              · have h10 : p.1 i = 0 := by_contra fun h1n => hi (mem_fourierSupport.2 h1n)
                simp [hi, h10, ← hsub]
            ext i
            · rw [(hrec p₁ (mem_filter.1 hp₁.1).2.2.2 hp₁.2 i).1,
                (hrec p₂ (mem_filter.1 hp₂.1).2.2.2 hp₂.2 i).1,
                show fourierSupport p₁.1 = fourierSupport p₂.1 from hEq]
            · rw [(hrec p₁ (mem_filter.1 hp₁.1).2.2.2 hp₁.2 i).2,
                (hrec p₂ (mem_filter.1 hp₂.1).2.2.2 hp₂.2 i).2,
                show fourierSupport p₁.1 = fourierSupport p₂.1 from hEq]
          have hmaps_pow : ∀ p ∈ Pset.filter (fun p => p.1 - p.2 = γ),
              fourierSupport p.1 ∈ (fourierSupport γ).powersetCard t := fun p hp => by
            obtain ⟨hpP, hsub⟩ := mem_filter.1 hp
            obtain ⟨h1, _, hdisj⟩ := (mem_filter.1 hpP).2
            rw [mem_powersetCard, ← hsub, hsupp_sub hdisj]
            exact ⟨subset_union_left, h1⟩
          exact_mod_cast (Finset.card_le_card_of_injOn _ hmaps_pow hinj).trans_eq
            (by rw [card_powersetCard, (mem_filter.1 hγ).2])
        · rw [← Finset.mul_sum, ← levelOneNorm]
          exact mul_le_mul_of_nonneg_left (hderiv y) (by positivity)
    _ = ((2 * t).choose t : ℝ) * B ^ (2 * t) := by
        rw [sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_pos.ne']

/-- Coordinate-splitting equivalence `(I → α) × ({i // i ∉ I} → α) ≃ (ι → α)` via `spliceFinset`. -/
private def spliceFinsetEquiv (I : Finset ι) (α : Type*) :
    (I → α) × ({i // i ∉ I} → α) ≃ (ι → α) where
  toFun p := spliceFinset I p.1 p.2
  invFun x := (fun i => x i.val, fun j => x j.val)
  left_inv p := by
    ext i
    · simp [spliceFinset, i.property]
    · simp [spliceFinset, i.property]
  right_inv x := funext fun i => by
    dsimp only [spliceFinset]
    split_ifs <;> rfl

/-- Fourier coefficient of `F` factored through fixing coordinates `I` and taking Fourier
transform on the complement `{i // i ∉ I}`. -/
private theorem zmodFourierCoeff_eq_avg_splice (r : ℕ) [NeZero r] (F : (ι → ZMod r) → ℂ)
    (I : Finset ι) (α : ι → ZMod r) :
    zmodFourierCoeff r F α =
      (Fintype.card (I → ZMod r) : ℂ)⁻¹ *
        ∑ z : I → ZMod r,
          zmodFourierCoeff r (fun x' : {i // i ∉ I} → ZMod r => F (spliceFinset I z x'))
            (fun j => α j.val) * star (zmodChi r (fun i : I => α i.val) z) := by
  let e := spliceFinsetEquiv I (ZMod r)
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

private theorem ite_sum_zero {α : Type*} (P : Prop) [Decidable P] (s : Finset α) (g : α → ℝ) :
    (if P then ∑ x ∈ s, g x else 0) = ∑ x ∈ s, if P then g x else 0 := by
  by_cases h : P <;> simp [h]

omit [Fintype ι] in
private theorem card_piFinset_erase_zero {S : Finset ι} {r : ℕ} [NeZero r] :
    #(Fintype.piFinset fun _ : S => (univ.erase (0 : ZMod r))) = (r - 1) ^ #S := by
  simp only [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_coe,
    card_erase_of_mem (mem_univ (0 : ZMod r)), ZMod.card]

/-- Fixed-intersection slice bound for `levelOneNorm_step_le`: for any `I : Finset ι` with `#I ≤ k`,
the sum of `‖F̂(α)‖ * ‖F̂(β)‖` over level-`k` pairs with `fourierSupport α ∩ fourierSupport β = I`
is bounded by `((r - 1) ^ #I * (2 * B) ^ (k - #I)) ^ 2`. -/
private theorem sum_inter_norm_mul_le_sq (r : ℕ) [NeZero r] (F : (ι → ZMod r) → ℂ) {B : ℝ}
    (hB : 0 ≤ B)
    (hderiv : ∀ (I : Finset ι) (z w : I → ZMod r) (y : {i // i ∉ I} → ZMod r) (t : ℕ),
      levelOneNorm r (fun x' => F (spliceFinset I z (x' + y)) * star (F (spliceFinset I w x')))
        (2 * t) ≤ B ^ (2 * t))
    (k : ℕ) (I : Finset ι) :
    (∑ α : ι → ZMod r with #(fourierSupport α) = k,
      ∑ β : ι → ZMod r with
          #(fourierSupport β) = k ∧ fourierSupport α ∩ fourierSupport β = I,
        ‖zmodFourierCoeff r F α‖ * ‖zmodFourierCoeff r F β‖) ≤
      (((r : ℝ) - 1) ^ #I * (2 * B) ^ (k - #I)) ^ 2 := by
  let e_freq := spliceFinsetEquiv I (ZMod r)
  let t := k - #I
  let Fz (z : I → ZMod r) (x' : {i // i ∉ I} → ZMod r) : ℂ := F (spliceFinset I z x')
  let avgNorm (α' : {i // i ∉ I} → ZMod r) : ℝ :=
    (Fintype.card (I → ZMod r) : ℝ)⁻¹ * ∑ z : I → ZMod r, ‖zmodFourierCoeff r (Fz z) α'‖
  have havg_nonneg (a) : 0 ≤ avgNorm a :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => norm_nonneg _)
  have hval (vI : I → ZMod r) (v' : {i // i ∉ I} → ZMod r) (j : {i // i ∉ I}) :
      e_freq (vI, v') j.val = v' j := by simp [e_freq, spliceFinsetEquiv, spliceFinset, j.property]
  have havg_norm (vI : I → ZMod r) (v' : {i // i ∉ I} → ZMod r) :
      ‖zmodFourierCoeff r F (e_freq (vI, v'))‖ ≤ avgNorm v' := by
    rw [zmodFourierCoeff_eq_avg_splice r F I (e_freq (vI, v')),
      show (fun j => e_freq (vI, v') j.val) = v' from funext (hval vI v'),
      norm_mul, norm_inv, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq
      (sum_congr rfl fun _ _ => by rw [norm_mul, norm_star, norm_zmodChi, mul_one])) (by positivity)
  have hsupp_out {vI : I → ZMod r} {v' : {i // i ∉ I} → ZMod r}
      (hIsub : I ⊆ fourierSupport (e_freq (vI, v'))) :
      #(fourierSupport v') = #(fourierSupport (e_freq (vI, v'))) - #I := by
    rw [← card_sdiff_of_subset hIsub]
    exact Finset.card_bij (fun j _ => j.val)
      (fun j hj => mem_sdiff.2 ⟨mem_fourierSupport.2 (hval vI v' j ▸ mem_fourierSupport.1 hj),
        j.property⟩)
      (fun _ _ _ _ hEq => Subtype.ext hEq)
      (fun i hi => ⟨⟨i, (mem_sdiff.1 hi).2⟩,
        mem_fourierSupport.2 (hval vI v' ⟨i, (mem_sdiff.1 hi).2⟩ ▸
          mem_fourierSupport.1 (mem_sdiff.1 hi).1), rfl⟩)
  have hdisj_out {αI βI : I → ZMod r} {α' β' : {i // i ∉ I} → ZMod r}
      (hinter : fourierSupport (e_freq (αI, α')) ∩ fourierSupport (e_freq (βI, β')) = I) :
      Disjoint (fourierSupport α') (fourierSupport β') :=
    Finset.disjoint_left.2 fun j hjα hjβ => j.property <| hinter.subset <| mem_inter.2
      ⟨mem_fourierSupport.2 (hval αI α' j ▸ mem_fourierSupport.1 hjα),
       mem_fourierSupport.2 (hval βI β' j ▸ mem_fourierSupport.1 hjβ)⟩
  let nzI : Finset (I → ZMod r) := Fintype.piFinset fun _ : I => univ.erase (0 : ZMod r)
  have hmem_nzI {vI : I → ZMod r} {v' : {i // i ∉ I} → ZMod r}
      (hsub : I ⊆ fourierSupport (e_freq (vI, v'))) : vI ∈ nzI :=
    Fintype.mem_piFinset.2 fun i => mem_erase.2 ⟨by
      simpa [e_freq, spliceFinsetEquiv, spliceFinset, i.property] using
        mem_fourierSupport.1 (hsub i.property), mem_univ _⟩
  calc _ ≤ ∑ _αI ∈ nzI, ∑ _βI ∈ nzI, ∑ α' : {i // i ∉ I} → ZMod r with #(fourierSupport α') = t,
          ∑ β' : {i // i ∉ I} → ZMod r with
            #(fourierSupport β') = t ∧ Disjoint (fourierSupport α') (fourierSupport β'),
            avgNorm α' * avgNorm β' := by
        simp_rw [Finset.sum_filter, ite_sum_zero]
        rw [← Fintype.sum_equiv e_freq _ _ (fun _ => rfl), Fintype.sum_prod_type]
        simp_rw [← Fintype.sum_equiv e_freq _ _ (fun _ => rfl), Fintype.sum_prod_type]
        rw [← Finset.sum_subset (subset_univ nzI) fun αI _ hαI =>
          sum_eq_zero fun α' _ => sum_eq_zero fun βI _ => sum_eq_zero fun β' _ => by
            split_ifs with h1 h2
            · exact absurd (hmem_nzI (h2.2.symm.subset.trans inter_subset_left)) hαI
            all_goals rfl]
        refine sum_le_sum fun αI _ => ?_
        rw [Finset.sum_comm, ← Finset.sum_subset (subset_univ nzI) fun βI _ hβI =>
          sum_eq_zero fun α' _ => sum_eq_zero fun β' _ => by
            split_ifs with h1 h2
            · exact absurd (hmem_nzI (h2.2.symm.subset.trans inter_subset_right)) hβI
            all_goals rfl]
        refine sum_le_sum fun βI _ => sum_le_sum fun α' _ => sum_le_sum fun β' _ => ?_
        split_ifs with h1 h2 h3 h4
        · exact mul_le_mul (havg_norm αI α') (havg_norm βI β') (norm_nonneg _) (havg_nonneg α')
        · exact absurd ⟨(hsupp_out (h2.2.symm.subset.trans inter_subset_right)).trans
            (congrArg (· - #I) h2.1), hdisj_out h2.2⟩ h4
        · exact absurd ((hsupp_out (h2.2.symm.subset.trans inter_subset_left)).trans
            (congrArg (· - #I) h1)) h3
        all_goals first | exact le_rfl | exact mul_nonneg (havg_nonneg α') (havg_nonneg β')
    _ ≤ ∑ _αI ∈ nzI, ∑ _βI ∈ nzI, ((2 * t).choose t : ℝ) * B ^ (2 * t) := by
        refine sum_le_sum fun _ _ => sum_le_sum fun _ _ => ?_
        have hmul (a b : {i // i ∉ I} → ZMod r) : avgNorm a * avgNorm b =
            (Fintype.card ((I → ZMod r) × (I → ZMod r)) : ℝ)⁻¹ *
              ∑ zw : (I → ZMod r) × (I → ZMod r),
                ‖zmodFourierCoeff r (Fz zw.1) a‖ * ‖zmodFourierCoeff r (Fz zw.2) b‖ := by
          dsimp only [avgNorm]
          rw [Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type,
            mul_mul_mul_comm, Finset.sum_mul_sum, Finset.mul_sum]
        rw [sum_disjointSupport_eq_sum_prod]
        simp_rw [hmul, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        calc _ ≤ (Fintype.card ((I → ZMod r) × (I → ZMod r)) : ℝ)⁻¹ *
                ∑ _zw : (I → ZMod r) × (I → ZMod r), ((2 * t).choose t : ℝ) * B ^ (2 * t) :=
              mul_le_mul_of_nonneg_left (sum_le_sum fun zw _ =>
                (sum_disjointSupport_eq_sum_prod t fun a b =>
                  ‖zmodFourierCoeff r (Fz zw.1) a‖ * ‖zmodFourierCoeff r (Fz zw.2) b‖).symm.trans_le
                  (sum_disjoint_norm_mul_le r (Fz zw.1) (Fz zw.2) t fun y =>
                    hderiv I zw.1 zw.2 y t)) (by positivity)
          _ = ((2 * t).choose t : ℝ) * B ^ (2 * t) := by
              rw [sum_const, card_univ, nsmul_eq_mul,
                inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
    _ ≤ (((r : ℝ) - 1) ^ #I) ^ 2 * ((4 : ℝ) ^ t * B ^ (2 * t)) := by
        rw [sum_const, nsmul_eq_mul, sum_const, nsmul_eq_mul, ← mul_assoc, ← sq,
          card_piFinset_erase_zero, Nat.cast_pow, Nat.cast_sub (NeZero.pos r), Nat.cast_one]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (choose_two_mul_le_four_pow t) (by positivity)) (by positivity)
    _ = (((r : ℝ) - 1) ^ #I * (2 * B) ^ (k - #I)) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, ← pow_mul (2 : ℝ), ← pow_mul B, mul_comm (k - #I) 2,
          pow_mul (2 : ℝ), show (2 : ℝ) ^ 2 = 4 by norm_num]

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
  have hr1 : (0 : ℝ) ≤ (r : ℝ) - 1 := by cast_linarith only [NeZero.pos r]
  set L : ℝ := levelOneNorm r F k
  have hL_nonneg : 0 ≤ L := levelOneNorm_nonneg r F k
  let S (I : Finset ι) : ℝ :=
    ∑ α : ι → ZMod r with #(fourierSupport α) = k,
      ∑ β : ι → ZMod r with #(fourierSupport β) = k ∧ fourierSupport α ∩ fourierSupport β = I,
        ‖zmodFourierCoeff r F α‖ * ‖zmodFourierCoeff r F β‖
  let T (I : Finset ι) : ℝ :=
    ∑ α : ι → ZMod r with #(fourierSupport α) = k ∧ I ⊆ fourierSupport α, ‖zmodFourierCoeff r F α‖
  have hbound1 (I : Finset ι) : S I ≤ T I ^ 2 := by
    rw [sq, Finset.sum_mul_sum, show S I =
        ∑ α : ι → ZMod r with #(fourierSupport α) = k ∧ I ⊆ fourierSupport α,
          ∑ β : ι → ZMod r with #(fourierSupport β) = k ∧ fourierSupport α ∩ fourierSupport β = I,
            ‖zmodFourierCoeff r F α‖ * ‖zmodFourierCoeff r F β‖ by
      simp only [S, Finset.sum_filter]
      refine sum_congr rfl fun α _ => ?_
      by_cases hα : #(fourierSupport α) = k
      · by_cases hI : I ⊆ fourierSupport α
        · simp [hα, hI]
        · simp only [hα, hI, and_false, ↓reduceIte]
          exact sum_eq_zero fun β _ => by
            split_ifs with hβ
            · exact absurd (hβ.2 ▸ inter_subset_left) hI
            · rfl
      · simp [hα]]
    exact sum_le_sum fun α _ => sum_le_sum_of_subset_of_nonneg
      (fun β hβ => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hβ).2.1,
        (mem_filter.1 hβ).2.2 ▸ inter_subset_right⟩)
      (fun _ _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hgeom (I : Finset ι) : S I ≤ T I * (((r : ℝ) - 1) ^ #I * (2 * B) ^ (k - #I)) := by
    set U : ℝ := ((r : ℝ) - 1) ^ #I * (2 * B) ^ (k - #I)
    have hS0 : 0 ≤ S I := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
    have hTU : 0 ≤ T I * U := mul_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
    have hsq : S I ^ 2 ≤ (T I * U) ^ 2 := by
      rw [sq, mul_pow]
      exact mul_le_mul (hbound1 I) (sum_inter_norm_mul_le_sq r F hB hderiv k I) hS0 (sq_nonneg _)
    nlinarith
  have hLsq : L ^ 2 = ∑ j ∈ range (k + 1), ∑ I : Finset ι with #I = j, S I := by
    rw [show L = levelOneNorm r F k from rfl, sq, levelOneNorm, Finset.sum_mul_sum,
      show (∑ α : ι → ZMod r with #(fourierSupport α) = k,
            ∑ β : ι → ZMod r with #(fourierSupport β) = k,
              ‖zmodFourierCoeff r F α‖ * ‖zmodFourierCoeff r F β‖) =
          ∑ I : Finset ι with #I ≤ k, S I by
        symm
        simp only [S]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun α hα => ?_
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun β => fourierSupport α ∩ fourierSupport β)
          (t := univ.filter (fun I : Finset ι => #I ≤ k)) fun _ _ => mem_filter.2
            ⟨mem_univ _, (card_le_card inter_subset_left).trans_eq (mem_filter.1 hα).2⟩]
        exact sum_congr rfl fun I _ => sum_congr (by ext β; simp) fun _ _ => rfl,
      ← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := range (k + 1)) fun I hI =>
        mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hI).2)]
    refine sum_congr rfl fun j hj => sum_congr ?_ fun _ _ => rfl
    ext I
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ Nat.le_of_lt_succ (mem_range.1 hj), h⟩⟩
  have hsumT (j : ℕ) : ∑ I : Finset ι with #I = j, T I = (k.choose j : ℝ) * L := by
    have hswap : (∑ I : Finset ι with #I = j, T I) =
        ∑ α : ι → ZMod r with #(fourierSupport α) = k,
          ∑ I : Finset ι with #I = j ∧ I ⊆ fourierSupport α, ‖zmodFourierCoeff r F α‖ := by
      simp_rw [T, Finset.sum_filter, ite_sum_zero]
      rw [Finset.sum_comm]
      exact sum_congr rfl fun α _ => sum_congr rfl fun I _ => by
        by_cases hI : #I = j <;> by_cases hα : #(fourierSupport α) = k <;> simp [hI, hα]
    rw [hswap, show L = levelOneNorm r F k from rfl, levelOneNorm, Finset.mul_sum]
    refine sum_congr rfl fun α hα => ?_
    rw [show (univ.filter fun I : Finset ι => #I = j ∧ I ⊆ fourierSupport α) =
        (fourierSupport α).powersetCard j by ext I; simp [mem_powersetCard, and_comm],
      sum_const, card_powersetCard, (mem_filter.1 hα).2, nsmul_eq_mul]
  have hLsq_le : L ^ 2 ≤ L * ((r - 1 : ℝ) + 2 * B) ^ k := by
    rw [hLsq]
    calc ∑ j ∈ range (k + 1), ∑ I : Finset ι with #I = j, S I
        ≤ ∑ j ∈ range (k + 1), ∑ I : Finset ι with #I = j,
            T I * (((r : ℝ) - 1) ^ j * (2 * B) ^ (k - j)) :=
          sum_le_sum fun j _ => sum_le_sum fun I hI => by
            simpa only [(mem_filter.1 hI).2] using hgeom I
      _ = ∑ j ∈ range (k + 1), ((k.choose j : ℝ) * L) * (((r : ℝ) - 1) ^ j * (2 * B) ^ (k - j)) :=
          sum_congr rfl fun j _ => by rw [← Finset.sum_mul, hsumT j]
      _ = L * ∑ j ∈ range (k + 1), ((r : ℝ) - 1) ^ j * (2 * B) ^ (k - j) * (k.choose j : ℝ) := by
          rw [Finset.mul_sum]
          exact sum_congr rfl fun j _ => by ring
      _ = L * ((r - 1 : ℝ) + 2 * B) ^ k := by rw [← add_pow]
  rcases hL_nonneg.eq_or_lt with h0 | hpos
  · rw [← h0]
    positivity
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
theorem levelOneNorm_modulus_reduction.{u} {m p m' : ℕ} [NeZero m] [NeZero p] [NeZero m']
    (hm : 2 ≤ m) (hp : p = m.minFac) (hmp : m = p * m') {d : ℕ} {B₀ : ℝ} (hB₀ : 1 ≤ B₀)
    (hbase : ∀ (κ : Type u) [Fintype κ] [DecidableEq κ] (R : (κ → ZMod p) → ZMod m'),
      R ∈ modLowDegree p m' κ (d * (p - 1)) → ∀ k,
        levelOneNorm p (fun x => ZMod.stdAddChar (R x)) k ≤ B₀ ^ k)
    {ι : Type u} [Fintype ι] [DecidableEq ι] {P : (ι → ZMod p) → ZMod m}
    (hP : P ∈ modLowDegree p m ι d) (k : ℕ) :
    levelOneNorm p (fun x => ZMod.stdAddChar (P x)) k ≤ (2 ^ d * (p : ℝ) * B₀) ^ k := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hp ▸ Nat.minFac_prime (by omega)).two_le
  let C (t : ℕ) : ℝ := 2 ^ t * B₀ + (2 ^ t - 1) * ((p : ℝ) - 1)
  have hC_nonneg (t : ℕ) : 0 ≤ C t := by
    have : (1 : ℝ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
    nlinarith
  have hC_succ (t : ℕ) : ((p : ℝ) - 1) + 2 * C t = C (t + 1) := by
    simp only [C, pow_succ']
    ring
  have hind : ∀ t ≤ d, ∀ (I : Finset ι) (y : Fin (d - t) → ι → ZMod p)
      (z : ι → ZMod p) (w : I → ZMod p) (k : ℕ),
      levelOneNorm p (fun x' : {i // i ∉ I} → ZMod p =>
        ZMod.stdAddChar (iterDeriv y P (spliceFinset I w x' + z))) k ≤ (C t) ^ k := by
    intro t
    induction t with
    | zero =>
      intro _ I y z w k
      obtain ⟨c, R, hR, hReq⟩ := iterDeriv_eq_const_add_mul_modLowDegree hm hp hmp hP y z
      rw [show C 0 = B₀ by simp [C], show (fun x' : {i // i ∉ I} → ZMod p =>
          (ZMod.stdAddChar (iterDeriv y P (spliceFinset I w x' + z)) : ℂ)) =
          fun x' => ZMod.stdAddChar c * ZMod.stdAddChar (R (spliceFinset I w x')) from
        funext fun x' => by rw [hReq, AddChar.map_add_eq_mul, stdAddChar_mul_liftMod hmp],
        levelOneNorm_const_mul, AddChar.norm_apply, one_mul]
      exact hbase {i // i ∉ I} _ (spliceFinset_mem_modLowDegree I w hR) k
    | succ t ih =>
      intro ht I y z w k
      rw [← hC_succ t]
      refine levelOneNorm_step_le p _ (hC_nonneg t) (fun J u₁ u₂ δ s => ?_) k
      let I' : Finset ι := I ∪ J.map (Function.Embedding.subtype _)
      have hmemI' (i : ι) (hI : i ∉ I) : i ∈ I' ↔ (⟨i, hI⟩ : {i // i ∉ I}) ∈ J := by
        simp only [I', mem_union, hI, false_or, mem_map, Function.Embedding.subtype_apply]
        exact ⟨fun ⟨b, hb, hEq⟩ => (Subtype.ext hEq : b = ⟨i, hI⟩) ▸ hb,
          fun hJ => ⟨⟨i, hI⟩, hJ, rfl⟩⟩
      let eComp : {j : {i // i ∉ I} // j ∉ J} ≃ {i : ι // i ∉ I'} :=
        { toFun a := ⟨a.val.val, fun h => a.property ((hmemI' _ a.val.property).1 h)⟩
          invFun b := ⟨⟨b.val, fun hI => b.property (mem_union_left _ hI)⟩,
            fun hJ => b.property ((hmemI' _ _).2 hJ)⟩
          left_inv _ := rfl, right_inv _ := rfl }
      let w' : I' → ZMod p := fun i =>
        if hI : i.val ∈ I then w ⟨i.val, hI⟩ else u₂ ⟨⟨i.val, hI⟩, (hmemI' _ hI).1 i.property⟩
      let Δy : ι → ZMod p := fun i =>
        if hI : i ∈ I then 0
        else if hJ : (⟨i, hI⟩ : {i // i ∉ I}) ∈ J then u₁ ⟨⟨i, hI⟩, hJ⟩ - u₂ ⟨⟨i, hI⟩, hJ⟩
        else δ ⟨⟨i, hI⟩, hJ⟩
      have hsplice2 (x'' : {j : {i // i ∉ I} // j ∉ J} → ZMod p) :
          spliceFinset I w (spliceFinset J u₂ x'') = spliceFinset I' w' (x'' ∘ eComp.symm) := by
        funext i
        dsimp only [spliceFinset, w', eComp, Function.comp_apply]
        by_cases hI : i ∈ I
        · simp [hI, show i ∈ I' from mem_union_left _ hI]
        · by_cases hJ : (⟨i, hI⟩ : {i // i ∉ I}) ∈ J <;> simp [hI, hJ, hmemI' i hI]
      have hsplice1 (x'' : {j : {i // i ∉ I} // j ∉ J} → ZMod p) :
          spliceFinset I w (spliceFinset J u₁ (x'' + δ)) =
            spliceFinset I' w' (x'' ∘ eComp.symm) + Δy := by
        funext i
        rw [Pi.add_apply, ← hsplice2 x'']
        dsimp only [spliceFinset, Δy]
        by_cases hI : i ∈ I
        · simp [hI]
        · by_cases hJ : (⟨i, hI⟩ : {i // i ∉ I}) ∈ J <;> simp [hI, hJ, Pi.add_apply]
      have hlen : d - (t + 1) + 1 = d - t := by omega
      let y' : Fin (d - t) → ι → ZMod p := (Fin.cons Δy y) ∘ finCongr hlen.symm
      let g (x : {i : ι // i ∉ I'} → ZMod p) : ℂ :=
        ZMod.stdAddChar (iterDeriv y' P (spliceFinset I' w' x + z))
      rw [show (fun x'' : {j : {i // i ∉ I} // j ∉ J} → ZMod p =>
            ZMod.stdAddChar (iterDeriv y P (spliceFinset I w (spliceFinset J u₁ (x'' + δ)) + z)) *
              star (ZMod.stdAddChar
                (iterDeriv y P (spliceFinset I w (spliceFinset J u₂ x'') + z)))) =
          fun x'' => g (x'' ∘ eComp.symm) from
        funext fun x'' => by
          rw [Complex.star_def, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul,
            ← sub_eq_add_neg, hsplice1, hsplice2]
          congr 1
          rw [add_right_comm, iterDeriv_sub_shift]
          exact (iterDeriv_cast hlen (Fin.cons Δy y) P _).symm,
        levelOneNorm_comp_equiv p eComp g]
      exact ih (by omega) I' y' z w' (2 * s)
  let y0 : Fin (d - d) → ι → ZMod p := Fin.elim0 ∘ finCongr (Nat.sub_self d)
  let eEmpty : ι ≃ {i : ι // i ∉ (∅ : Finset ι)} :=
    { toFun i := ⟨i, notMem_empty i⟩, invFun j := j.val, left_inv _ := rfl, right_inv _ := rfl }
  let w0 : (∅ : Finset ι) → ZMod p := fun i => absurd i.property (notMem_empty _)
  let g0 (x : {i : ι // i ∉ (∅ : Finset ι)} → ZMod p) : ℂ :=
    ZMod.stdAddChar (iterDeriv y0 P (spliceFinset (∅ : Finset ι) w0 x + 0))
  rw [show (fun x : ι → ZMod p => (ZMod.stdAddChar (P x) : ℂ)) =
      fun x => g0 (x ∘ eEmpty.symm) from funext fun x => congrArg ZMod.stdAddChar <| by
      rw [add_zero, show iterDeriv y0 P = P from funext fun u =>
        (iterDeriv_cast (Nat.sub_self d).symm Fin.elim0 P u).trans
          (congrFun (iterDeriv_zero Fin.elim0 P) u)]
      exact congrArg P (funext fun i => by simp [spliceFinset, eEmpty]),
    levelOneNorm_comp_equiv p eEmpty g0]
  refine (hind d le_rfl ∅ y0 0 w0 k).trans (pow_le_pow_left₀ (hC_nonneg d) ?_ k)
  have : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  nlinarith [mul_nonneg (show 0 ≤ (2 : ℝ) ^ d * (B₀ - 1) + 1 by nlinarith)
    (by linarith : (0 : ℝ) ≤ p - 1)]

/-- Truncated coordinate embedding `ZMod p → ZMod r` sending `u` with `u.val < r` to
`(u.val : ZMod r)` and `u` with `r ≤ u.val` to `0`. -/
@[expose] def truncMod (p r : ℕ) (u : ZMod p) : ZMod r :=
  if u.val < r then (u.val : ZMod r) else 0

/-- Sum of `ZMod.stdAddChar (a * truncMod p r u)` over `u : ZMod p` equals `p - r` for `a ≠ 0`
and `r ≤ p`. -/
theorem sum_stdAddChar_truncMod {p r : ℕ} [NeZero p] [NeZero r] (hrp : r ≤ p)
    {a : ZMod r} (ha : a ≠ 0) :
    ∑ u : ZMod p, ZMod.stdAddChar (a * truncMod p r u) = ((p - r : ℕ) : ℂ) := by
  let e : {u : ZMod p // u.val < r} ≃ ZMod r :=
    { toFun u := (u.val.val : ZMod r)
      invFun b := ⟨(b.val : ZMod p), by
        rw [ZMod.val_natCast_of_lt ((ZMod.val_lt b).trans_le hrp)]
        exact ZMod.val_lt b⟩
      left_inv u := Subtype.ext (ZMod.val_injective p (by
        rw [ZMod.val_natCast_of_lt ((ZMod.val_lt _).trans_le hrp),
          ZMod.val_natCast_of_lt u.property]))
      right_inv b := by
        simp only [ZMod.val_natCast_of_lt ((ZMod.val_lt b).trans_le hrp), ZMod.natCast_zmod_val] }
  rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset (ZMod p)) (fun u => u.val < r)]
  have hlt : ∑ u : ZMod p with u.val < r, ZMod.stdAddChar (a * truncMod p r u) = 0 := by
    rw [← Finset.sum_coe_sort,
      Fintype.sum_equiv (Equiv.subtypeEquivRight fun u => by simp)
        (fun u : {u : ZMod p // u ∈ univ.filter fun u : ZMod p => u.val < r} =>
          ZMod.stdAddChar (a * truncMod p r u.val))
        (fun u : {u : ZMod p // u.val < r} => ZMod.stdAddChar (a * truncMod p r u.val))
        (fun _ => rfl),
      Fintype.sum_equiv e _ (fun b => ZMod.stdAddChar (a * b))
        (fun u => by simp [truncMod, u.property, e]),
      sum_stdAddChar_mul, ite_eq_right ha]
  have hge : ∑ u : ZMod p with ¬u.val < r, ZMod.stdAddChar (a * truncMod p r u) =
      ((p - r : ℕ) : ℂ) := by
    rw [sum_congr rfl fun u hu => by
        rw [truncMod, ite_eq_right (mem_filter.1 hu).2, mul_zero, AddChar.map_zero_eq_one],
      sum_const, nsmul_eq_mul, mul_one]
    have hcard_lt : #(univ.filter fun u : ZMod p => u.val < r) = r := by
      simpa only [Fintype.card_subtype, ZMod.card] using Fintype.card_congr e
    have hadd := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (ZMod p))) (fun u : ZMod p => u.val < r)
    rw [hcard_lt, card_univ, ZMod.card] at hadd
    rw [show #(univ.filter fun u : ZMod p => ¬u.val < r) = p - r by omega]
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
    rw [Nat.cast_sub hrp.le]
    have hnum : (p : ℝ) ≤ (p : ℝ) ^ 2 - ((p : ℝ) - r) ^ 2 := by cast_nlinarith only [hr, hrp]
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

/-- Shift-averaging Fourier identity for the coordinatewise truncated embedding `truncMod p r`:
averaging the `ZMod p`-Fourier coefficient of `u ↦ F(z + truncMod p r ∘ u)` against `conj(χ_α(z))`
factors `F̂(α)` by the coordinatewise 1D transfer product `∏ i, M (α i) (β i)`. -/
private theorem zmodFourierCoeff_truncMod_shift_avg {p r : ℕ} [NeZero p] [NeZero r]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (F : (ι → ZMod r) → ℂ)
    (α : ι → ZMod r) (β : ι → ZMod p) :
    (Fintype.card (ι → ZMod r) : ℂ)⁻¹ *
      ∑ z : ι → ZMod r,
        zmodFourierCoeff p (fun u => F (z + fun i => truncMod p r (u i))) β *
          star (zmodChi r α z) =
    zmodFourierCoeff r F α *
      ∏ i : ι, ((p : ℂ)⁻¹ *
        ∑ u : ZMod p,
          ZMod.stdAddChar (α i * truncMod p r u) * star (ZMod.stdAddChar (β i * u))) := by
  let M (a : ZMod r) (b : ZMod p) : ℂ :=
    (p : ℂ)⁻¹ * ∑ u : ZMod p, ZMod.stdAddChar (a * truncMod p r u) * star (ZMod.stdAddChar (b * u))
  have hcard_r_ne : (Fintype.card (ι → ZMod r) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hcard_p_eq : (Fintype.card (ι → ZMod p) : ℂ) = (p : ℂ) ^ Fintype.card ι := by
    simp [Fintype.card_pi]
  have hG_coeff (z : ι → ZMod r) :
      zmodFourierCoeff p (fun u => F (z + fun i => truncMod p r (u i))) β =
        ∑ γ : ι → ZMod r, zmodFourierCoeff r F γ * zmodChi r γ z * ∏ i : ι, M (γ i) (β i) := by
    rw [zmodFourierCoeff]
    have hexp (u : ι → ZMod p) :
        F (z + fun i => truncMod p r (u i)) = ∑ γ : ι → ZMod r,
          zmodFourierCoeff r F γ * zmodChi r γ z *
            ∏ i : ι, ZMod.stdAddChar (γ i * truncMod p r (u i)) := by
      rw [← sum_zmodFourierCoeff_mul_chi r F]
      exact sum_congr rfl fun γ _ => by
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
      exact congrArg _ (Fintype.prod_sum fun i a =>
        ZMod.stdAddChar (γ i * truncMod p r a) * star (ZMod.stdAddChar (β i * a))).symm
    rw [hprod_u, hcard_p_eq, ← inv_pow, ← mul_assoc, mul_comm ((p : ℂ)⁻¹ ^ Fintype.card ι),
      mul_assoc]
    congr 1
    simp only [M, Finset.prod_mul_distrib, Finset.prod_const, card_univ]
  simp_rw [hG_coeff, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_eq_single α]
  · have hterm (z : ι → ZMod r) :
        zmodFourierCoeff r F α * zmodChi r α z * (∏ i, M (α i) (β i)) * star (zmodChi r α z) =
        zmodFourierCoeff r F α * ∏ i, M (α i) (β i) := by
      have h1 : zmodChi r α z * star (zmodChi r α z) = 1 := by
        rw [← zmodChi_neg_left, ← zmodChi_add_left, add_neg_cancel, zmodChi_zero_left]
      linear_combination (zmodFourierCoeff r F α * ∏ i, M (α i) (β i)) * h1
    simp_rw [hterm]
    rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard_r_ne, one_mul]
  · intro γ _ hγα
    have hsum0 : ∑ z : ι → ZMod r,
        zmodFourierCoeff r F γ * zmodChi r γ z * (∏ i, M (γ i) (β i)) * star (zmodChi r α z) =
        0 := by
      have hterm (z : ι → ZMod r) :
          zmodFourierCoeff r F γ * zmodChi r γ z * (∏ i, M (γ i) (β i)) * star (zmodChi r α z) =
          (zmodFourierCoeff r F γ * ∏ i, M (γ i) (β i)) * zmodChi r (γ - α) z := by
        rw [zmodChi_sub_left]
        ring
      simp_rw [hterm, ← Finset.mul_sum, sum_zmodChi]
      simp [sub_ne_zero.2 hγα]
    rw [hsum0, mul_zero]
  · intro hα
    exact absurd (mem_univ α) hα

/-- **Domain reduction for Fourier growth** (original clean-room proof after the abstract of
[LeeLovettNareddyViola2026]):
if `m ≥ 2`, `p = m.minFac`, `2 ≤ r < p`, and every `Q ∈ modLowDegree p m ι (d * (p - 1))`
satisfies `levelOneNorm p (fun u => ZMod.stdAddChar (Q u)) k ≤ B ^ k`, then every
`P ∈ modLowDegree r m ι d` satisfies
`levelOneNorm r (fun x => ZMod.stdAddChar (P x)) k ≤ (p * (r - 1) * B) ^ k`. -/
theorem levelOneNorm_domain_reduction {m p r : ℕ} [NeZero m] [NeZero p] [NeZero r]
    (hp : p = m.minFac) (hr : 2 ≤ r) (hrp : r < p) {d : ℕ} {B : ℝ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hupper : ∀ Q ∈ modLowDegree p m ι (d * (p - 1)), ∀ k,
      levelOneNorm p (fun u => ZMod.stdAddChar (Q u)) k ≤ B ^ k)
    {P : (ι → ZMod r) → ZMod m} (hP : P ∈ modLowDegree r m ι d) (k : ℕ) :
    levelOneNorm r (fun x => ZMod.stdAddChar (P x)) k ≤ ((p : ℝ) * ((r : ℝ) - 1) * B) ^ k := by
  let F : (ι → ZMod r) → ℂ := fun x => ZMod.stdAddChar (P x)
  let M (a : ZMod r) (b : ZMod p) : ℂ :=
    (p : ℂ)⁻¹ * ∑ u : ZMod p, ZMod.stdAddChar (a * truncMod p r u) * star (ZMod.stdAddChar (b * u))
  let bfreq (a : ZMod r) : ZMod p :=
    if h : a ≠ 0 then
      Classical.choose (exists_freq_truncMod_norm_ge (p := p) (r := r) (by omega) hrp h)
    else 0
  have hbfreq_spec {a : ZMod r} (ha : a ≠ 0) : bfreq a ≠ 0 ∧ (p : ℝ)⁻¹ ≤ ‖M a (bfreq a)‖ := by
    simpa only [bfreq, dite_eq_left ha] using
      Classical.choose_spec (exists_freq_truncMod_norm_ge (p := p) (r := r) (by omega) hrp ha)
  let liftFreq (α : ι → ZMod r) : ι → ZMod p := fun i => bfreq (α i)
  have hsupp_lift (α : ι → ZMod r) : fourierSupport (liftFreq α) = fourierSupport α := by
    ext i
    simp only [mem_fourierSupport, liftFreq]
    exact ⟨fun hne ha0 => hne (by simp [bfreq, ha0]), fun ha => (hbfreq_spec ha).1⟩
  let G (z : ι → ZMod r) (u : ι → ZMod p) : ℂ := F (z + fun i => truncMod p r (u i))
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  have hcard_r_pos : (0 : ℝ) < Fintype.card (ι → ZMod r) := by exact_mod_cast Fintype.card_pos
  have hpt (α : ι → ZMod r) (hα : #(fourierSupport α) = k) :
      ((p : ℝ)⁻¹) ^ k * ‖zmodFourierCoeff r F α‖ ≤
        (Fintype.card (ι → ZMod r) : ℝ)⁻¹ *
          ∑ z : ι → ZMod r, ‖zmodFourierCoeff p (G z) (liftFreq α)‖ := by
    have hprod_lb : ((p : ℝ)⁻¹) ^ k ≤ ‖∏ i : ι, M (α i) (liftFreq α i)‖ := by
      have h0 : ∏ i ∈ univ.filter (fun i => ¬ α i ≠ 0), ‖M (α i) (liftFreq α i)‖ = 1 :=
        prod_eq_one fun i hi => by
          simp [not_not.1 (mem_filter.1 hi).2, liftFreq, bfreq, M, ZMod.card,
            inv_mul_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne p) : (p : ℂ) ≠ 0)]
      rw [norm_prod, ← Finset.prod_filter_mul_prod_filter_not univ (fun i => α i ≠ 0), h0, mul_one,
        show univ.filter (fun i => α i ≠ 0) = fourierSupport α from rfl, ← hα, ← prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => by positivity)
        fun i hi => (hbfreq_spec (mem_fourierSupport.1 hi)).2
    calc ((p : ℝ)⁻¹) ^ k * ‖zmodFourierCoeff r F α‖
        ≤ ‖zmodFourierCoeff r F α * ∏ i : ι, M (α i) (liftFreq α i)‖ := by
          rw [norm_mul, mul_comm ((p : ℝ)⁻¹ ^ k)]
          exact mul_le_mul_of_nonneg_left hprod_lb (norm_nonneg _)
      _ = ‖(Fintype.card (ι → ZMod r) : ℂ)⁻¹ *
            ∑ z : ι → ZMod r, zmodFourierCoeff p (G z) (liftFreq α) * star (zmodChi r α z)‖ := by
          rw [← zmodFourierCoeff_truncMod_shift_avg F α (liftFreq α)]
      _ ≤ (Fintype.card (ι → ZMod r) : ℝ)⁻¹ *
            ∑ z : ι → ZMod r, ‖zmodFourierCoeff p (G z) (liftFreq α)‖ := by
          rw [norm_mul, norm_inv, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq
            (sum_congr rfl fun _ _ => by rw [norm_mul, norm_star, norm_zmodChi, mul_one]))
            (by positivity)
  have hfiber_card (β : ι → ZMod p) (hβ : #(fourierSupport β) = k) :
      #((univ.filter fun α : ι → ZMod r => #(fourierSupport α) = k).filter
        fun α => liftFreq α = β) ≤ (r - 1) ^ k := by
    let S := fourierSupport β
    have hsupp_eq {α : ι → ZMod r} (hα : liftFreq α = β) : fourierSupport α = S :=
      (hsupp_lift α).symm.trans (congrArg fourierSupport hα)
    refine (Finset.card_le_card_of_injOn (fun α : ι → ZMod r => fun i : S => α i.val)
      (t := Fintype.piFinset fun _ : S => univ.erase (0 : ZMod r))
      (fun α hα => Fintype.mem_piFinset.2 fun i => mem_erase.2
        ⟨mem_fourierSupport.1 ((hsupp_eq (mem_filter.1 hα).2).symm ▸ i.property), mem_univ _⟩)
      (fun α₁ hα₁ α₂ hα₂ hEq => funext fun i => by
        by_cases hi : i ∈ S
        · exact congrFun hEq ⟨i, hi⟩
        · have h0 {α} (h : liftFreq α = β) : α i = 0 :=
            by_contra fun hn => hi (hsupp_eq h ▸ mem_fourierSupport.2 hn)
          rw [h0 (mem_filter.1 (mem_coe.1 hα₁)).2,
            h0 (mem_filter.1 (mem_coe.1 hα₂)).2])).trans_eq ?_
    rw [card_piFinset_erase_zero, hβ]
  rw [mul_assoc (p : ℝ), mul_pow, ← inv_mul_le_iff₀ (pow_pos hp_pos k), ← inv_pow,
    levelOneNorm, Finset.mul_sum]
  calc ∑ α with #(fourierSupport α) = k, ((p : ℝ)⁻¹) ^ k * ‖zmodFourierCoeff r F α‖
      ≤ ∑ α with #(fourierSupport α) = k, (Fintype.card (ι → ZMod r) : ℝ)⁻¹ *
          ∑ z : ι → ZMod r, ‖zmodFourierCoeff p (G z) (liftFreq α)‖ :=
        sum_le_sum fun α hα => hpt α (mem_filter.1 hα).2
    _ = (Fintype.card (ι → ZMod r) : ℝ)⁻¹ * ∑ z : ι → ZMod r,
          ∑ α with #(fourierSupport α) = k, ‖zmodFourierCoeff p (G z) (liftFreq α)‖ := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (Fintype.card (ι → ZMod r) : ℝ)⁻¹ *
          ∑ z : ι → ZMod r, (((r : ℝ) - 1) ^ k * levelOneNorm p (G z) k) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => ?_) (by positivity)
        rw [← Finset.sum_fiberwise_of_maps_to (g := liftFreq)
          (t := univ.filter fun β : ι → ZMod p => #(fourierSupport β) = k)
          (fun α hα => mem_filter.2 ⟨mem_univ _, by rw [hsupp_lift, (mem_filter.1 hα).2]⟩),
          levelOneNorm, Finset.mul_sum]
        refine sum_le_sum fun β hβ => ?_
        rw [sum_congr rfl fun α hα => by rw [(mem_filter.1 hα).2], sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        simpa [Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ r)] using
          Nat.cast_le (α := ℝ).2 (hfiber_card β (mem_filter.1 hβ).2)
    _ ≤ (Fintype.card (ι → ZMod r) : ℝ)⁻¹ *
          ∑ _z : ι → ZMod r, (((r : ℝ) - 1) ^ k * B ^ k) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
          (hupper _ (comp_coordwise_mem_modLowDegree (r := r) (m := m) (p := p) hp.le
            (fun i a => z i + truncMod p r a) hP) k)
          (pow_nonneg (by cast_linarith only [hr]) k)) (by positivity)
    _ = (((r : ℝ) - 1) * B) ^ k := by
        rw [sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_r_pos.ne', mul_pow]

/-! ### 6. Main Fourier growth theorem and Boolean specialization -/

private theorem levelOneNorm_stdAddChar_modLowDegree_zero {r m : ℕ} [NeZero r] [NeZero m]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {P : (ι → ZMod r) → ZMod m}
    (hP : P ∈ modLowDegree r m ι 0) (k : ℕ) :
    levelOneNorm r (fun x => ZMod.stdAddChar (P x)) k ≤ 1 := by
  obtain ⟨c, hc⟩ := modLowDegree_zero_const hP
  rw [show (fun x : ι → ZMod r => (ZMod.stdAddChar (P x) : ℂ)) = fun _ => ZMod.stdAddChar c from
    funext fun x => by rw [hc x], levelOneNorm_const, AddChar.norm_apply]
  split_ifs <;> norm_num

private theorem levelOneNorm_modLowDegree_le_aux.{u} :
    ∀ (m : ℕ) (hm : 2 ≤ m) [NeZero m],
      (∀ (d : ℕ) (ι : Type u) [Fintype ι] [DecidableEq ι] (P : (ι → ZMod m.minFac) → ZMod m),
        P ∈ modLowDegree m.minFac m ι d → ∀ k,
          haveI : NeZero m.minFac := ⟨(Nat.minFac_prime (by omega)).ne_zero⟩
          levelOneNorm m.minFac (fun x => ZMod.stdAddChar (P x)) k ≤
            ((2 : ℝ) ^ (2 * m * (m / m.minFac) * d)) ^ k) ∧
      (∀ (r : ℕ) [NeZero r], 2 ≤ r → r ≤ m.minFac →
        ∀ (d : ℕ) (ι : Type u) [Fintype ι] [DecidableEq ι] (P : (ι → ZMod r) → ZMod m),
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
    set m' := m / p
    have hmp : m = p * m' := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
    have hm'_pos : 1 ≤ m' := Nat.div_pos (Nat.minFac_le (by omega)) hp_prime.pos
    have : NeZero m' := ⟨by omega⟩
    have hp_le : (p : ℝ) ≤ (2 : ℝ) ^ p := by exact_mod_cast Nat.lt_two_pow_self.le
    have hpart1 :
        ∀ (d : ℕ) (ι : Type u) [Fintype ι] [DecidableEq ι] (P : (ι → ZMod p) → ZMod m),
          P ∈ modLowDegree p m ι d → ∀ k,
            levelOneNorm p (fun x => ZMod.stdAddChar (P x)) k ≤
              ((2 : ℝ) ^ (2 * m * m' * d)) ^ k := by
      intro d ι _ _ P hP k
      rcases eq_or_ne d 0 with rfl | hd0
      · simpa only [mul_zero, pow_zero, one_pow] using
          levelOneNorm_stdAddChar_modLowDegree_zero hP k
      · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
        rcases eq_or_lt_of_le hm'_pos with hm'1 | hm'2
        · have hbase : ∀ (κ : Type u) [Fintype κ] [DecidableEq κ] (R : (κ → ZMod p) → ZMod m'),
              R ∈ modLowDegree p m' κ (d * (p - 1)) → ∀ s,
                levelOneNorm p (fun x => ZMod.stdAddChar (R x)) s ≤ (1 : ℝ) ^ s := by
            intro κ _ _ R _ s
            have : Subsingleton (ZMod m') :=
              Fintype.card_le_one_iff_subsingleton.1 (by rw [ZMod.card, ← hm'1])
            rw [show (fun x : κ → ZMod p => (ZMod.stdAddChar (R x) : ℂ)) = fun _ => 1 from
              funext fun x => by rw [Subsingleton.elim (R x) 0, AddChar.map_zero_eq_one],
              levelOneNorm_const, norm_one, one_pow]
            split_ifs <;> norm_num
          refine (levelOneNorm_modulus_reduction.{u} (m := m) (p := p) (m' := m') hm rfl hmp le_rfl
            hbase hP k).trans (pow_le_pow_left₀ (by positivity) ?_ k)
          rw [mul_one]
          have hexp : d + p ≤ 2 * m * m' * d := by
            rw [← hm'1, mul_one, hmp, ← hm'1, mul_one]
            nlinarith
          calc (2 : ℝ) ^ d * (p : ℝ)
              ≤ (2 : ℝ) ^ d * (2 : ℝ) ^ p := mul_le_mul_of_nonneg_left hp_le (by positivity)
            _ = (2 : ℝ) ^ (d + p) := (pow_add 2 d p).symm
            _ ≤ (2 : ℝ) ^ (2 * m * m' * d) := pow_le_pow_right₀ (by norm_num) hexp
        · have hm'_lt : m' < m := by nlinarith
          have hp_le_minFac : p ≤ m'.minFac := Nat.minFac_le_of_dvd
            (Nat.minFac_prime (by omega)).two_le
            ((Nat.minFac_dvd m').trans (hmp ▸ dvd_mul_left m' p))
          have hpm'_le : p ≤ m' := hp_le_minFac.trans (Nat.minFac_le (by omega))
          have hbase := (ih m' hm'_lt hm'2).2 p hp2 hp_le_minFac (d * (p - 1))
          refine (levelOneNorm_modulus_reduction.{u} (m := m) (p := p) (m' := m') hm rfl hmp
            (one_le_pow₀ (by norm_num)) (fun κ _ _ R hR s => hbase κ R hR s) hP k).trans
            (pow_le_pow_left₀ (by positivity) ?_ k)
          have hexp : d + p + 2 * m' ^ 2 * (d * (p - 1)) ≤ 2 * m * m' * d := by
            have hm_eq : 2 * m * m' * d = 2 * m' ^ 2 * (d * (p - 1)) + 2 * m' ^ 2 * d := by
              conv_lhs => rw [hmp, show p = (p - 1) + 1 by omega]
              ring
            have hpm2 : p ≤ m' ^ 2 := by nlinarith
            have hm2 : 2 ≤ m' ^ 2 := by nlinarith
            nlinarith
          calc (2 : ℝ) ^ d * (p : ℝ) * (2 : ℝ) ^ (2 * m' ^ 2 * (d * (p - 1)))
              ≤ (2 : ℝ) ^ d * (2 : ℝ) ^ p * (2 : ℝ) ^ (2 * m' ^ 2 * (d * (p - 1))) := by gcongr
            _ = (2 : ℝ) ^ (d + p + 2 * m' ^ 2 * (d * (p - 1))) := by rw [← pow_add, ← pow_add]
            _ ≤ (2 : ℝ) ^ (2 * m * m' * d) := pow_le_pow_right₀ (by norm_num) hexp
    refine ⟨hpart1, fun r _ hr hrp d ι _ _ P hP k => ?_⟩
    rcases eq_or_ne d 0 with rfl | hd0
    · simpa only [mul_zero, pow_zero, one_pow] using levelOneNorm_stdAddChar_modLowDegree_zero hP k
    · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
      rcases eq_or_lt_of_le hrp with rfl | hr_lt
      · refine (hpart1 d ι P hP k).trans (pow_le_pow_left₀ (by positivity)
          (pow_le_pow_right₀ (by norm_num) ?_) k)
        have hm'_le_m : m' ≤ m := Nat.div_le_self m p
        rw [sq, ← mul_assoc 2 m m]
        gcongr
      · have hr1_nn : (0 : ℝ) ≤ (r : ℝ) - 1 := by cast_linarith only [hr]
        refine (levelOneNorm_domain_reduction (m := m) (p := p) (r := r) rfl hr hr_lt
          (B := (2 : ℝ) ^ (2 * m * m' * (d * (p - 1))))
          (fun Q hQ s => hpart1 (d * (p - 1)) ι Q hQ s) hP k).trans
          (pow_le_pow_left₀ (by positivity) ?_ k)
        have hpr_le : (p : ℝ) * ((r : ℝ) - 1) ≤ (2 : ℝ) ^ (2 * p) := by
          have hr1_le : (r : ℝ) - 1 ≤ p := by cast_linarith only [hr_lt]
          calc (p : ℝ) * ((r : ℝ) - 1)
              ≤ (p : ℝ) * p := mul_le_mul_of_nonneg_left hr1_le (by positivity)
            _ ≤ (2 : ℝ) ^ p * (2 : ℝ) ^ p := mul_le_mul hp_le hp_le (by positivity) (by positivity)
            _ = (2 : ℝ) ^ (2 * p) := by rw [← pow_add, two_mul]
        have hexp : 2 * p + 2 * m * m' * (d * (p - 1)) ≤ 2 * m ^ 2 * d := by
          have hsplit : 2 * m ^ 2 * d = 2 * m * m' * (d * (p - 1)) + 2 * m * m' * d := by
            rw [sq, show m * m = m * (((p - 1) + 1) * m') by
              rw [Nat.sub_add_cancel (by omega), ← hmp]]
            ring
          nlinarith [Nat.minFac_le (by omega : 0 < m), Nat.mul_pos hm'_pos hd1]
        calc (p : ℝ) * ((r : ℝ) - 1) * (2 : ℝ) ^ (2 * m * m' * (d * (p - 1)))
            ≤ (2 : ℝ) ^ (2 * p) * (2 : ℝ) ^ (2 * m * m' * (d * (p - 1))) := by gcongr
          _ = (2 : ℝ) ^ (2 * p + 2 * m * m' * (d * (p - 1))) := (pow_add _ _ _).symm
          _ ≤ (2 : ℝ) ^ (2 * m ^ 2 * d) := pow_le_pow_right₀ (by norm_num) hexp

/-- **Fourier growth for modular polynomials** (original clean-room proof after the abstract of
[LeeLovettNareddyViola2026]):
for every modulus `m ≥ 2`, alphabet `2 ≤ r ≤ m.minFac`, degree `d : ℕ`, level `k : ℕ`, and
`P ∈ modLowDegree r m ι d`, the phase `x ↦ ZMod.stdAddChar (P x)` satisfies
`levelOneNorm r (fun x => ZMod.stdAddChar (P x)) k ≤ (2 ^ (2 * m ^ 2 * d)) ^ k`. -/
theorem levelOneNorm_modLowDegree_le.{u} {m r : ℕ} [NeZero m] [NeZero r]
    (hm : 2 ≤ m) (hr : 2 ≤ r) (hrp : r ≤ m.minFac) {d : ℕ}
    {ι : Type u} [Fintype ι] [DecidableEq ι] {P : (ι → ZMod r) → ZMod m}
    (hP : P ∈ modLowDegree r m ι d) (k : ℕ) :
    levelOneNorm r (fun x => ZMod.stdAddChar (P x)) k ≤ ((2 : ℝ) ^ (2 * m ^ 2 * d)) ^ k :=
  (levelOneNorm_modLowDegree_le_aux.{u} m hm).2 r hr hrp d ι P hP k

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
theorem levelOneNorm_bool_lowDegree_le.{u} {m : ℕ} [NeZero m] (hm : 2 ≤ m) {d : ℕ}
    {ι : Type u} [Fintype ι] [DecidableEq ι] {P : (ι → Bool) → ZMod m}
    (hP : P ∈ lowDegree (ZMod m) ι d) (k : ℕ) :
    ∑ S : Finset ι with #S = k,
      ‖((2 : ℂ) ^ Fintype.card ι)⁻¹ * ∑ x : ι → Bool, ZMod.stdAddChar (P x) * chi ℂ S x‖ ≤
      ((2 : ℝ) ^ (2 * m ^ 2 * d)) ^ k := by
  have h2le : 2 ≤ m.minFac := (Nat.minFac_prime (by omega)).two_le
  have hP2 : (fun y : ι → ZMod 2 => P ((toZModSpace ι).symm y)) ∈ modLowDegree 2 m ι d :=
    mem_lowDegree_iff_comp_mem_modLowDegree.1 hP
  have hbound := levelOneNorm_modLowDegree_le.{u} hm le_rfl h2le hP2 k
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



