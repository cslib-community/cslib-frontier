/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ComputedWithin
public import CslibFrontier.Computability.Circuit.Arithmetic.Kaltofen.PolyMulTransfer
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.RingTheory.Coprime.Basic

import CslibFrontier.Computability.Circuit.Arithmetic.Kaltofen.HenselLift
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kaltofen's Single-Factor Hensel-Lifting Complexity Bound

This module establishes Kaltofen's multivariate polynomial factoring complexity theorem
(`Cslib.Circuits.Arithmetic.kaltofen_factor_bound`) over infinite fields whenever `(e : F) ≠ 0`
(including all characteristic-zero fields) [Kaltofen1987; Burgisser2000], together with the
arithmetic circuit node-complexity function `Cslib.Circuits.Arithmetic.arithCircuitSize` and a
sharpness counterexample showing that dropping `f ≠ 0` and `IsRelPrime g h` breaks any
dimension-independent factor complexity bound.

## Main definitions

* `Cslib.Circuits.Arithmetic.arithCircuitSize`: minimum node count `L(f)` of an arithmetic circuit
  computing `f`.

## Main results

* `Cslib.Circuits.Arithmetic.kaltofen_factor_bound`: Kaltofen's single-factor Hensel-lifting bound
  `L(g) ≤ C · M(d)^2 M(de) (L(f) + n + d ⌊log₂ e⌋)`.
* `Cslib.Circuits.Arithmetic.not_factor_bound_without_ne_zero`: sharpness counterexample when
  `f = 0` is permitted.

## References

* [E. Kaltofen, *Single-Factor Hensel Lifting and Its Application to the Straight-Line Complexity
  of Certain Polynomials*][Kaltofen1987]
* [P. Bürgisser, *Completeness and Reduction in Algebraic Complexity Theory*][Burgisser2000]
-/

public section

namespace Cslib.Circuits.Arithmetic

open Cslib.Circuits

/-! ### Arithmetic circuit node complexity -/

private lemma exists_computedWithin {σ R : Type*} [CommSemiring R] (f : MvPolynomial σ R) :
    ∃ s : ℕ, ComputedWithin f s := by
  classical
  have hterm (m : σ →₀ ℕ) :
      ∃ s : ℕ, ComputedWithin (MvPolynomial.monomial m (f.coeff m)) s := by
    have hpow (v : σ) : ∀ e : ℕ, ∃ s : ℕ, ComputedWithin
        ((MvPolynomial.X v : MvPolynomial σ R) ^ e) s := by
      intro e
      induction e with
      | zero => exact ⟨1, by simpa using computedWithin_C (σ := σ) (1 : R)⟩
      | succ e ih =>
        obtain ⟨s, hs⟩ := ih
        exact ⟨s + 1 + 1, by rw [pow_succ]; exact hs.mul (computedWithin_X v)⟩
    choose sp hsp using fun v : m.support ↦ hpow v.val (m v.val)
    let S := (Finset.univ : Finset m.support).sup sp + 1
    have hprod : ComputedWithin
        (∏ v ∈ m.support, (MvPolynomial.X v : MvPolynomial σ R) ^ m v)
        (m.support.card * (S + 1) + 1) :=
      ComputedWithin.prod m.support (s := S) fun v hv ↦
        (hsp ⟨v, hv⟩).mono ((Finset.le_sup (Finset.mem_univ (⟨v, hv⟩ : m.support))).trans
          (Nat.le_succ _))
    refine ⟨1 + (m.support.card * (S + 1) + 1) + 1, ?_⟩
    rw [MvPolynomial.monomial_eq, Finsupp.prod]
    exact (computedWithin_C (f.coeff m)).mul hprod
  choose st hst using hterm
  let B := f.support.sup st + 1
  refine ⟨f.support.card * (B + 1) + 1, ?_⟩
  conv_lhs => rw [f.as_sum]
  exact ComputedWithin.sum f.support (s := B) fun m hm ↦
    (hst m).mono ((Finset.le_sup hm).trans (Nat.le_succ _))

/-- Arithmetic circuit node complexity $L(f)$ of a multivariate polynomial `f : MvPolynomial σ R`:
the minimum node count `s` (inputs plus gates) of an arithmetic circuit over `R` computing `f`
(`Cslib.Circuits.Arithmetic.ComputedWithin f s`). -/
@[expose] noncomputable def arithCircuitSize {σ R : Type*} [CommSemiring R]
    (f : MvPolynomial σ R) : ℕ :=
  sInf {s : ℕ | ComputedWithin f s}

/-- `arithCircuitSize f` is achieved by a witness of `ComputedWithin f (arithCircuitSize f)`. -/
theorem exists_computedWithin_arithCircuitSize {σ R : Type*} [CommSemiring R]
    (f : MvPolynomial σ R) :
    ComputedWithin f (arithCircuitSize f) :=
  Nat.sInf_mem (s := {s : ℕ | ComputedWithin f s}) (exists_computedWithin f)

/-- Every `ComputedWithin f s` bound yields `arithCircuitSize f ≤ s`. -/
theorem arithCircuitSize_le_of_computedWithin {σ R : Type*} [CommSemiring R]
    {f : MvPolynomial σ R} {s : ℕ} (h : ComputedWithin f s) :
    arithCircuitSize f ≤ s :=
  Nat.sInf_le h

/-- Every polynomial has positive arithmetic circuit node complexity (`1 ≤ L(f)`). -/
theorem one_le_arithCircuitSize {σ R : Type*} [CommSemiring R] (f : MvPolynomial σ R) :
    1 ≤ arithCircuitSize f :=
  (exists_computedWithin_arithCircuitSize f).pos

/-- The number of active variables `f.vars.card` is bounded by `arithCircuitSize f`. -/
theorem card_vars_le_arithCircuitSize {σ R : Type*} [CommSemiring R]
    (f : MvPolynomial σ R) :
    f.vars.card ≤ arithCircuitSize f := by
  classical
  obtain ⟨n, x, c, hs, rfl⟩ := exists_computedWithin_arithCircuitSize f
  calc
    (MvPolynomial.rename x (c.polynomial 0)).vars.card
      ≤ ((c.polynomial 0).vars.image x).card := Finset.card_le_card (MvPolynomial.vars_rename x _)
    _ ≤ (Finset.univ.image x).card :=
        Finset.card_le_card (Finset.image_subset_image (Finset.subset_univ _))
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
    _ = n := Finset.card_fin n
    _ ≤ arithCircuitSize (MvPolynomial.rename x (c.polynomial 0)) :=
        (Nat.le_add_right n c.size).trans hs

/-- Hypothesis-sharpness counterexample: when $f = 0$ is permitted (dropping `f ≠ 0` and
`IsRelPrime g h` at $h = 0$), the linear form $g = \sum_{i < N} X_i$ divides $f = 0$ with
$\deg g = 1$ and $L(0) = 1$, yet $L(g) \ge N$. -/
theorem not_factor_bound_without_ne_zero (F : Type*) [CommSemiring F] [Nontrivial F] (C c : ℕ) :
    ∃ (n : ℕ) (f g : MvPolynomial (Fin n) F),
      g ∣ f ∧ C * (arithCircuitSize f + g.totalDegree) ^ c < arithCircuitSize g := by
  let N := C * 2 ^ c + 1
  let f : MvPolynomial (Fin N) F := 0
  let g : MvPolynomial (Fin N) F := ∑ i : Fin N, MvPolynomial.X i
  have hf_size : arithCircuitSize f ≤ 1 := by
    simpa [f] using arithCircuitSize_le_of_computedWithin
      (computedWithin_C (σ := Fin N) (0 : F))
  have hg_deg : g.totalDegree ≤ 1 := by
    total_degree
  have hg_vars : g.vars = Finset.univ := by
    ext i
    simp only [Finset.mem_univ, iff_true, MvPolynomial.mem_vars_iff_mem_support]
    refine ⟨Finsupp.single i 1, ?_, by simp⟩
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · simp
  have hg_size : N ≤ arithCircuitSize g := by
    have hcard := card_vars_le_arithCircuitSize g
    simpa [hg_vars] using hcard
  refine ⟨N, f, g, dvd_zero g, ?_⟩
  have hbase : arithCircuitSize f + g.totalDegree ≤ 2 := by omega
  have hpow : (arithCircuitSize f + g.totalDegree) ^ c ≤ 2 ^ c := Nat.pow_le_pow_left hbase c
  have hmul : C * (arithCircuitSize f + g.totalDegree) ^ c ≤ C * 2 ^ c :=
    Nat.mul_le_mul_left C hpow
  omega

private theorem kaltofen_final_tally (F : Type*) [CommSemiring F] [Nontrivial F]
    {d e m s l_inv1 l_final : ℕ}
    (hd : 1 ≤ d) (he : 1 ≤ e) (hLf : 1 ≤ s)
    (hLi1 : l_inv1 ≤ (m + 1) + 9 * m)
    (hfinal_len : l_final ≤
      l_inv1 + (m + 1 + (d + 1) + d) + 1 + (d + 1) * (d + 1) + (2 * (d + 1) + 1) + 2 +
        (Nat.log 2 d + 1) * (2 * henselStepCost F 200 s m d e d)) :
    l_final ≤ 2000000 * polyMulComplexity F d ^ 2 * polyMulComplexity F (d * e) *
      (s + (m + 1) + d * Nat.log 2 e) := by
  let K := Nat.log 2 d + 1
  set M1 := polyMulComplexity F d
  set M2 := polyMulComplexity F (d * e)
  set T := s + (m + 1) + d * Nat.log 2 e
  set Base := M1 ^ 2 * M2 * T
  have h2d1 := two_mul_add_one_le_polyMulComplexity F d
  have h2de1 := two_mul_add_one_le_polyMulComplexity F (d * e)
  have hP_bd : (polyMulComplexity F (2 * d) + 1) *
      (polyMulComplexity F (d * (e + 1) + 1) + 1) ≤ 120 * M1 * M2 := by
    have hM2d : polyMulComplexity F (2 * d) + 1 ≤ 8 * M1 := by
      linarith [polyMulComplexity_two_mul F d]
    have hMdep1 : polyMulComplexity F (d * (e + 1) + 1) + 1 ≤ 15 * M2 := by
      have := polyMulComplexity_le_add_one F (show d * (e + 1) + 1 ≤ 2 * (d * e) + 1 by nlinarith)
      have := polyMulComplexity_two_mul_add_one F (d * e)
      omega
    exact (Nat.mul_le_mul hM2d hMdep1).trans_eq (by ring)
  have hlogd : Nat.log 2 d ≤ d := Nat.log_le_self 2 d
  have hlog_dep1 : Nat.log 2 (d * (e + 1)) ≤ Nat.log 2 d + Nat.log 2 e + 2 := by
    have h2 := Nat.log_mono_right (b := 2)
      ((Nat.mul_le_mul (Nat.lt_pow_succ_log_self (by decide : 1 < 2) d).le
        (Nat.add_one_le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) e))).trans_eq
          (pow_add 2 _ _).symm)
    rw [Nat.log_pow (by decide)] at h2
    omega
  have hlog_sq_le : K * (Nat.log 2 d + 6) ≤ 20 * M1 := by
    have hpow_le : ∀ L : ℕ, (L + 1) * (L + 6) ≤ 20 * 2 ^ L := fun L ↦ by
      induction L with
      | zero => decide
      | succ L ih =>
        rcases L with _ | L'
        · decide
        · calc _ ≤ 2 * ((L' + 1 + 1) * (L' + 1 + 6)) := by nlinarith
            _ ≤ 2 * (20 * 2 ^ (L' + 1)) := Nat.mul_le_mul_left 2 ih
            _ = 20 * 2 ^ (L' + 1 + 1) := by
              rw [pow_succ']
              ring
    exact show (Nat.log 2 d + 1) * (Nat.log 2 d + 6) ≤ 20 * polyMulComplexity F d by
      linarith [hpow_le (Nat.log 2 d), Nat.pow_log_le_self 2 (by omega : d ≠ 0), h2d1]
  have hstep_bd : K * (2 * henselStepCost F 200 s m d e d) ≤ 1500000 * Base := by
    have hlin : K * ((s + m + 3) + (Nat.log 2 (d * (e + 1)) + Nat.log 2 e + 4)) ≤ 27 * M1 * T := by
      have h1 : K * (s + m + 3) ≤ 3 * M1 * T := by
        nlinarith [show K ≤ M1 by omega, show s + m + 3 ≤ 3 * T by omega]
      have h2 : K * (Nat.log 2 d + 6) ≤ 20 * M1 * T :=
        hlog_sq_le.trans (Nat.le_mul_of_pos_right _ (by omega))
      have h3 : K * (2 * Nat.log 2 e) ≤ 4 * M1 * T := by
        nlinarith [show K ≤ 2 * d by omega, show d * Nat.log 2 e ≤ T by omega]
      have hmul := Nat.mul_le_mul_left K
        (show (s + m + 3) + (Nat.log 2 (d * (e + 1)) + Nat.log 2 e + 4) ≤
          (s + m + 3) + (Nat.log 2 d + 6) + 2 * Nat.log 2 e by omega)
      linarith
    have hmul_le := Nat.mul_le_mul (Nat.mul_le_mul_left 400 hlin) hP_bd
    have hrew : K * (2 * henselStepCost F 200 s m d e d) =
        400 * (K * ((s + m + 3) + (Nat.log 2 (d * (e + 1)) + Nat.log 2 e + 4))) *
          ((polyMulComplexity F (2 * d) + 1) * (polyMulComplexity F (d * (e + 1) + 1) + 1)) := by
      rw [henselStepCost]
      ring
    linarith [hrew, hmul_le, show 400 * (27 * M1 * T) * (120 * M1 * M2) = 1296000 * Base by
      dsimp only [Base]
      ring]
  have h1M : 1 ≤ M1 ^ 2 * M2 := Nat.mul_pos (by nlinarith) (by omega)
  have hd2M : (d + 1) * (d + 1) ≤ M1 ^ 2 * M2 :=
    (show (d + 1) * (d + 1) ≤ M1 ^ 2 by nlinarith).trans (Nat.le_mul_of_pos_right _ (by omega))
  have h1P : 1 ≤ Base := Nat.mul_pos h1M (by omega)
  have hmP : m + 1 ≤ Base := by simpa [Base] using Nat.mul_le_mul h1M (show m + 1 ≤ T by omega)
  have hd2P : (d + 1) * (d + 1) ≤ Base := by
    simpa [Base] using Nat.mul_le_mul hd2M (show 1 ≤ T by omega)
  have hdP : d + 1 ≤ Base := (Nat.le_mul_self (d + 1)).trans hd2P
  have htot : l_final ≤ 2000000 * Base := by
    dsimp only [K] at hstep_bd
    linarith only [hfinal_len, hLi1, h1P, hmP, hdP, hd2P, hstep_bd]
  simpa [Base, M1, M2, T, mul_assoc] using htot

private theorem univariate_arithCircuitSize_le {R : Type*} [CommSemiring R] (f : Polynomial R) :
    arithCircuitSize (Polynomial.aeval (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) R) f) ≤
      4 * f.natDegree + 5 := by
  let x0 : MvPolynomial (Fin 1) R := MvPolynomial.X (0 : Fin 1)
  have hhorner : ∀ (d k : ℕ),
      ComputedWithin
        (∑ j ∈ Finset.range d, MvPolynomial.C (f.coeff (k + j)) * x0 ^ j) (4 * d + 1) := fun d ↦ by
    induction d with
    | zero => exact fun _ ↦ by simpa using computedWithin_C (σ := Fin 1) (K := R) (0 : R)
    | succ d ih =>
      intro k
      rw [Finset.sum_range_succ', pow_zero, mul_one,
        add_comm _ (MvPolynomial.C (f.coeff (k + 0)))]
      have hrew : (∑ x ∈ Finset.range d,
          MvPolynomial.C (f.coeff (k + (x + 1))) * x0 ^ (x + 1)) =
          x0 * ∑ x ∈ Finset.range d, MvPolynomial.C (f.coeff (k + 1 + x)) * x0 ^ x := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by
          rw [show k + (x + 1) = k + 1 + x by omega, pow_succ']
          ring
      rw [hrew]
      exact ((computedWithin_C (σ := Fin 1) (K := R) (f.coeff (k + 0))).add
        ((computedWithin_X (K := R) (0 : Fin 1)).mul (ih (k + 1)))).mono (by omega)
  have heq : Polynomial.aeval x0 f =
      ∑ j ∈ Finset.range (f.natDegree + 1), MvPolynomial.C (f.coeff (0 + j)) * x0 ^ j := by
    conv_lhs => rw [f.as_sum_range_C_mul_X_pow]
    simp [map_sum]
  rw [heq]
  exact (arithCircuitSize_le_of_computedWithin (hhorner (f.natDegree + 1) 0)).trans (by omega)

/-- **Kaltofen's single-factor Hensel-lifting bound** [Kaltofen1987; Burgisser2000]:
there exists an absolute constant `C ≥ 1` such that over any infinite field `F`, whenever
`f = g ^ e * h` in `MvPolynomial (Fin n) F` with `(e : F) ≠ 0` (in particular, over any
characteristic-zero field with `1 ≤ e`) and `IsRelPrime g h`, setting `d = g.totalDegree`, we have
`arithCircuitSize g ≤
  C * polyMulComplexity F d ^ 2 * polyMulComplexity F (d * e) * (arithCircuitSize f + n +
    d * Nat.log 2 e)`. -/
theorem kaltofen_factor_bound :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ (F : Type*) [Field F] [Infinite F] {n : ℕ}
        (f g h : MvPolynomial (Fin n) F) (e : ℕ),
        (e : F) ≠ 0 → IsRelPrime g h → f = g ^ e * h →
          arithCircuitSize g ≤
            C * polyMulComplexity F g.totalDegree ^ 2 *
              polyMulComplexity F (g.totalDegree * e) *
              (arithCircuitSize f + n + g.totalDegree * Nat.log 2 e) := by
  classical
  refine ⟨2000000, by decide, fun F _ _ n f g h e he_ne hrel hfe ↦ ?_⟩
  have he : 1 ≤ e := Nat.pos_of_ne_zero fun h ↦ he_ne (by simp [h])
  set d := g.totalDegree
  have h2d1 := two_mul_add_one_le_polyMulComplexity F d
  have h2de1 := two_mul_add_one_le_polyMulComplexity F (d * e)
  have hLf : 1 ≤ arithCircuitSize f := one_le_arithCircuitSize f
  -- Case 1: `d = 0` (includes `n = 0`, `g = 0`, and `h = 0` since `IsRelPrime g 0 → IsUnit g`)
  by_cases hd0 : d = 0
  · have hLg : arithCircuitSize g ≤ 1 :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd0 ▸
        arithCircuitSize_le_of_computedWithin (computedWithin_C _)
    have hM2 : 1 ≤ 2000000 * polyMulComplexity F d ^ 2 * polyMulComplexity F (d * e) :=
      Nat.mul_pos (by nlinarith) (by omega)
    exact hLg.trans (by
      simpa using Nat.mul_le_mul hM2 (show 1 ≤ arithCircuitSize f + n + d * Nat.log 2 e by omega))
  have hd : 1 ≤ d := by omega
  have hg0 : g ≠ 0 := fun h0 ↦ by simp [h0, d] at hd
  -- Case 2: `n = 0` (contradicts `1 ≤ d`) or `n = 1` (direct Horner bound `4 * d + 5`)
  cases n with
  | zero =>
    exact absurd (Nat.le_zero.mp (Finset.sup_le fun s _ ↦ by simp [Finsupp.sum_fintype])) hd0
  | succ m =>
    cases m with
    | zero =>
      let p : Polynomial F := MvPolynomial.finSuccEquiv F 0 g |>.map (MvPolynomial.eval Fin.elim0)
      have hp_eq : g = Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) p :=
        (RingHom.congr_fun
          (MvPolynomial.ringHom_ext
            (f := (Polynomial.aeval (MvPolynomial.X (0 : Fin 1) :
              MvPolynomial (Fin 1) F)).toRingHom.comp
              ((Polynomial.mapRingHom (MvPolynomial.eval (Fin.elim0 : Fin 0 → F))).comp
                (MvPolynomial.finSuccEquiv F 0).toRingHom))
            (g := RingHom.id _)
            (fun _ ↦ by simp [MvPolynomial.finSuccEquiv_apply])
            fun i ↦ by
              fin_cases i
              simp [MvPolynomial.finSuccEquiv_X_zero]) g).symm
      have hp_deg : p.natDegree ≤ d :=
        Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by
          rw [Polynomial.coeff_map]
          by_cases h0 : (MvPolynomial.finSuccEquiv F 0 g).coeff j = 0
          · simp [h0]
          · have := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le g j h0
            omega
      have hLg : arithCircuitSize g ≤ 4 * d + 5 :=
        hp_eq ▸ (univariate_arithCircuitSize_le p).trans (by omega)
      have hmul : 4 * d + 5 ≤ 2000000 * polyMulComplexity F d ^ 2 * polyMulComplexity F (d * e) :=
        (show 4 * d + 5 ≤ 2000000 * polyMulComplexity F d ^ 2 by nlinarith).trans
          (Nat.le_mul_of_pos_right _ (by omega))
      exact hLg.trans (hmul.trans (Nat.le_mul_of_pos_right _ (by omega)))
    | succ m' =>
      let m := m' + 1
      obtain ⟨α, β, c, G, H, u₀, _, hfe_lift, hG_gt, hG_mon, _, hG0_const, hH0_const,
        hu₀_deg, ⟨v₀, huv₀⟩, hrec_g⟩ := exists_bivar_hensel_prep (m := m) hg0 hrel hfe
      set s := arithCircuitSize f
      let K := Nat.log 2 d + 1
      have hK_pow : d + 1 ≤ 2 ^ K := Nat.lt_pow_succ_log_self (by decide) d
      have hK_le_2d : 2 ^ K ≤ 2 * d :=
        (pow_succ' 2 _).symm ▸ Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
      obtain ⟨gK, LK, hLK, h0_LK, hlK, hgK_in, hgK_eq⟩ := henselLiftIter_inSLP (s := s)
        hd he_ne hK_le_2d α β (exists_computedWithin_arithCircuitSize f) hfe_lift hG_gt hG_mon
        hG0_const hH0_const hu₀_deg huv₀
      have hG_in_LK : BivarInSLP (d + 1) (d + 1) LK G := fun j hj i hi ↦ by
        have hEq := congrArg (fun Z ↦ (Z.coeff j).coeff i) hgK_eq
        have hiK : i < 2 ^ K := lt_of_lt_of_le hi hK_pow
        simp only [coeff_truncBivar, hj, ↓reduceIte, coeff_truncPoly, hiK] at hEq
        exact hEq ▸ hgK_in j hj i hiK
      have hfwd_cw : ComputedWithin (MvPolynomial.aeval (affineShiftFwd α β) g)
          (LK.length + 1 + (d + 1) * (d + 1) + (2 * (d + 1) + 1) + 2) :=
        hrec_g.symm ▸ bivarEvalOne_inSLP hLK h0_LK c hG_in_LK
      let L_inv0 : List (MvPolynomial (Fin (m + 1)) F) :=
        (List.finRange (m + 1)).map fun i ↦ MvPolynomial.X i
      have haff_build : ∀ r (hr : r ≤ m), ∃ Lb, IsArithSLPFrom (m + 1) id Lb ∧ L_inv0 <+: Lb ∧
          Lb.length ≤ L_inv0.length + 9 * r ∧
          ∀ i : Fin r, affineShiftInv α β ⟨i.val + 1, by omega⟩ ∈ Lb := fun r ↦ by
        induction r with
        | zero => exact fun _ ↦ ⟨L_inv0, isArithSLPFrom_inputs _ id, List.prefix_refl _, by simp,
            fun i ↦ i.elim0⟩
        | succ r ih =>
          intro hr
          obtain ⟨La, hLa, hpa, hla, hma⟩ := ih (by omega)
          let jFin : Fin m := ⟨r, by omega⟩
          obtain ⟨L1, hL1, hp1, hl1, hm1⟩ := hLa.extend_const (α jFin)
          obtain ⟨L2, hL2, hp2, hl2, hm2⟩ := hL1.extend_mul hm1 (mem_of_isArithSLPFrom_input hL1 0)
          obtain ⟨L3, hL3, hp3, hl3, hm3⟩ :=
            hL2.extend_sub (mem_of_isArithSLPFrom_input hL2 jFin.succ) hm2
          obtain ⟨L4, hL4, hp4, hl4, hm4⟩ := hL3.extend_const (β jFin)
          obtain ⟨L5, hL5, hp5, hl5, hm5⟩ := hL4.extend_sub (hp4.subset hm3) hm4
          have hp15 : La <+: L5 := hp1.trans (hp2.trans (hp3.trans (hp4.trans hp5)))
          refine ⟨L5, hL5, hpa.trans hp15, by omega, fun i ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp i.isLt with hlt | hEq
          · exact hp15.subset (hma ⟨i.val, hlt⟩)
          · exact (Fin.ext (by simp [jFin, hEq]) :
              (⟨i.val + 1, by omega⟩ : Fin (m + 1)) = jFin.succ) ▸ (by simpa using hm5)
      obtain ⟨L_inv1, hL_inv1, _, hl_inv1, hm_inv1⟩ := haff_build m le_rfl
      obtain ⟨L_final, hL_final, _, hl_final, hg_mem⟩ :=
        hL_inv1.extend_aeval_computedWithin hfwd_cw (affineShiftInv α β)
          (Fin.cases (by simpa using mem_of_isArithSLPFrom_input hL_inv1 0) hm_inv1)
      rw [aeval_affineShiftInv_fwd] at hg_mem
      have hLi1 : L_inv1.length ≤ (m + 1) + 9 * m := by simpa [L_inv0] using hl_inv1
      exact (arithCircuitSize_le_of_computedWithin (hL_final.computedWithin hg_mem)).trans
        (kaltofen_final_tally F hd he hLf hLi1 (by
          dsimp only [K, m] at hlK ⊢
          omega))

end Cslib.Circuits.Arithmetic
