/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ComputedWithin
public import CslibFrontier.Computability.Circuit.Arithmetic.Kaltofen.HenselPrep
public import CslibFrontier.Computability.Circuit.Arithmetic.Kaltofen.PolyMulTransfer
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.RingTheory.Coprime.Basic

import CslibFrontier.Computability.Circuit.Arithmetic.Kaltofen.HenselLift
import Mathlib.Algebra.CharZero.Infinite -- shake: keep
import Mathlib.Algebra.Field.ZMod -- shake: keep
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Kaltofen's Single-Factor Hensel-Lifting Complexity Bound

This module establishes Kaltofen's multivariate polynomial factoring complexity theorem
(`Cslib.Circuits.Arithmetic.kaltofen_factor_bound`) over infinite fields whenever `(e : F) ≠ 0`
(including all characteristic-zero fields) [Kaltofen1987; Burgisser2000; Burgisser2004], together
with the arithmetic circuit node-complexity function `Cslib.Circuits.Arithmetic.arithCircuitSize`
and the inverse affine-shift circuit bound
`Cslib.Circuits.Arithmetic.computedWithin_aeval_affineShiftInv`.

## Main definitions

* `Cslib.Circuits.Arithmetic.arithCircuitSize`: minimum node count `L(f)` of an arithmetic circuit
  computing `f`.

## Main results

* `Cslib.Circuits.Arithmetic.computedWithin_aeval_affineShiftInv`: applying the inverse affine
  shift `affineShiftInv α β` adds at most `10 * m + 1` nodes.
* `Cslib.Circuits.Arithmetic.kaltofen_factor_bound`: Kaltofen's single-factor Hensel-lifting bound
  `L(g) ≤ C · M(d)^2 M(de) (L(f) + n + d ⌊log₂ e⌋)`.

## References

* [E. Kaltofen, *Single-Factor Hensel Lifting and Its Application to the Straight-Line Complexity
  of Certain Polynomials*][Kaltofen1987]
* [P. Bürgisser, *Completeness and Reduction in Algebraic Complexity Theory*][Burgisser2000]
* [P. Bürgisser, *The Complexity of Factors of Multivariate Polynomials*][Burgisser2004],
  Theorem 1.2 (arXiv:1812.06828v1, Section 1.2 pp. 4–5 and Appendix / Section 6 pp. 27–29)
-/

public section

namespace Cslib.Circuits.Arithmetic

open Cslib.Circuits

/-! ### Arithmetic circuit node complexity -/

private lemma exists_computedWithin {σ R : Type*} [CommSemiring R] (f : MvPolynomial σ R) :
    ∃ s : ℕ, ComputedWithin f s :=
  MvPolynomial.induction_on (motive := fun p ↦ ∃ s : ℕ, ComputedWithin p s) f
    (fun a ↦ ⟨1, computedWithin_C a⟩)
    (fun _ _ ⟨s₁, h₁⟩ ⟨s₂, h₂⟩ ↦ ⟨s₁ + s₂ + 1, h₁.add h₂⟩)
    (fun _ i ⟨s, h⟩ ↦ ⟨s + 1 + 1, h.mul (computedWithin_X i)⟩)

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

/-! ### Inverse affine shift in arithmetic SLPs -/

/-- Applying `affineShiftInv α β` to any polynomial computed within `s` nodes costs at most
`m + 1 + 9 * m + s` nodes. -/
theorem computedWithin_aeval_affineShiftInv {F : Type*} [CommRing F] {m s : ℕ}
    (α β : Fin m → F) {p : MvPolynomial (Fin (m + 1)) F} (hp : ComputedWithin p s) :
    ComputedWithin (MvPolynomial.aeval (affineShiftInv α β) p) (m + 1 + 9 * m + s) := by
  let L_inv0 : List (MvPolynomial (Fin (m + 1)) F) :=
    (List.finRange (m + 1)).map fun i ↦ MvPolynomial.X i
  have haff : ∀ r (hr : r ≤ m), ∃ Lb, IsArithSLPFrom (m + 1) id Lb ∧ L_inv0 <+: Lb ∧
      Lb.length ≤ L_inv0.length + 9 * r ∧
      ∀ i : Fin r, affineShiftInv α β ⟨i.val + 1, by omega⟩ ∈ Lb := fun r ↦ by
    induction r with
    | zero =>
      exact fun _ ↦ ⟨L_inv0, isArithSLPFrom_inputs _ id, List.prefix_refl _, by simp,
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
  obtain ⟨L_inv1, hL_inv1, _, hl_inv1, hm_inv1⟩ := haff m le_rfl
  obtain ⟨L_final, hL_final, _, hl_final, hg_mem⟩ :=
    hL_inv1.extend_aeval_computedWithin hp (affineShiftInv α β)
      (Fin.cases (by simpa using mem_of_isArithSLPFrom_input hL_inv1 0) hm_inv1)
  have hlen : L_final.length ≤ m + 1 + 9 * m + s := by
    have : L_inv0.length = m + 1 := by simp [L_inv0]
    omega
  exact (hL_final.computedWithin hg_mem).mono hlen

private theorem kaltofen_final_tally (F : Type*) [CommSemiring F] [Nontrivial F]
    {d e m s : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) (hLf : 1 ≤ s) :
    (m + 1 + 9 * m) +
        ((m + 1 + (d + 1) + d + (Nat.log 2 d + 1) * (2 * henselStepCost F 200 s m d e d)) +
          1 + (d + 1) * (d + 1) + (2 * (d + 1) + 1) + 2) ≤
      2000000 * polyMulComplexity F d ^ 2 * polyMulComplexity F (d * e) *
        (s + (m + 1) + d * Nat.log 2 e) := by
  let K := Nat.log 2 d + 1
  set M1 := polyMulComplexity F d
  set M2 := polyMulComplexity F (d * e)
  set T := s + (m + 1) + d * Nat.log 2 e
  set Base := M1 ^ 2 * M2 * T
  have h2d1 := two_mul_add_one_le_polyMulComplexity F d
  have h2de1 := two_mul_add_one_le_polyMulComplexity F (d * e)
  have hMdep1 : polyMulComplexity F (d * (e + 1) + 1) + 1 ≤ 15 * M2 := by
    have := polyMulComplexity_le_add_one F (show d * (e + 1) + 1 ≤ 2 * (d * e) + 1 by nlinarith)
    have := polyMulComplexity_two_mul_add_one F (d * e)
    omega
  have hP_bd : (polyMulComplexity F (2 * d) + 1) *
      (polyMulComplexity F (d * (e + 1) + 1) + 1) ≤ 120 * M1 * M2 :=
    (Nat.mul_le_mul (show polyMulComplexity F (2 * d) + 1 ≤ 8 * M1 by
      linarith [polyMulComplexity_two_mul F d]) hMdep1).trans_eq (by ring)
  have hlogd : Nat.log 2 d ≤ d := Nat.log_le_self 2 d
  have hlog_dep1 : Nat.log 2 (d * (e + 1)) ≤ Nat.log 2 d + Nat.log 2 e + 2 := by
    have h2 := Nat.log_mono_right (b := 2)
      ((Nat.mul_le_mul (Nat.lt_pow_succ_log_self (by decide : 1 < 2) d).le
        (Nat.add_one_le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) e))).trans_eq
          (pow_add 2 _ _).symm)
    rw [Nat.log_pow (by decide)] at h2
    omega
  have hpow_le : ∀ L : ℕ, (L + 1) * (L + 6) ≤ 20 * 2 ^ L := fun L ↦ by
    induction L with
    | zero => decide
    | succ L ih =>
      rcases L with _ | L'
      · decide
      · rw [pow_succ']
        nlinarith
  have hlin : K * ((s + m + 3) + (Nat.log 2 (d * (e + 1)) + Nat.log 2 e + 4)) ≤ 27 * M1 * T := by
    have hlog_sq : K * (Nat.log 2 d + 6) ≤ 20 * M1 := by
      dsimp only [K]
      linarith [hpow_le (Nat.log 2 d), Nat.pow_log_le_self 2 (by omega : d ≠ 0), h2d1]
    have h2 : K * (Nat.log 2 d + 6) ≤ 20 * M1 * T :=
      hlog_sq.trans (Nat.le_mul_of_pos_right _ (by omega))
    nlinarith [show K ≤ M1 by omega, show s + m + 3 ≤ 3 * T by omega,
      show K ≤ 2 * d by omega, show d * Nat.log 2 e ≤ T by omega]
  have hstep_bd : K * (2 * henselStepCost F 200 s m d e d) ≤ 1500000 * Base := by
    have hmul_le := Nat.mul_le_mul (Nat.mul_le_mul_left 400 hlin) hP_bd
    rw [henselStepCost]
    nlinarith [hmul_le, show Base = M1 ^ 2 * M2 * T from rfl]
  have h1M : 1 ≤ M1 ^ 2 * M2 := Nat.mul_pos (by nlinarith) (by omega)
  have hmP : m + 1 ≤ Base := by simpa [Base] using Nat.mul_le_mul h1M (show m + 1 ≤ T by omega)
  have hd2P : (d + 1) * (d + 1) ≤ Base := by
    simpa [Base] using Nat.mul_le_mul
      ((show (d + 1) * (d + 1) ≤ M1 ^ 2 by nlinarith).trans (Nat.le_mul_of_pos_right _ (by omega)))
      (show 1 ≤ T by omega)
  have htot : (m + 1 + 9 * m) +
      ((m + 1 + (d + 1) + d + K * (2 * henselStepCost F 200 s m d e d)) +
        1 + (d + 1) * (d + 1) + (2 * (d + 1) + 1) + 2) ≤ 2000000 * Base :=
    by linarith only [Nat.mul_pos h1M (show 0 < T by omega), hmP,
      (Nat.le_mul_self (d + 1)).trans hd2P, hd2P, hstep_bd]
  simpa [Base, M1, M2, T, K, mul_assoc] using htot

/-- **Kaltofen's single-factor Hensel-lifting bound** [Kaltofen1987; Burgisser2000; Burgisser2004]:
there exists an absolute constant `C ≥ 1` such that over any infinite field `F`, whenever
`f = g ^ e * h` in `MvPolynomial (Fin n) F` with `(e : F) ≠ 0` (in particular, over any
characteristic-zero field with `1 ≤ e`) and `IsRelPrime g h`, setting `d = g.totalDegree`, we have
`arithCircuitSize g ≤
  C * polyMulComplexity F d ^ 2 * polyMulComplexity F (d * e) * (arithCircuitSize f + n +
    d * Nat.log 2 e)`.

Scope relative to [Burgisser2004] Theorem 1.2 (arXiv:1812.06828v1, Section 1.2 pp. 4–5 and
Appendix pp. 27–29): strictly generalizes characteristic zero to any infinite field with
`(e : F) ≠ 0`; `arithCircuitSize` counts used inputs and constants alongside `+`/`*` gates;
includes the additive ambient variable count `+ n`; and requires no superadditivity assumption on
`polyMulComplexity F`, yielding the explicit factor `M(d)^2 * M(d * e)` (larger than `M(d^3 * e)`
by `Θ((log d)^2)` when `M(m) = Θ(m log m)`, and matching it for schoolbook `M(m) = Θ(m^2)`). -/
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
  have hLf : 1 ≤ arithCircuitSize f := one_le_arithCircuitSize f
  by_cases hd0 : d = 0
  · have hLg : arithCircuitSize g ≤ 1 :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd0 ▸
        arithCircuitSize_le_of_computedWithin (computedWithin_C _)
    have hM2 : 1 ≤ 2000000 * polyMulComplexity F d ^ 2 * polyMulComplexity F (d * e) :=
      Nat.mul_pos (by nlinarith [two_mul_add_one_le_polyMulComplexity F d])
        (Nat.lt_of_lt_of_le (Nat.succ_pos _) (two_mul_add_one_le_polyMulComplexity F (d * e)))
    exact hLg.trans (by
      simpa using Nat.mul_le_mul hM2 (show 1 ≤ arithCircuitSize f + n + d * Nat.log 2 e by omega))
  have hd : 1 ≤ d := by omega
  cases n with
  | zero =>
    exact absurd (Nat.le_zero.mp (Finset.sup_le fun s _ ↦ by simp [Finsupp.sum_fintype])) hd0
  | succ m =>
    obtain ⟨α, β, c, G, H, u₀, _, hfe_lift, hG_gt, hG_mon, _, hG0_const, hH0_const,
      hu₀_deg, ⟨v₀, huv₀⟩, hrec_g⟩ :=
        exists_bivar_hensel_prep (m := m) (fun h0 ↦ by simp [h0, d] at hd) hrel hfe
    let K := Nat.log 2 d + 1
    have hK_le_2d : 2 ^ K ≤ 2 * d :=
      (pow_succ' 2 _).symm ▸ Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
    obtain ⟨gK, LK, hLK, h0_LK, hlK, hgK_in, hgK_eq⟩ :=
      henselLiftIter_inSLP (s := arithCircuitSize f)
        hd he_ne hK_le_2d α β (exists_computedWithin_arithCircuitSize f) hfe_lift hG_gt hG_mon
        hG0_const hH0_const hu₀_deg huv₀
    have hG_in_LK : BivarInSLP (d + 1) (d + 1) LK G := fun j hj i hi ↦ by
      have hiK : i < 2 ^ K := lt_of_lt_of_le hi (Nat.lt_pow_succ_log_self (by decide) d)
      have hEq := congrArg (fun Z ↦ (Z.coeff j).coeff i) hgK_eq
      simp only [coeff_truncBivar, hj, ↓reduceIte, coeff_truncPoly, hiK] at hEq
      exact hEq ▸ hgK_in j hj i hiK
    have hg_cw := computedWithin_aeval_affineShiftInv α β
      (hrec_g.symm ▸ bivarEvalOne_inSLP hLK h0_LK c hG_in_LK)
    rw [aeval_affineShiftInv_fwd] at hg_cw
    refine (arithCircuitSize_le_of_computedWithin hg_cw).trans (le_trans ?_
      (kaltofen_final_tally F hd he hLf))
    dsimp only [K] at hlK
    omega

/-- Non-degenerate concrete check for `kaltofen_factor_bound` over `ℚ`:
`g = X₁^2 - X₀`, `h = X₁^2 - X₀ + 1`, `f = g^2 * h` (`e = 2`). -/
private example :
    let g : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0
    let h : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 + 1
    ∃ C : ℕ, 1 ≤ C ∧
      arithCircuitSize g ≤
        C * polyMulComplexity ℚ g.totalDegree ^ 2 * polyMulComplexity ℚ (g.totalDegree * 2) *
          (arithCircuitSize (g ^ 2 * h) + 2 + g.totalDegree * Nat.log 2 2) := by
  intro g h
  obtain ⟨C, hC, hkal⟩ := kaltofen_factor_bound
  have hrel : IsRelPrime g h := IsCoprime.isRelPrime ⟨-1, 1, by
    dsimp only [g, h]
    ring⟩
  exact ⟨C, hC, hkal ℚ (g ^ 2 * h) g h 2 (by norm_num) hrel rfl⟩

section

private local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Non-degenerate positive-characteristic check for `kaltofen_factor_bound` over the concrete
infinite characteristic-5 field `RatFunc (ZMod 5)`: `g = X₁^2 - X₀`, `h = X₁^2 - X₀ + 1`,
`f = g^2 * h` (`e = 2`, `(2 : RatFunc (ZMod 5)) ≠ 0`). -/
private example :
    let g : MvPolynomial (Fin 2) (RatFunc (ZMod 5)) := MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0
    let h : MvPolynomial (Fin 2) (RatFunc (ZMod 5)) := MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 + 1
    ∃ C : ℕ, 1 ≤ C ∧
      arithCircuitSize g ≤
        C * polyMulComplexity (RatFunc (ZMod 5)) g.totalDegree ^ 2 *
            polyMulComplexity (RatFunc (ZMod 5)) (g.totalDegree * 2) *
          (arithCircuitSize (g ^ 2 * h) + 2 + g.totalDegree * Nat.log 2 2) := by
  intro g h
  have : Infinite (RatFunc (ZMod 5)) := Infinite.of_injective
    (fun k : ℕ ↦ algebraMap (Polynomial (ZMod 5)) (RatFunc (ZMod 5)) (Polynomial.X ^ k))
    fun m n hmn ↦ by
      have hpoly := IsFractionRing.injective (Polynomial (ZMod 5)) (RatFunc (ZMod 5)) hmn
      have hdeg := congrArg Polynomial.natDegree hpoly
      simpa using hdeg
  have h2ne : ((2 : ℕ) : RatFunc (ZMod 5)) ≠ 0 := by
    rw [← map_natCast (algebraMap (ZMod 5) (RatFunc (ZMod 5))), ← map_zero (algebraMap (ZMod 5) _)]
    exact (algebraMap (ZMod 5) (RatFunc (ZMod 5))).injective.ne (by decide : ((2 : ℕ) : ZMod 5) ≠ 0)
  obtain ⟨C, hC, hkal⟩ := kaltofen_factor_bound
  have hrel : IsRelPrime g h := IsCoprime.isRelPrime ⟨-1, 1, by
    dsimp only [g, h]
    ring⟩
  exact ⟨C, hC, hkal (RatFunc (ZMod 5)) (g ^ 2 * h) g h 2 h2ne hrel rfl⟩

end

end Cslib.Circuits.Arithmetic
