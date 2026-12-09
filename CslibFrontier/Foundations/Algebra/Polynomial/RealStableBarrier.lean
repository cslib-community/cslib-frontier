/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.Polynomial.HerglotzPartialFraction
public import CslibFrontier.Foundations.Algebra.Polynomial.RealStable
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multivariate `1 + ∂_k` Lower-Shift Barrier Lemma

Formalizes the multivariate `1 + ∂_k` lower-shift barrier lemma: for a real-stable polynomial
`p : MvPolynomial (Fin N) ℝ` strictly positive on `[u, ∞)` with logarithmic derivative
`∂_k p(u) / p(u) ≤ (1 - Δ) / (Δ (2 - Δ))`, applying `1 + ∂_k` preserves real-stability,
extends positivity to `[u[k ↦ u_k - Δ], ∞)`, and decreases `∂_j g(u') / g(u') ≤ ∂_j p(u) / p(u)`
for every `j ≠ k`.

## Main definitions

* `Cslib.RealStable.shiftPoly`: affine coordinate shift `p(x + u)` preserving
  `MvPolynomial.IsRealStable`.

## Main results

* `Cslib.RealStable.lower_shift_barrier`: the multivariate `1 + ∂_k` lower-shift barrier theorem.
-/

public section

namespace Cslib.RealStable

open Finset Filter Topology Polynomial MvPolynomial
open scoped BigOperators

section ShiftAndLogDeriv

/-- Affine coordinate translation `p(x + u)` on `MvPolynomial (Fin N) ℝ`. -/
@[expose] noncomputable def shiftPoly {N : ℕ} (u : Fin N → ℝ) (p : MvPolynomial (Fin N) ℝ) :
    MvPolynomial (Fin N) ℝ :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i => MvPolynomial.X i + MvPolynomial.C (u i)) p

private theorem shiftPoly_C {N : ℕ} (u : Fin N → ℝ) (a : ℝ) :
    shiftPoly u (MvPolynomial.C a) = MvPolynomial.C a := by
  rw [shiftPoly, MvPolynomial.eval₂Hom_C]

private theorem shiftPoly_X {N : ℕ} (u : Fin N → ℝ) (i : Fin N) :
    shiftPoly u (MvPolynomial.X i) = MvPolynomial.X i + MvPolynomial.C (u i) := by
  rw [shiftPoly, MvPolynomial.eval₂Hom_X']

private theorem shiftPoly_zero {N : ℕ} (u : Fin N → ℝ) :
    shiftPoly u 0 = 0 := by
  rw [shiftPoly, map_zero]

private theorem shiftPoly_add {N : ℕ} (u : Fin N → ℝ) (p q : MvPolynomial (Fin N) ℝ) :
    shiftPoly u (p + q) = shiftPoly u p + shiftPoly u q := by
  rw [shiftPoly, shiftPoly, shiftPoly, map_add]

private theorem shiftPoly_mul {N : ℕ} (u : Fin N → ℝ) (p q : MvPolynomial (Fin N) ℝ) :
    shiftPoly u (p * q) = shiftPoly u p * shiftPoly u q := by
  rw [shiftPoly, shiftPoly, shiftPoly, map_mul]

private theorem shiftPoly_shiftPoly_neg {N : ℕ} (u : Fin N → ℝ) (p : MvPolynomial (Fin N) ℝ) :
    shiftPoly (-u) (shiftPoly u p) = p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [shiftPoly_C]
  | add p q hp hq => rw [shiftPoly_add, shiftPoly_add, hp, hq]
  | mul_X p j h =>
    rw [shiftPoly_mul, shiftPoly_mul, h, shiftPoly_X, shiftPoly_add, shiftPoly_X, shiftPoly_C]
    simp only [Pi.neg_apply, map_neg]; ring

theorem eval_shiftPoly {N : ℕ} (u v : Fin N → ℝ) (p : MvPolynomial (Fin N) ℝ) :
    MvPolynomial.eval v (shiftPoly u p) = MvPolynomial.eval (fun i => v i + u i) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [shiftPoly_C]
  | add p q hp hq => rw [shiftPoly_add, MvPolynomial.eval_add, MvPolynomial.eval_add, hp, hq]
  | mul_X p j h =>
    rw [shiftPoly_mul, shiftPoly_X, MvPolynomial.eval_mul, MvPolynomial.eval_mul,
      MvPolynomial.eval_add, MvPolynomial.eval_X, MvPolynomial.eval_X, MvPolynomial.eval_C, h]

theorem isRealStable_shiftPoly {N : ℕ} (u : Fin N → ℝ) {p : MvPolynomial (Fin N) ℝ}
    (hp : p.IsRealStable) : (shiftPoly u p).IsRealStable := by
  rcases hp with rfl | hp_uh
  · left; exact shiftPoly_zero u
  have hevC (f : MvPolynomial (Fin N) ℝ) (z : Fin N → ℂ) :
      MvPolynomial.aeval z (shiftPoly u f) =
        MvPolynomial.aeval (fun i => z i + (u i : ℂ)) f := by
    induction f using MvPolynomial.induction_on with
    | C a => simp [shiftPoly_C]
    | add f₁ f₂ h₁ h₂ => rw [shiftPoly_add, map_add, h₁, h₂, map_add]
    | mul_X f₁ j h =>
      rw [shiftPoly_mul, shiftPoly_X, map_mul, map_add, MvPolynomial.aeval_X,
        MvPolynomial.aeval_C, Complex.coe_algebraMap, h, map_mul, MvPolynomial.aeval_X]
  refine Or.inr fun z hz => ?_
  rw [hevC]; exact hp_uh _ fun i => by simpa using hz i

theorem pderiv_shiftPoly {N : ℕ} (u : Fin N → ℝ) (k : Fin N) (p : MvPolynomial (Fin N) ℝ) :
    MvPolynomial.pderiv k (shiftPoly u p) = shiftPoly u (MvPolynomial.pderiv k p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [shiftPoly_C, shiftPoly_zero]
  | add p q hp hq => rw [shiftPoly_add, map_add, map_add, shiftPoly_add, hp, hq]
  | mul_X p j h =>
    rw [shiftPoly_mul, shiftPoly_X, MvPolynomial.pderiv_mul, map_add, MvPolynomial.pderiv_X,
      MvPolynomial.pderiv_C, add_zero, h, MvPolynomial.pderiv_mul, shiftPoly_add, shiftPoly_mul,
      shiftPoly_mul, MvPolynomial.pderiv_X]
    by_cases hjk : j = k
    · subst hjk
      simp only [Pi.single_eq_same, mul_one]
      rw [← shiftPoly_X, show (1 : MvPolynomial (Fin N) ℝ) = MvPolynomial.C 1 from rfl,
        shiftPoly_C, MvPolynomial.C_1, mul_one]
    · rw [Pi.single_eq_of_ne hjk, mul_zero, add_zero, shiftPoly_zero, mul_zero, add_zero,
        ← shiftPoly_X]

private theorem mvLine_pos_roots_neg {N : ℕ} {p : MvPolynomial (Fin N) ℝ} (hp : p.IsRealStable)
    (i : Fin N) (v : Fin N → ℝ)
    (hv : ∀ t : ℝ, 0 ≤ t → 0 < MvPolynomial.eval (Function.update v i t) p) :
    let q := mvLine p i v
    q ≠ 0 ∧ 0 < q.leadingCoeff ∧ q.roots.card = q.natDegree ∧
      (∀ r ∈ q.roots, r < 0) ∧
      (∀ t : ℝ, (∀ r ∈ q.roots, r < t) → 0 < q.eval t ∧
        q.derivative.eval t / q.eval t = (q.roots.map fun r => (t - r)⁻¹).sum) := by
  intro q
  have hq0 : q ≠ 0 := fun h0 => by
    have h0' := hv 0 le_rfl; dsimp only [q] at h0
    rw [← eval_mvLine, h0, Polynomial.eval_zero] at h0'; linarith
  have hlc0 : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
  let qm := Polynomial.C q.leadingCoeff⁻¹ * q
  have hqm_monic : qm.Monic := by
    dsimp only [qm]
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hlc0]
  have huh := mvLine_upperHalf_ne_zero hp i v hq0
  have hqm_uh : ∀ z : ℂ, 0 < z.im → (qm.map (algebraMap ℝ ℂ)).eval z ≠ 0 :=
    fun z hz => by
      dsimp only [qm]
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C]
      exact mul_ne_zero (by simpa using inv_ne_zero hlc0) (huh z hz)
  have hrt := (isRealRooted_of_upperHalf_ne_zero hqm_monic hqm_uh).2
  have hsplit : q.roots.card = q.natDegree := by
    simpa only [qm, Polynomial.roots_C_mul _ (inv_ne_zero hlc0),
      Polynomial.natDegree_C_mul (inv_ne_zero hlc0)] using hrt
  have hroots : ∀ r ∈ q.roots, r < 0 := fun r hr => by
    by_contra hle; push Not at hle
    have hpos := hv r hle
    rw [← eval_mvLine, (Polynomial.mem_roots hq0).mp hr] at hpos; linarith
  have hprod : q = Polynomial.C q.leadingCoeff *
      (q.roots.map fun r => Polynomial.X - Polynomial.C r).prod :=
    ((Polynomial.splits_iff_card_roots).mpr hsplit).eq_prod_roots
  have hprod_pos : ∀ t : ℝ, (∀ r ∈ q.roots, r < t) →
      0 < (q.roots.map fun r => Polynomial.X - Polynomial.C r).prod.eval t :=
    fun t ht => by
      rw [Polynomial.eval_multiset_prod]
      exact Multiset.prod_pos fun x hx => by
        obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.mp hx
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hg
        simp; linarith [ht r hr]
  have hlc : 0 < q.leadingCoeff := by
    have h0 := hv 0 le_rfl; rw [← eval_mvLine] at h0
    dsimp only [q] at hprod
    nth_rw 1 [hprod] at h0; rw [Polynomial.eval_mul, Polynomial.eval_C] at h0
    exact pos_of_mul_pos_left h0 (hprod_pos 0 hroots).le
  refine ⟨hq0, hlc, hsplit, hroots, fun t ht => ?_⟩
  have hqt : 0 < q.eval t := by
    nth_rw 1 [hprod]; rw [Polynomial.eval_mul, Polynomial.eval_C]
    exact mul_pos hlc (hprod_pos t ht)
  exact ⟨hqt, poly_logDeriv_eq_sum_inv q hsplit hq0 hqt.ne'⟩

private theorem ray_logDeriv_le {N : ℕ} {p : MvPolynomial (Fin N) ℝ} (hp : p.IsRealStable)
    {k : Fin N} {u v : Fin N → ℝ} (hle : ∀ i, u i ≤ v i) (hvk : v k = u k)
    (hpos : ∀ w, (∀ i, u i ≤ w i) → 0 < MvPolynomial.eval w p) :
    MvPolynomial.eval v (MvPolynomial.pderiv k p) / MvPolynomial.eval v p ≤
      MvPolynomial.eval u (MvPolynomial.pderiv k p) / MvPolynomial.eval u p := by
  let p₀ := shiftPoly u p
  have hp₀ : p₀.IsRealStable := isRealStable_shiftPoly u hp
  have hpos₀ (w : Fin N → ℝ) (hw : ∀ i, 0 ≤ w i) : 0 < MvPolynomial.eval w p₀ := by
    rw [eval_shiftPoly]; exact hpos _ fun i => by linarith [hw i]
  have hstep : ∀ m ≤ N,
      let v_m : Fin N → ℝ := fun i => if i.val < m then v i - u i else 0
      MvPolynomial.eval v_m (MvPolynomial.pderiv k p₀) / MvPolynomial.eval v_m p₀ ≤
        MvPolynomial.eval 0 (MvPolynomial.pderiv k p₀) / MvPolynomial.eval 0 p₀ := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hmN : m < N := hm; let j : Fin N := ⟨m, hmN⟩
      let v_m : Fin N → ℝ := fun i => if i.val < m then v i - u i else 0
      let v_s : Fin N → ℝ := fun i => if i.val < m + 1 then v i - u i else 0
      have hv_s : v_s = Function.update v_m j (v j - u j) := by
        ext i; dsimp only [v_s, v_m, Function.update]
        by_cases hij : i = j
        · subst hij; simp [j]
        · have hne : i.val ≠ m := fun h => hij (Fin.ext h)
          simp only [hij, ↓reduceDIte, Nat.lt_succ_iff_lt_or_eq, hne, or_false]
      by_cases hjk : j = k
      · have heqv : v_s = v_m := by
          rw [hv_s, hjk, hvk, sub_self]; ext i
          dsimp only [Function.update]; split_ifs with hik
          · subst hik; simp [v_m, ← hjk, j]
          · rfl
        rw [show (fun i => if i.val < m + 1 then v i - u i else 0) = v_s from rfl, heqv]
        exact ih hmN.le
      · have hvm_nn : ∀ i, 0 ≤ v_m i := fun i => by
          dsimp only [v_m]; split_ifs with hi
          · linarith [hle i]
          · exact le_rfl
        have hanti := biv_logDeriv_antitone hp₀ (Ne.symm hjk) v_m fun t ht => hpos₀ _ fun i => by
          by_cases hij : i = j
          · subst hij; simpa using ht
          · simpa [Function.update, hij] using hvm_nn i
        have hle' := hanti (a := (0 : ℝ)) (b := v j - u j)
          (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by linarith [hle j])) (by linarith [hle j])
        dsimp only at hle'
        conv_rhs at hle' => rw [Function.update_eq_self_iff.mpr (by simp [v_m, j])]
        exact (hv_s ▸ hle').trans (ih hmN.le)
  have hN := hstep N le_rfl
  have hv_eq : (fun i : Fin N => if i.val < N then v i - u i else 0) = fun i => v i - u i := by
    ext i; simp [i.isLt]
  dsimp only [p₀] at hN
  rw [hv_eq, pderiv_shiftPoly, eval_shiftPoly, eval_shiftPoly, eval_shiftPoly, eval_shiftPoly] at hN
  simpa [sub_add_cancel, zero_add] using hN

end ShiftAndLogDeriv

section BarrierProof

private theorem lower_shift_barrier_pos {N : ℕ} {p : MvPolynomial (Fin N) ℝ} (hp : p.IsRealStable)
    (k : Fin N) {Δ : ℝ} (hΔ0 : 0 < Δ)
    (hpos : ∀ v : Fin N → ℝ, (∀ i, 0 ≤ v i) → 0 < MvPolynomial.eval v p)
    (hs : MvPolynomial.eval 0 (MvPolynomial.pderiv k p) / MvPolynomial.eval 0 p ≤
      (1 - Δ) / (Δ * (2 - Δ))) (hΔ1 : Δ < 1) :
    (p + MvPolynomial.pderiv k p).IsRealStable ∧
      ∀ v : Fin N → ℝ, (∀ i, Function.update (0 : Fin N → ℝ) k (-Δ) i ≤ v i) →
        0 < MvPolynomial.eval v (p + MvPolynomial.pderiv k p) := by
  have hs_lt : MvPolynomial.eval 0 (MvPolynomial.pderiv k p) / MvPolynomial.eval 0 p < 1 / Δ := by
    have h1 : (1 - Δ) / (Δ * (2 - Δ)) < 1 / Δ := by
      rw [div_lt_div_iff₀ (mul_pos hΔ0 (by linarith)) hΔ0]; nlinarith
    exact hs.trans_lt h1
  have hpos_v : ∀ v : Fin N → ℝ, (∀ i, Function.update (0 : Fin N → ℝ) k (-Δ) i ≤ v i) →
      0 < MvPolynomial.eval v (p + MvPolynomial.pderiv k p) := fun v hv => by
    let v' := Function.update v k 0
    have hv'0 : ∀ i, 0 ≤ v' i := fun i => by
      by_cases hik : i = k
      · simp [v', hik]
      · simpa [v', Function.update, hik] using hv i
    have hray := ray_logDeriv_le hp (u := 0) (v := v') hv'0 (Function.update_self k 0 v) hpos
    let q := mvLine p k v'
    obtain ⟨hq0, hlc, hsplit, hroots, hq_eval⟩ := mvLine_pos_roots_neg hp k v' fun t ht =>
      hpos _ fun i => by by_cases hik : i = k <;> simp [Function.update, hik, ht, hv'0 i]
    have hq0_lt : q.derivative.eval 0 / q.eval 0 < 1 / Δ := by
      have h0eq : q.derivative.eval 0 / q.eval 0 =
          MvPolynomial.eval v' (MvPolynomial.pderiv k p) / MvPolynomial.eval v' p := by
        simp only [q, derivative_mvLine, eval_mvLine]
        rw [Function.update_eq_self_iff.mpr (Function.update_self k 0 v).symm]
      rw [h0eq]; exact hray.trans_lt hs_lt
    have hroots_lt : ∀ r ∈ q.roots, r < -Δ := fun r hr => by
      have hr0 := hroots r hr
      have hsum_nn : ∀ x ∈ (q.roots.map fun y => (0 - y)⁻¹), 0 ≤ x := fun x hx => by
        obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
        exact inv_nonneg.mpr (by linarith [hroots y hy])
      have hmem := Multiset.single_le_sum hsum_nn _ (Multiset.mem_map.mpr ⟨r, hr, rfl⟩)
      rw [← (hq_eval 0 hroots).2] at hmem
      have hinv_lt : (0 - r)⁻¹ < 1 / Δ := hmem.trans_lt hq0_lt
      rw [zero_sub, one_div, inv_lt_inv₀ (by linarith) hΔ0] at hinv_lt; linarith
    have hvk : -Δ ≤ v k := by simpa using hv k
    obtain ⟨hqv_pos, hqv_sum⟩ := hq_eval (v k) fun r hr => lt_of_lt_of_le (hroots_lt r hr) hvk
    have hder_nn : 0 ≤ q.derivative.eval (v k) := by
      have hsum : 0 ≤ (q.roots.map fun y => (v k - y)⁻¹).sum :=
        Multiset.sum_nonneg fun x hx => by
          obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
          exact inv_nonneg.mpr (by linarith [hroots_lt y hy])
      rw [← hqv_sum] at hsum
      exact (div_nonneg_iff.mp hsum).elim (fun h => h.1) fun h => by linarith [h.2]
    have hev_g : MvPolynomial.eval v (p + MvPolynomial.pderiv k p) =
        q.eval (v k) + q.derivative.eval (v k) := by
      simp only [q, map_add, derivative_mvLine, eval_mvLine, v', Function.update_idem,
        Function.update_eq_self]
    rw [hev_g]; linarith
  exact ⟨isRealStable_one_add_pderiv hp k, hpos_v⟩

private theorem herglotz_shift_ratio_ineq {k : ℕ} {α b : Fin k → ℝ} {Δ : ℝ} (hΔ0 : 0 < Δ)
    (hb : ∀ l, 0 < α l ∧ Δ < b l) :
    (∑ l : Fin k, α l / (-Δ + b l)) - (∑ l : Fin k, α l / (0 + b l)) ≤
      -Δ * (-∑ l : Fin k, α l / (-Δ + b l) ^ 2) := by
  rw [neg_mul_neg, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun l _ => ?_
  obtain ⟨hα, hbl⟩ := hb l
  have h1 : 0 < b l - Δ := by linarith
  have h2 : 0 < b l := by linarith
  rw [show -Δ + b l = b l - Δ by ring, zero_add, div_sub_div _ _ h1.ne' h2.ne']
  have hnum : α l * b l - (b l - Δ) * α l = Δ * α l := by ring
  rw [hnum, mul_div_assoc', div_le_div_iff₀ (mul_pos h1 h2) (sq_pos_of_pos h1)]
  have hpos_m : 0 < Δ * α l * (b l - Δ) := mul_pos (mul_pos hΔ0 hα) h1
  nlinarith

private theorem logDeriv_deriv_formula {N : ℕ} {p : MvPolynomial (Fin N) ℝ} {k j : Fin N}
    {q₀ r₀ : Polynomial ℝ} {w : ℝ} (hq_pos : 0 < q₀.eval w) {ψ' : ℝ}
    (hder : HasDerivAt (fun x => r₀.eval x / q₀.eval x) ψ' w)
    (hr_eq : r₀.eval w = MvPolynomial.eval (Function.update 0 k w) (MvPolynomial.pderiv j p))
    (hrd_eq : r₀.derivative.eval w =
      MvPolynomial.eval (Function.update 0 k w) (MvPolynomial.pderiv k (MvPolynomial.pderiv j p)))
    (hq_eq : q₀.eval w = MvPolynomial.eval (Function.update 0 k w) p)
    (hqd_eq : q₀.derivative.eval w =
      MvPolynomial.eval (Function.update 0 k w) (MvPolynomial.pderiv k p))
    {g : MvPolynomial (Fin N) ℝ} (hg_eq : g = p + MvPolynomial.pderiv k p)
    (hg_pos : 0 < MvPolynomial.eval (Function.update 0 k w) g) :
    MvPolynomial.eval (Function.update 0 k w) (MvPolynomial.pderiv j g) /
      MvPolynomial.eval (Function.update 0 k w) g =
      r₀.eval w / q₀.eval w + ψ' / (1 + q₀.derivative.eval w / q₀.eval w) := by
  have hψ' : ψ' = (r₀.derivative.eval w * q₀.eval w - r₀.eval w * q₀.derivative.eval w) /
      q₀.eval w ^ 2 :=
    hder.unique ((r₀.hasDerivAt w).div (q₀.hasDerivAt w) hq_pos.ne')
  have hder_comm : MvPolynomial.pderiv j (MvPolynomial.pderiv k p) =
      MvPolynomial.pderiv k (MvPolynomial.pderiv j p) := MvPolynomial.pderiv_comm j k p
  have hg_val : MvPolynomial.eval (Function.update 0 k w) g = q₀.eval w + q₀.derivative.eval w := by
    rw [hg_eq, MvPolynomial.eval_add, ← hq_eq, ← hqd_eq]
  have hgj_val : MvPolynomial.eval (Function.update 0 k w) (MvPolynomial.pderiv j g) =
      r₀.eval w + r₀.derivative.eval w := by
    rw [hg_eq, map_add, MvPolynomial.eval_add, hder_comm, ← hr_eq, ← hrd_eq]
  have h1phi : 1 + q₀.derivative.eval w / q₀.eval w ≠ 0 := by
    intro h0
    have hq_sum : q₀.eval w + q₀.derivative.eval w = 0 := by
      have := mul_eq_zero_of_left h0 (q₀.eval w); field_simp [hq_pos.ne'] at this; linarith
    rw [hg_val] at hg_pos; linarith
  have hqsum_ne : q₀.eval w + q₀.derivative.eval w ≠ 0 := by linarith [hg_val, hg_pos]
  rw [hg_val, hgj_val, hψ']
  field_simp [hq_pos.ne', h1phi, hqsum_ne]
  ring

private theorem roots_le_neg_B_lo {q₀ : Polynomial ℝ} {Δ s₀ B_lo : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hB_lo : B_lo = Δ * (2 - Δ) / (1 - Δ)) (hroots : ∀ r ∈ q₀.roots, r < 0)
    (hs₀_eq : s₀ = (q₀.roots.map fun r => (0 - r)⁻¹).sum)
    (hs₀_le : s₀ ≤ (1 - Δ) / (Δ * (2 - Δ))) : ∀ r ∈ q₀.roots, r ≤ -B_lo := fun r hr => by
  have hsum_nn : ∀ x ∈ (q₀.roots.map fun y => (0 - y)⁻¹), 0 ≤ x := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
    exact inv_nonneg.mpr (by linarith [hroots y hy])
  have hmem := Multiset.single_le_sum hsum_nn _ (Multiset.mem_map.mpr ⟨r, hr, rfl⟩)
  have hle : (-r)⁻¹ ≤ B_lo⁻¹ := by
    have : (1 - Δ) / (Δ * (2 - Δ)) = B_lo⁻¹ := by rw [hB_lo, inv_div]
    rw [zero_sub] at hmem; linarith [hmem, hs₀_eq, hs₀_le]
  have hB_pos : 0 < B_lo := by rw [hB_lo]; exact div_pos (mul_pos hΔ0 (by linarith)) (by linarith)
  linarith [(inv_le_inv₀ (by linarith [hroots r hr]) hB_pos).mp hle]

private theorem phi_negDelta_le {q₀ : Polynomial ℝ} {Δ B_lo s₀ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hB_lo : B_lo = Δ * (2 - Δ) / (1 - Δ)) (hroots : ∀ r ∈ q₀.roots, r < 0)
    (hroots_le : ∀ r ∈ q₀.roots, r ≤ -B_lo) (hs₀_eq : s₀ = (q₀.roots.map fun r => (0 - r)⁻¹).sum)
    (hs₀_le : s₀ ≤ (1 - Δ) / (Δ * (2 - Δ))) :
    (q₀.roots.map fun r => (-Δ - r)⁻¹).sum ≤ (1 - Δ) / Δ := by
  have hds₀_lt : Δ * s₀ < 1 := by
    have hmul : Δ * ((1 - Δ) / (Δ * (2 - Δ))) = (1 - Δ) / (2 - Δ) := by field_simp
    have hlt1 : (1 - Δ) / (2 - Δ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    have hs_mul : Δ * s₀ ≤ Δ * ((1 - Δ) / (Δ * (2 - Δ))) :=
      mul_le_mul_of_nonneg_left hs₀_le hΔ0.le
    linarith
  have hΔB : Δ < B_lo := by rw [hB_lo, lt_div_iff₀ (by linarith)]; nlinarith
  have hterm : ∀ r ∈ q₀.roots, (-Δ - r)⁻¹ ≤ (1 - Δ * s₀)⁻¹ * (0 - r)⁻¹ := fun r hr => by
    have hr0_nn : ∀ y ∈ (q₀.roots.map fun t => (0 - t)⁻¹), 0 ≤ y := fun y hy => by
      obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hy
      exact inv_nonneg.mpr (by linarith [hroots t ht])
    have hrm_le : (0 - r)⁻¹ ≤ s₀ := hs₀_eq ▸ Multiset.single_le_sum hr0_nn _
      (Multiset.mem_map.mpr ⟨r, hr, rfl⟩)
    have hnr : 0 < -r := by linarith [hroots r hr]
    have hdr : 0 < -Δ - r := by linarith [hroots_le r hr, hΔB]
    rw [zero_sub, ← mul_inv, inv_le_inv₀ hdr (mul_pos (by linarith) hnr)]
    have hmul : Δ ≤ (-r) * (Δ * s₀) := by
      calc Δ = (-r) * (Δ * (-r)⁻¹) := by rw [mul_left_comm, mul_inv_cancel₀ hnr.ne', mul_one]
        _ ≤ (-r) * (Δ * s₀) := by gcongr; simpa [zero_sub] using hrm_le
    linarith
  have hsum_le : (q₀.roots.map fun r => (-Δ - r)⁻¹).sum ≤ (1 - Δ * s₀)⁻¹ * s₀ := by
    calc (q₀.roots.map fun r => (-Δ - r)⁻¹).sum
        ≤ (q₀.roots.map fun r => (1 - Δ * s₀)⁻¹ * (0 - r)⁻¹).sum :=
          Multiset.sum_map_le_sum_map _ _ hterm
      _ = (1 - Δ * s₀)⁻¹ * (q₀.roots.map fun r => (0 - r)⁻¹).sum := by
          rw [← Multiset.sum_map_mul_left]
      _ = (1 - Δ * s₀)⁻¹ * s₀ := by rw [hs₀_eq]
  refine hsum_le.trans ?_
  rw [← div_eq_inv_mul, div_le_div_iff₀ (by linarith) hΔ0]
  have h2m : (2 - Δ) ≠ 0 := by linarith
  have hprod : Δ * (2 - Δ) * s₀ ≤ 1 - Δ := by
    calc Δ * (2 - Δ) * s₀ ≤ Δ * (2 - Δ) * ((1 - Δ) / (Δ * (2 - Δ))) :=
          mul_le_mul_of_nonneg_left hs₀_le (mul_pos hΔ0 (by linarith)).le
      _ = 1 - Δ := by field_simp [hΔ0.ne', h2m]
  nlinarith

private theorem herglotz_of_mvLine_biv {N : ℕ} {p : MvPolynomial (Fin N) ℝ} (hp : p.IsRealStable)
    (k j : Fin N) (hjk : j ≠ k) {Δ B_lo : ℝ} (hΔ0 : 0 < Δ) (hB_lo : Δ < B_lo)
    (hpos : ∀ v : Fin N → ℝ, (∀ i, 0 ≤ v i) → 0 < MvPolynomial.eval v p)
    (hq0 : mvLine p k 0 ≠ 0) (hsplit : (mvLine p k 0).roots.card = (mvLine p k 0).natDegree)
    (hlc : 0 < (mvLine p k 0).leadingCoeff)
    (hroots_le : ∀ r ∈ (mvLine p k 0).roots, r ≤ -B_lo) :
    let q₀ := mvLine p k 0; let r₀ := mvLine (MvPolynomial.pderiv j p) k 0
    ∃ (c₀ : ℝ) (nc : ℕ) (α b : Fin nc → ℝ),
      (∀ l : Fin nc, 0 < α l ∧ B_lo ≤ b l) ∧
      (∀ w : ℝ, -Δ ≤ w → r₀.eval w / q₀.eval w = c₀ + ∑ l : Fin nc, α l / (w + b l) ∧
        HasDerivAt (fun x => r₀.eval x / q₀.eval x) (-∑ l : Fin nc, α l / (w + b l) ^ 2) w) := by
  intro q₀ r₀
  let A := Polynomial.C q₀.leadingCoeff⁻¹ * q₀; let R := Polynomial.C q₀.leadingCoeff⁻¹ * r₀
  have hA_m : A.Monic := by
    dsimp only [A]
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hlc.ne']
  have hA_roots : A.roots = q₀.roots := Polynomial.roots_C_mul _ (inv_ne_zero hlc.ne')
  have hA_split : A.roots.card = A.natDegree := by
    rwa [hA_roots, Polynomial.natDegree_C_mul (inv_ne_zero hlc.ne')]
  have hdiv : ∀ x : ℝ, R.eval x / A.eval x = r₀.eval x / q₀.eval x := fun x => by
    dsimp only [R, A]; rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
      mul_div_mul_left _ _ (inv_ne_zero hlc.ne')]
  have hdivC : ∀ z : ℂ, (R.map (algebraMap ℝ ℂ)).eval z / (A.map (algebraMap ℝ ℂ)).eval z =
      (r₀.map (algebraMap ℝ ℂ)).eval z / (q₀.map (algebraMap ℝ ℂ)).eval z := fun z => by
    dsimp only [R, A]
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul,
      Polynomial.eval_mul, Polynomial.eval_C, Complex.coe_algebraMap,
      mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (inv_ne_zero hlc.ne'))]
  have hr_ge0 : ∀ x : ℝ, 0 ≤ x → 0 ≤ R.eval x / A.eval x := fun x hx => by
    rw [hdiv]
    obtain ⟨_, _, _, hrt_j, hev_j⟩ := mvLine_pos_roots_neg hp j (Function.update 0 k x) fun t ht =>
      hpos _ fun i => by
        by_cases hij : i = j
        · simp [Function.update, hij, ht]
        · by_cases hik : i = k
          · simp [Function.update, hik, hjk.symm, hx]
          · simp [Function.update, hij, hik]
    have hnn := Multiset.sum_nonneg (s := (mvLine p j (Function.update 0 k x)).roots.map fun r =>
        (0 - r)⁻¹) fun y hy => by
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy; exact inv_nonneg.mpr (by linarith [hrt_j r hr])
    have hj_eq := (hev_j 0 hrt_j).2
    have hupd : Function.update (Function.update (0 : Fin N → ℝ) k x) j (0 : ℝ) =
        Function.update (0 : Fin N → ℝ) k x :=
      Function.update_eq_self_iff.mpr (by rw [Function.update_of_ne hjk]; rfl)
    rw [derivative_mvLine, eval_mvLine, eval_mvLine, hupd] at hj_eq
    rw [← hj_eq] at hnn
    exact hnn.trans_eq (by simp [r₀, q₀, eval_mvLine])
  have huh : ∀ z : ℂ, 0 < z.im →
      ((R.map (algebraMap ℝ ℂ)).eval z / (A.map (algebraMap ℝ ℂ)).eval z).im ≤ 0 := fun z hz => by
    rw [hdivC]; exact biv_logDeriv_im_nonpos hp hjk 0 hq0 z hz
  obtain ⟨c₀, nc, α, b, -, hαb, hpf⟩ := rational_herglotz_partial_fraction hA_m hA_split hB_lo
    (by rwa [hA_roots]) (by linarith) hr_ge0 huh
  exact ⟨c₀, nc, α, b, hαb, fun w hw => by simpa only [hdiv] using hpf w hw⟩

private theorem lower_shift_barrier_logDeriv_zero {N : ℕ} {p : MvPolynomial (Fin N) ℝ}
    (hp : p.IsRealStable) (k : Fin N) {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hpos : ∀ v : Fin N → ℝ, (∀ i, 0 ≤ v i) → 0 < MvPolynomial.eval v p)
    (hs : MvPolynomial.eval 0 (MvPolynomial.pderiv k p) / MvPolynomial.eval 0 p ≤
      (1 - Δ) / (Δ * (2 - Δ))) (j : Fin N) (hjk : j ≠ k) :
    let g := p + MvPolynomial.pderiv k p
    let u' := Function.update (0 : Fin N → ℝ) k (-Δ)
    MvPolynomial.eval u' (MvPolynomial.pderiv j g) / MvPolynomial.eval u' g ≤
      MvPolynomial.eval 0 (MvPolynomial.pderiv j p) / MvPolynomial.eval 0 p := by
  intro g u'
  obtain ⟨_, hpos_g⟩ := lower_shift_barrier_pos hp k hΔ0 hpos hs hΔ1
  let q₀ := mvLine p k 0; let r₀ := mvLine (MvPolynomial.pderiv j p) k 0
  obtain ⟨hq0, hlc, hsplit, hroots, hq_eval⟩ := mvLine_pos_roots_neg hp k 0 fun t ht =>
    hpos _ fun i => by by_cases hik : i = k <;> simp [Function.update, hik, ht]
  let B_lo := Δ * (2 - Δ) / (1 - Δ)
  have hB_lo : Δ < B_lo := by dsimp only [B_lo]; rw [lt_div_iff₀ (by linarith)]; nlinarith
  have hs₀_le : q₀.derivative.eval 0 / q₀.eval 0 ≤ (1 - Δ) / (Δ * (2 - Δ)) := by
    simpa [q₀, derivative_mvLine, eval_mvLine] using hs
  have hroots_le := roots_le_neg_B_lo hΔ0 hΔ1 rfl hroots (hq_eval 0 hroots).2 hs₀_le
  obtain ⟨c₀, nc, α, b, hαb, hpf⟩ := herglotz_of_mvLine_biv hp k j hjk hΔ0 hB_lo hpos hq0 hsplit
    hlc hroots_le
  obtain ⟨hpf_neg, hder_neg⟩ := hpf (-Δ) le_rfl
  obtain ⟨hpf_zero, _⟩ := hpf 0 (by linarith)
  obtain ⟨hq_neg_pos, hphi_neg_eq⟩ := hq_eval (-Δ) fun r hr => by linarith [hroots_le r hr]
  have hder_u' := logDeriv_deriv_formula (k := k) (j := j) (p := p) hq_neg_pos hder_neg
    (by simp [eval_mvLine]) (by simp [derivative_mvLine, eval_mvLine])
    (by simp [eval_mvLine]) (by simp [derivative_mvLine, eval_mvLine]) rfl
    (hpos_g u' fun _ => le_rfl)
  have hphi_le : q₀.derivative.eval (-Δ) / q₀.eval (-Δ) ≤ (1 - Δ) / Δ := by
    rw [hphi_neg_eq]; exact phi_negDelta_le hΔ0 hΔ1 rfl hroots hroots_le (hq_eval 0 hroots).2 hs₀_le
  have hphi_nn : 0 ≤ q₀.derivative.eval (-Δ) / q₀.eval (-Δ) := by
    rw [hphi_neg_eq]; exact Multiset.sum_nonneg fun y hy => by
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
      exact inv_nonneg.mpr (by linarith [hroots_le r hr])
  have hΔ_inv : Δ ≤ (1 + q₀.derivative.eval (-Δ) / q₀.eval (-Δ))⁻¹ := by
    have h1le : 1 + q₀.derivative.eval (-Δ) / q₀.eval (-Δ) ≤ Δ⁻¹ := by
      have h1sub : 1 + (1 - Δ) / Δ = Δ⁻¹ := by field_simp [hΔ0.ne']; ring
      linarith [hphi_le, h1sub]
    exact (le_inv_comm₀ hΔ0 (by linarith)).mpr h1le
  have hderiv_nonpos : (-∑ l : Fin nc, α l / (-Δ + b l) ^ 2) ≤ 0 :=
    neg_nonpos.mpr (Finset.sum_nonneg fun l _ => div_nonneg (hαb l).1.le (sq_nonneg _))
  have hineq1 := herglotz_shift_ratio_ineq hΔ0 fun l => ⟨(hαb l).1, hB_lo.trans_le (hαb l).2⟩
  have hdiv_le : (-∑ l : Fin nc, α l / (-Δ + b l) ^ 2) /
      (1 + q₀.derivative.eval (-Δ) / q₀.eval (-Δ)) ≤
      -(-Δ * (-∑ l : Fin nc, α l / (-Δ + b l) ^ 2)) := by
    rw [div_eq_mul_inv]
    exact (mul_le_mul_of_nonpos_left hΔ_inv hderiv_nonpos).trans_eq (by ring)
  have h0eq : r₀.eval 0 / q₀.eval 0 =
      MvPolynomial.eval 0 (MvPolynomial.pderiv j p) / MvPolynomial.eval 0 p := by
    simp [r₀, q₀, eval_mvLine]
  dsimp only [r₀, q₀] at h0eq
  rw [hder_u', hpf_neg, ← h0eq, hpf_zero]
  linarith [hineq1, hdiv_le]

/-- **Multivariate `1 + ∂_k` lower-shift barrier lemma**: for real-stable
`p : MvPolynomial (Fin N) ℝ` positive on `[u, ∞)` with `∂_k p(u) / p(u) ≤ (1 - Δ) / (Δ (2 - Δ))`,
`g := p + ∂_k p` is real-stable, strictly positive on `[u[k ↦ u_k - Δ], ∞)`, and satisfies
`∂_j g(u') / g(u') ≤ ∂_j p(u) / p(u)` for every `j ≠ k`. -/
theorem lower_shift_barrier {N : ℕ} {p : MvPolynomial (Fin N) ℝ} (hp : p.IsRealStable)
    (k : Fin N) (u : Fin N → ℝ) {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hpos : ∀ v : Fin N → ℝ, (∀ i, u i ≤ v i) → 0 < MvPolynomial.eval v p)
    (hs : MvPolynomial.eval u (MvPolynomial.pderiv k p) / MvPolynomial.eval u p ≤
      (1 - Δ) / (Δ * (2 - Δ))) :
    let g := p + MvPolynomial.pderiv k p
    let u' := Function.update u k (u k - Δ)
    g.IsRealStable ∧
      (∀ v : Fin N → ℝ, (∀ i, u' i ≤ v i) → 0 < MvPolynomial.eval v g) ∧
      ∀ j : Fin N, j ≠ k →
        MvPolynomial.eval u' (MvPolynomial.pderiv j g) / MvPolynomial.eval u' g ≤
          MvPolynomial.eval u (MvPolynomial.pderiv j p) / MvPolynomial.eval u p := by
  intro g u'
  let p₀ := shiftPoly u p
  have hp₀ : p₀.IsRealStable := isRealStable_shiftPoly u hp
  have hpos₀ : ∀ v : Fin N → ℝ, (∀ i, 0 ≤ v i) → 0 < MvPolynomial.eval v p₀ := fun v hv => by
    rw [eval_shiftPoly]; exact hpos _ fun i => by linarith [hv i]
  have hs₀ : MvPolynomial.eval 0 (MvPolynomial.pderiv k p₀) / MvPolynomial.eval 0 p₀ ≤
      (1 - Δ) / (Δ * (2 - Δ)) := by
    rw [pderiv_shiftPoly, eval_shiftPoly, eval_shiftPoly]; simpa [zero_add] using hs
  obtain ⟨hg₀_rs, hg₀_pos⟩ := lower_shift_barrier_pos hp₀ k hΔ0 hpos₀ hs₀ hΔ1
  have hg₀_eq : shiftPoly u g = p₀ + MvPolynomial.pderiv k p₀ := by
    dsimp only [g]; rw [shiftPoly_add, pderiv_shiftPoly]
  have hg_rs : g.IsRealStable := by
    rw [← shiftPoly_shiftPoly_neg u g]
    exact isRealStable_shiftPoly (-u) (hg₀_eq ▸ hg₀_rs)
  refine ⟨hg_rs, fun v hv => ?_, fun j hjk => ?_⟩
  · have hv' : ∀ i, Function.update (0 : Fin N → ℝ) k (-Δ) i ≤ v i - u i := fun i => by
      have hi := hv i
      by_cases hik : i = k <;> simp [Function.update, u', hik] at hi ⊢ <;> linarith
    have h0 := hg₀_pos (fun i => v i - u i) hv'
    rw [← hg₀_eq, eval_shiftPoly] at h0
    simpa [sub_add_cancel] using h0
  · have hld := lower_shift_barrier_logDeriv_zero hp₀ k hΔ0 hΔ1 hpos₀ hs₀ j hjk
    have hu_eq : (fun i => Function.update (0 : Fin N → ℝ) k (-Δ) i + u i) = u' := by
      ext i; by_cases hik : i = k <;> simp [Function.update, u', hik]; ring
    dsimp only at hld
    rw [← hg₀_eq, pderiv_shiftPoly, pderiv_shiftPoly, eval_shiftPoly, eval_shiftPoly,
      eval_shiftPoly, eval_shiftPoly, hu_eq] at hld
    simpa [zero_add] using hld

end BarrierProof

end Cslib.RealStable
