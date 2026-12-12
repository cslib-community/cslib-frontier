/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Border

import CslibFrontier.Computability.Circuit.Arithmetic.Factorization.BorderAlgebra
import CslibFrontier.Computability.Circuit.Arithmetic.Factorization.ImplicitRootClosure
import CslibFrontier.Computability.Circuit.Arithmetic.Factorization.SymmetricRootFormula
import CslibFrontier.Computability.Circuit.Arithmetic.Gradient
import CslibFrontier.Foundations.Data.MvPolynomial.LowDegreeRoot
import CslibFrontier.Foundations.RingTheory.PowerSeries.BlowupFurstenberg
import CslibFrontier.Foundations.RingTheory.PowerSeries.MultivariateHensel
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic.Ring

/-!
# Border Complexity Closure Under Polynomial Factorization

This module proves Bürgisser's border complexity closure theorem in characteristic zero inside
`namespace Cslib.Circuits.Arithmetic`, following the Furstenberg-diagonal proof architecture of
[BhattacharjeeEtAl2025] (building on [Burgisser2004] and [Furstenberg1967]): if a nonzero
multivariate polynomial $f$ (of arbitrarily high degree) is computed within $s$ arithmetic circuit
nodes over a field $\mathbb{F}$ of characteristic zero and $g \mid f$ has total degree at most $d$,
then $g$ is approximated within $\mathrm{poly}(s, d)$ arithmetic circuit nodes in border complexity
(`ApproximatedWithin`).

### Scope note

`borderFactorCost s d = (s + d + 6) ^ 80` is an original unoptimized explicit polynomial bound
sufficient to establish polynomial closure; internal theorem and page locators in
[Burgisser2004], [BhattacharjeeEtAl2025], and [Furstenberg1967] were not verified against the
primary texts.

## Main definitions

* `Cslib.Circuits.Arithmetic.borderFactorCost`: explicit polynomial node bound
  `(s + d + 6) ^ 80` for border-complexity factorization closure.

## Main results

* `Cslib.Circuits.Arithmetic.approximatedWithin_of_dvd`: border complexity closure under
  polynomial factorization in characteristic zero (`ApproximatedWithin g (borderFactorCost s d)`).

## References

* [P. Bürgisser, *The complexity of factors of multivariate polynomials*][Burgisser2004].
* [S. Bhattacharjee, M. Kumar, S. S. Rai, V. Ramanathan, R. Saptharishi, and S. Saraf,
  *Closure under factorization from a result of Furstenberg*][BhattacharjeeEtAl2025].
* [H. Furstenberg, *Algebraic functions over finite fields*][Furstenberg1967].
-/

public section

namespace Cslib.Circuits.Arithmetic

open Finset MvPolynomial Cslib.RingTheory.PowerSeries Cslib.Circuits
open scoped LaurentSeries

universe u

/-- Explicit polynomial node bound for border complexity closure under polynomial factorization in
characteristic zero. -/
@[expose] def borderFactorCost (s d : ℕ) : ℕ :=
  (s + d + 6) ^ 80

section Helpers

private lemma six_pow_mul_le {R c a k : ℕ} (hR6 : 6 ≤ R) (hc : c ≤ 6 ^ k) :
    c * R ^ a ≤ R ^ (a + k) :=
  (Nat.mul_le_mul_right (R ^ a) (hc.trans (Nat.pow_le_pow_left hR6 k))).trans_eq
    (by rw [← pow_add, add_comm])

private lemma card_mul_pow_add_one_le {R m a : ℕ} (hR6 : 6 ≤ R) (hm : m ≤ R) :
    m * (R ^ a + 1) + 1 ≤ R ^ (a + 2) := by
  have h1 : 1 ≤ R ^ a := Nat.one_le_pow a R (by omega)
  have hmul : m * (R ^ a + 1) ≤ R * (2 * R ^ a) := Nat.mul_le_mul hm (by omega)
  have h2 : R * (2 * R ^ a) = 2 * R ^ (a + 1) := by rw [mul_left_comm, ← pow_succ']
  have h3 : 3 * R ^ (a + 1) ≤ R ^ (a + 2) := six_pow_mul_le (k := 1) hR6 (by norm_num)
  have h4 : 1 ≤ R ^ (a + 1) := Nat.one_le_pow (a + 1) R (by omega)
  omega

private lemma approximates_C_scalar {K σ : Type*} [CommRing K] (c : K) :
    Approximates (MvPolynomial.C (HahnSeries.C c) : MvPolynomial σ K⸨X⸩) (MvPolynomial.C c) := by
  simpa only [MvPolynomial.map_C] using approximates_map_C (MvPolynomial.C c : MvPolynomial σ K)

private lemma shift_last_eq_aeval_map {F E : Type*} [CommRing F] [CommRing E] [Algebra F E]
    {n : ℕ} (α : E) (P : MvPolynomial (Fin (n + 1)) F) :
    MvPolynomial.shift (Fin.lastCases α fun _ : Fin n => (0 : E)) P =
      aeval (Fin.lastCases (X (Fin.last n) + C α) fun k => X k.castSucc)
        (MvPolynomial.map (algebraMap F E) P) := by
  have hhom : (MvPolynomial.shift (Fin.lastCases α fun _ : Fin n => (0 : E)) :
      MvPolynomial (Fin (n + 1)) F →ₐ[F] MvPolynomial (Fin (n + 1)) E).toRingHom =
      (aeval (Fin.lastCases (X (Fin.last n) + C α) fun k => X k.castSucc) :
        MvPolynomial (Fin (n + 1)) E →ₐ[E] _).toRingHom.comp (MvPolynomial.map (algebraMap F E)) :=
    MvPolynomial.ringHom_ext (fun c => by simp [MvPolynomial.shift])
      (fun k => Fin.lastCases (by simp [MvPolynomial.shift])
        (fun i => by simp [MvPolynomial.shift]) k)
  exact RingHom.congr_fun hhom P

private lemma totalDegree_le_map_of_injective {R S : Type*} [CommSemiring R] [CommSemiring S]
    {σ : Type*} {f : R →+* S} (hf : Function.Injective f) (p : MvPolynomial σ R) :
    p.totalDegree ≤ (MvPolynomial.map f p).totalDegree := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun s hs => MvPolynomial.le_totalDegree ?_
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
  exact fun h0 => MvPolynomial.mem_support_iff.mp hs (hf (by simpa using h0))

private theorem exists_active_fin_factor {F : Type*} [Field F] {σ : Type*}
    {f g : MvPolynomial σ F} {s d : ℕ} (hf0 : f ≠ 0) (hd : g.totalDegree ≤ d) (hdvd : g ∣ f)
    (hf : ComputedWithin f s) :
    ∃ (n : ℕ) (x : Fin n → σ) (c : Circuit (arithSignature F) n 1)
      (f_fin g_fin : MvPolynomial (Fin n) F),
      n + c.size ≤ s ∧ c.polynomial 0 = f_fin ∧
      MvPolynomial.rename x f_fin = f ∧ MvPolynomial.rename x g_fin = g ∧
      f_fin ≠ 0 ∧ g_fin ∣ f_fin ∧ g_fin.totalDegree ≤ d := by
  classical
  obtain ⟨n₀, x₀, c₀, hn₀, hcf₀⟩ := hf
  let S_vars : Finset σ := univ.image x₀
  let n : ℕ := #S_vars
  have hn_le : n ≤ n₀ := card_image_le.trans (by simp)
  let eS : Fin n ≃ S_vars := S_vars.equivFin.symm
  let x : Fin n → σ := fun i => (eS i).val
  have hx_inj : Function.Injective x := fun i j hij => eS.injective (Subtype.ext hij)
  let idx : Fin n₀ → Fin n := fun k => eS.symm ⟨x₀ k, mem_image_of_mem x₀ (mem_univ k)⟩
  let c : Circuit (arithSignature F) n 1 := c₀.mapInputs idx
  let f_fin : MvPolynomial (Fin n) F := c.polynomial 0
  have hc_size : n + c.size ≤ s := by rw [Circuit.mapInputs_size]; omega
  have hren_f : MvPolynomial.rename x f_fin = f := by
    rw [show f_fin = MvPolynomial.rename idx (c₀.polynomial 0) from by
        rw [show f_fin = c.polynomial 0 from rfl, Circuit.polynomial, Circuit.eval_mapInputs,
          Circuit.rename_polynomial],
      rename_rename, show x ∘ idx = x₀ from funext fun k => by simp [x, idx], hcf₀]
  have hf_fin0 : f_fin ≠ 0 := fun h0 => hf0 (by rw [← hren_f, h0, map_zero])
  obtain ⟨u, hfu⟩ := hdvd
  have hg0 : g ≠ 0 := fun h0 => hf0 (by rw [hfu, h0, zero_mul])
  have hg_vars : ∀ w ∈ g.vars, w ∈ Set.range x := fun w hw => by
    have hwf : w ∈ f.vars := by
      rw [mem_vars_iff_degreeOf_ne_zero] at hw ⊢
      rw [hfu, degreeOf_mul_eq hg0 (fun h0 => hf0 (by rw [hfu, h0, mul_zero]))]
      omega
    obtain ⟨i, _, hi⟩ := mem_vars_rename x f_fin (hren_f.symm ▸ hwf)
    exact ⟨i, hi⟩
  rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
  · have hg_deg0 : g.totalDegree = 0 := by
      rw [totalDegree_eq_zero_iff]
      intro m hm w
      by_contra hmw
      obtain ⟨i, _⟩ := hg_vars w
        ((MvPolynomial.mem_vars_iff_mem_support w).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hmw⟩)
      exact absurd i.isLt (by omega)
    let g_fin : MvPolynomial (Fin n) F := C (constantCoeff g)
    have hren_g : MvPolynomial.rename x g_fin = g := by
      simpa [g_fin, constantCoeff_eq] using
        (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hg_deg0).symm
    have hdvd_fin : g_fin ∣ f_fin :=
      ((Ne.isUnit fun h0 => hg0 (by
          rw [← hren_g, show g_fin = 0 by simp [g_fin, h0], map_zero])).map
        (C : F →+* MvPolynomial (Fin n) F)).dvd
    exact ⟨n, x, c, f_fin, g_fin, hc_size, rfl, hren_f, hren_g, hf_fin0, hdvd_fin,
      by simp [g_fin]⟩
  · let retract : σ → Fin n := fun w => if hw : w ∈ Set.range x then hw.choose else ⟨0, hn_pos⟩
    have hret_x (i : Fin n) : retract (x i) = i := by
      have hw : x i ∈ Set.range x := ⟨i, rfl⟩
      simp only [retract, dite_eq_left hw]
      exact hx_inj hw.choose_spec
    have hret_f : MvPolynomial.rename retract f = f_fin := by
      rw [← hren_f, rename_rename, show retract ∘ x = id from funext hret_x, rename_id,
        AlgHom.id_apply]
    have hren_g : MvPolynomial.rename x (MvPolynomial.rename retract g) = g := by
      rw [rename_rename]
      have h1 : MvPolynomial.rename (x ∘ retract) g = MvPolynomial.rename id g := by
        conv_lhs => rw [g.as_sum, map_sum]
        conv_rhs => rw [g.as_sum, map_sum]
        refine sum_congr rfl fun e he => ?_
        rw [rename_monomial, rename_monomial]
        congr 2
        exact Finsupp.sum_congr fun v hv => by
          obtain ⟨i, hi⟩ := hg_vars v ((MvPolynomial.mem_vars_iff_mem_support v).mpr ⟨e, he, hv⟩)
          simp only [Function.comp_apply, id_eq, ← hi, hret_x]
      rw [h1, rename_id, AlgHom.id_apply]
    exact ⟨n, x, c, f_fin, MvPolynomial.rename retract g, hc_size, rfl, hren_f, hren_g, hf_fin0,
      hret_f ▸ map_dvd (MvPolynomial.rename retract) ⟨u, hfu⟩,
      (MvPolynomial.totalDegree_rename_le retract g).trans hd⟩

end Helpers

section BorderClosureMain

private theorem computedWithin_preproc_and_deriv {F : Type*} [Field F] {n s : ℕ}
    (a b : Fin n → F) (c : Circuit (arithSignature F) n 1) (hs : n + c.size ≤ s) :
    ComputedWithin (preprocPoly a b (c.polynomial 0)) (26 * s + 3) ∧
    ComputedWithin (MvPolynomial.pderiv (Fin.last n) (preprocPoly a b (c.polynomial 0)))
      (26 * s + 3) := by
  let U := MvPolynomial (Fin (n + 1)) F
  let I : Interpretation (arithSignature F) U := arithInterpretationWith F MvPolynomial.C
  let aff (i : Fin n) : (Fin (n + 1) → U) → U :=
    fun z => z i.castSucc + MvPolynomial.C (a i) * z (Fin.last n) + MvPolynomial.C (b i)
  have haff (i : Fin n) : Synthesis I (inputs (n + 1)) {aff i} 5 := by
    have hmul := Synthesis.combine (result := fun z => MvPolynomial.C (a i) * z (Fin.last n))
      (Synthesis.arith_const (R := U) (constant := MvPolynomial.C) (s := inputs (n + 1)) (a i))
      (Synthesis.of_mem (Set.mem_range_self (Fin.last n)))
      (Synthesis.arith_mul (Set.mem_insert _ _)
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have hadd1 := Synthesis.combine
      (result := fun z => z i.castSucc + MvPolynomial.C (a i) * z (Fin.last n))
      (Synthesis.of_mem (Set.mem_range_self i.castSucc)) hmul
      (Synthesis.arith_add (Set.mem_insert _ _)
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    exact (Synthesis.combine (result := aff i) hadd1
      (Synthesis.arith_const (R := U) (constant := MvPolynomial.C) (s := inputs (n + 1)) (b i))
      (Synthesis.arith_add (Set.mem_insert _ _)
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)))).mono le_rfl le_rfl (by omega)
  obtain ⟨d_pre, hd_comp, hd_size⟩ :=
    (Synthesis.family aff (fun _ => 5) haff).exists_circuit_outputs
  let c_Pf : Circuit (arithSignature F) (n + 1) 1 := c.comp d_pre
  have hcPf_poly : c_Pf.polynomial 0 = preprocPoly a b (c.polynomial 0) := by
    rw [Circuit.polynomial, Circuit.eval_comp, hd_comp, ← Circuit.aeval_polynomial_mvPolynomial]
    rfl
  have hcPf_size : c_Pf.size ≤ 5 * s := by
    rw [Circuit.size_comp]
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hd_size
    omega
  obtain ⟨c_grad, hcg_size, -, hcg0, hcg_der⟩ := c_Pf.exists_gradient 0
  refine ⟨⟨n + 1, id, ⟨c_grad.program, fun _ => c_grad.outputs 0⟩,
      by change n + 1 + c_grad.size ≤ 26 * s + 3; omega, ?_⟩,
    ⟨n + 1, id, ⟨c_grad.program, fun _ => c_grad.outputs (Fin.last n).succ⟩,
      by change n + 1 + c_grad.size ≤ 26 * s + 3; omega, ?_⟩⟩
  · rw [rename_id, AlgHom.id_apply]
    exact hcg0.trans hcPf_poly
  · rw [rename_id, AlgHom.id_apply]
    exact (hcg_der (Fin.last n)).trans (by rw [hcPf_poly])

private theorem evalLaurentLastTwo_blow_eq_affine {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n : ℕ} (α α_i β_j : E) (P : MvPolynomial (Fin (n + 1)) F) :
    evalLaurentLastTwo α_i β_j
      (blowPoly (MvPolynomial.shift (Fin.lastCases α fun _ : Fin n => (0 : E)) P)) =
    aeval (Fin.lastCases (MvPolynomial.C (HahnSeries.single 1 β_j + HahnSeries.C α))
        fun k : Fin n => MvPolynomial.C (HahnSeries.single 2 (α_i * β_j)) * X k)
      (MvPolynomial.map ((HahnSeries.C : E →+* E⸨X⸩).comp (algebraMap F E)) P) := by
  let Φ₁ : MvPolynomial (Fin (n + 1)) F →+* MvPolynomial (Fin n) E⸨X⸩ :=
    (evalLaurentLastTwo α_i β_j).comp
      ((blowPoly : MvPolynomial (Fin (n + 1)) E →ₐ[E] _).toRingHom.comp
        (MvPolynomial.shift (Fin.lastCases α fun _ : Fin n => (0 : E))).toRingHom)
  let Φ₂ : MvPolynomial (Fin (n + 1)) F →+* MvPolynomial (Fin n) E⸨X⸩ :=
    (aeval (Fin.lastCases (MvPolynomial.C (HahnSeries.single 1 β_j + HahnSeries.C α))
        fun k : Fin n => MvPolynomial.C (HahnSeries.single 2 (α_i * β_j)) * X k) :
      MvPolynomial (Fin (n + 1)) E⸨X⸩ →ₐ[E⸨X⸩] _).toRingHom.comp
        (MvPolynomial.map ((HahnSeries.C : E →+* E⸨X⸩).comp (algebraMap F E)))
  have hhom : Φ₁ = Φ₂ := MvPolynomial.ringHom_ext
    (fun c => by simp [Φ₁, Φ₂, MvPolynomial.shift])
    (fun k => Fin.lastCases
      (by simp [Φ₁, Φ₂, MvPolynomial.shift])
      (fun i => by
        simp only [Φ₁, Φ₂, RingHom.coe_comp, AlgHom.toRingHom_eq_coe, Function.comp_apply,
          RingHom.coe_coe, MvPolynomial.shift_X, Fin.lastCases_castSucc, map_zero, add_zero,
          blowPoly_X_castSucc, map_mul, evalLaurentLastTwo_X_castSucc_castSucc,
          evalLaurentLastTwo_X_castSucc_last, evalLaurentLastTwo_X_last, MvPolynomial.map_X,
          aeval_X]
        rw [mul_assoc, ← MvPolynomial.C_mul, HahnSeries.single_mul_single, mul_comm (X i)]
        rfl) k)
  simpa only [Φ₁, Φ₂, RingHom.coe_comp, AlgHom.toRingHom_eq_coe, Function.comp_apply,
    RingHom.coe_coe] using RingHom.congr_fun hhom P

private theorem computedWithin_eval_blow_DN {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n s e : ℕ} {P_f : MvPolynomial (Fin (n + 1)) F}
    (hPf_cw : ComputedWithin P_f (26 * s + 3))
    (hdPf_cw : ComputedWithin (MvPolynomial.pderiv (Fin.last n) P_f) (26 * s + 3))
    {α : E} {D_poly N_poly : MvPolynomial (Fin (n + 2)) E}
    (hD_poly : blowPoly (MvPolynomial.shift (Fin.lastCases α fun _ : Fin n => (0 : E)) P_f) =
      MvPolynomial.X (Fin.last (n + 1)) ^ e * D_poly)
    (hN_poly : MvPolynomial.X (Fin.last (n + 1)) ^ 2 *
        blowPoly (MvPolynomial.pderiv (Fin.last n)
          (MvPolynomial.shift (Fin.lastCases α fun _ : Fin n => (0 : E)) P_f)) =
      MvPolynomial.X (Fin.last (n + 1)) ^ e * N_poly)
    (α_i β_j : E) (hβ : β_j ≠ 0) :
    ComputedWithin (evalLaurentLastTwo α_i β_j D_poly) (130 * s + 17) ∧
    ComputedWithin (evalLaurentLastTwo α_i β_j N_poly) (130 * s + 19) := by
  have heval_aff (P : MvPolynomial (Fin (n + 1)) F) (hP : ComputedWithin P (26 * s + 3)) :
      ComputedWithin
        (evalLaurentLastTwo α_i β_j
          (blowPoly (MvPolynomial.shift (Fin.lastCases α fun _ : Fin n => (0 : E)) P)))
        (130 * s + 15) := by
    rw [evalLaurentLastTwo_blow_eq_affine]
    refine (ComputedWithin.of_isAffineProjection (hP.map _) ⟨_, fun k => ?_, rfl⟩).mono (by omega)
    exact Fin.lastCases (Or.inl ⟨HahnSeries.single 1 β_j + HahnSeries.C α, Fin.lastCases_last⟩)
      (fun i => Or.inr ⟨i, HahnSeries.single 2 (α_i * β_j), 0, by simp⟩) k
  have hy_eval (m : ℕ) : evalLaurentLastTwo α_i β_j
      (X (Fin.last (n + 1)) ^ m : MvPolynomial (Fin (n + 2)) E) =
      MvPolynomial.C (HahnSeries.single (m : ℤ) (β_j ^ m)) := by
    rw [map_pow, evalLaurentLastTwo_X_last, ← C_pow]
    congr 1
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ, ih, HahnSeries.single_mul_single]
      exact congrArg (fun t => HahnSeries.single t _) (by push_cast; ring)
  have hinv_e : HahnSeries.single (-(e : ℤ)) ((β_j ^ e)⁻¹) *
      HahnSeries.single (e : ℤ) (β_j ^ e) = 1 := by
    rw [HahnSeries.single_mul_single, neg_add_cancel, inv_mul_cancel₀ (pow_ne_zero e hβ)]
    rfl
  have hD_eq : evalLaurentLastTwo α_i β_j D_poly =
      MvPolynomial.C (HahnSeries.single (-(e : ℤ)) ((β_j ^ e)⁻¹)) *
        evalLaurentLastTwo α_i β_j
          (blowPoly (MvPolynomial.shift (Fin.lastCases α fun _ : Fin n => (0 : E)) P_f)) := by
    rw [hD_poly, map_mul, hy_eval e, ← mul_assoc, ← map_mul, hinv_e, map_one, one_mul]
  have hN_eq : evalLaurentLastTwo α_i β_j N_poly =
      MvPolynomial.C (HahnSeries.single (2 - (e : ℤ)) (β_j ^ 2 * (β_j ^ e)⁻¹)) *
        evalLaurentLastTwo α_i β_j
          (blowPoly (MvPolynomial.shift (Fin.lastCases α fun _ : Fin n => (0 : E))
            (MvPolynomial.pderiv (Fin.last n) P_f))) := by
    have h1 := congrArg (evalLaurentLastTwo α_i β_j) hN_poly
    rw [map_mul, map_mul, hy_eval 2, hy_eval e, MvPolynomial.pderiv_shift] at h1
    have h2 := congrArg (MvPolynomial.C (HahnSeries.single (-(e : ℤ)) ((β_j ^ e)⁻¹)) * ·) h1
    rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, hinv_e, map_one, one_mul,
      HahnSeries.single_mul_single] at h2
    rw [← h2, show (2 - (e : ℤ)) = -(e : ℤ) + ((2 : ℕ) : ℤ) by push_cast; ring,
      mul_comm (β_j ^ 2)]
  exact ⟨hD_eq ▸ ((computedWithin_C _).mul (heval_aff P_f hPf_cw)).mono (by omega),
    hN_eq ▸ ((computedWithin_C _).mul
      (heval_aff (MvPolynomial.pderiv (Fin.last n) P_f) hdPf_cw)).mono (by omega)⟩

private lemma border_hterm_arith {s R : ℕ} (hsR : s ≤ R) (hR6 : 6 ≤ R) :
    1 + (1 + (130 * s + 19) + 1 + (2 * R * (2 * R * (130 * R + 1) + 2) + 1) + 1) + 1 ≤
      800 * R ^ 3 := by
  have hR2 : 6 * R ≤ R ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right R hR6
  have hR3 : 6 * R ^ 2 ≤ R ^ 3 := (Nat.mul_le_mul_right (R ^ 2) hR6).trans_eq (pow_succ' R 2).symm
  nlinarith

private theorem border_approx_hensel_root {F E : Type*} [Field F] [CharZero F]
    [Field E] [Algebra F E] {n s d e : ℕ} (he1 : 1 ≤ e)
    {P_f P_h P_q : MvPolynomial (Fin (n + 1)) F}
    (hfac : P_f = P_h ^ e * P_q)
    (hsep : (specZeroPoly P_h).Separable)
    (hcop : IsCoprime (specZeroPoly P_h) (specZeroPoly P_q))
    (hPf_cw : ComputedWithin P_f (26 * s + 3))
    (hdPf_cw : ComputedWithin (MvPolynomial.pderiv (Fin.last n) P_f) (26 * s + 3))
    {α : E} (hroot : ((specZeroPoly P_h).map (algebraMap F E)).eval α = 0) :
    ∃ Q_E : MvPolynomial (Fin n) E⸨X⸩,
      Approximates Q_E (MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_h α)) ∧
      ComputedWithin Q_E ((s + d + 6) ^ 11) := by
  have _ : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  obtain ⟨Q_ps, hψ0, _, hfac_ps⟩ := mvPoly_taylor_factor_pow hfac hsep hcop hroot
  set ψ : MvPowerSeries (Fin n) E := mvHenselRoot P_h α - MvPowerSeries.C α
  obtain ⟨D_poly, N_poly, hD_poly, hN_poly, hH_extract⟩ :=
    blowup_furstenberg_extract (Nat.cast_ne_zero.mpr (by omega) : (e : E) ≠ 0)
      (P_sh := MvPolynomial.shift (Fin.lastCases α fun _ : Fin n => (0 : E)) P_f) hψ0 hfac_ps.1
      (by simpa [ψ, shift_last_eq_aeval_map] using hfac_ps.2)
  have hDN_cw (α_i β_j : E) (hβ : β_j ≠ 0) :
      ComputedWithin (evalLaurentLastTwo α_i β_j D_poly) (130 * s + 17) ∧
      ComputedWithin (evalLaurentLastTwo α_i β_j N_poly) (130 * s + 19) :=
    computedWithin_eval_blow_DN hPf_cw hdPf_cw hD_poly hN_poly α_i β_j hβ
  set γ : E := MvPowerSeries.constantCoeff Q_ps
  set R_poly : MvPolynomial (Fin (n + 2)) E := 1 - MvPolynomial.C γ⁻¹ * D_poly
  let nodes₁ (r : ℕ) : Fin (r + 1) ↪ E :=
    ⟨fun i => (i.val : E), fun i j h => Fin.ext (Nat.cast_injective h)⟩
  let nodes₂ (r : ℕ) : Fin (r + 1) ↪ E :=
    ⟨fun j => (j.val + 1 : E), fun i j h => Fin.ext (Nat.cast_injective (add_right_cancel h))⟩
  let H_poly (r : ℕ) : MvPolynomial (Fin (n + 2)) E :=
    MvPolynomial.C ((e : E) * γ)⁻¹ * N_poly * ∑ k ∈ range (2 * r + 1), R_poly ^ k
  let Q_r (r : ℕ) : MvPolynomial (Fin n) E⸨X⸩ :=
    ∑ ij : Fin (r + 1) × Fin (r + 1),
      MvPolynomial.C (HahnSeries.single (-(2 * r : ℤ))
        (borderInterpWeight (nodes₁ r) ij.1 * borderInterpWeight (nodes₂ r) ij.2)) *
      evalLaurentLastTwo (nodes₁ r ij.1) (nodes₂ r ij.2) (H_poly r)
  let Q_E : MvPolynomial (Fin n) E⸨X⸩ := MvPolynomial.C (HahnSeries.C α) + ∑ r ∈ Icc 1 d, Q_r r
  have hQ_E_approx : Approximates Q_E (MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_h α)) := by
    have hsum_target : MvPolynomial.C α + ∑ r ∈ Icc 1 d, bivarLastCoeff r r (H_poly r) =
        MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_h α) := by
      ext u
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C, MvPolynomial.coeff_sum,
        MvPowerSeries.coeff_truncTotal_eq_ite]
      by_cases hu0 : u = 0
      · subst hu0
        have h0 : ∑ r ∈ Icc 1 d, (bivarLastCoeff r r (H_poly r)).coeff 0 = 0 :=
          sum_eq_zero fun r hr => by
            have hr1 : 1 ≤ r := (mem_Icc.mp hr).1
            rw [hH_extract r 0, map_zero, ite_eq_right (by omega)]
        rw [ite_eq_left rfl, h0, add_zero, ite_eq_left (by simp)]
        have hψ0' : MvPowerSeries.coeff 0 (mvHenselRoot P_h α - MvPowerSeries.C α) = 0 := hψ0
        rw [map_sub, MvPowerSeries.coeff_zero_C] at hψ0'
        exact (sub_eq_zero.mp hψ0').symm
      · rw [ite_eq_right (Ne.symm hu0), zero_add]
        have hdeg_pos : 1 ≤ u.degree := Nat.pos_of_ne_zero fun h0 => hu0 <|
          Finsupp.support_eq_empty.mp <| Finset.eq_empty_of_forall_notMem fun i hi =>
            Finsupp.mem_support_iff.mp hi (Finset.sum_eq_zero_iff.mp h0 i hi)
        by_cases hud : u.degree ≤ d
        · rw [ite_eq_left (Nat.lt_succ_of_le hud), Finset.sum_eq_single u.degree]
          · rw [hH_extract u.degree u, ite_eq_left rfl,
              show ψ = mvHenselRoot P_h α - MvPowerSeries.C α from rfl, map_sub,
              MvPowerSeries.coeff_C, ite_eq_right hu0, sub_zero]
          · intro r _ hru
            rw [hH_extract r u, ite_eq_right (Ne.symm hru)]
          · exact fun hnot => False.elim (hnot (mem_Icc.mpr ⟨hdeg_pos, hud⟩))
        · rw [ite_eq_right (by omega)]
          exact sum_eq_zero fun r hr => by
            have := (mem_Icc.mp hr).2
            rw [hH_extract r u, ite_eq_right (by omega)]
    rw [← hsum_target]
    exact (approximates_C_scalar α).add (Approximates.sum (Icc 1 d) fun r _ =>
      approximates_bivarBorderInterp (nodes₁ r) (nodes₂ r) (H_poly r))
  have hQ_E_cw : ComputedWithin Q_E ((s + d + 6) ^ 11) := by
    set R := s + d + 6
    have hR6 : 6 ≤ R := by omega
    have hQr_cw : ∀ r ∈ Icc 1 d, ComputedWithin (Q_r r) (R ^ 9) := fun r hr => by
      have hrd : r ≤ d := (mem_Icc.mp hr).2
      have hterm (ij : Fin (r + 1) × Fin (r + 1)) :
          ComputedWithin
            (MvPolynomial.C (HahnSeries.single (-(2 * r : ℤ))
                (borderInterpWeight (nodes₁ r) ij.1 * borderInterpWeight (nodes₂ r) ij.2)) *
              evalLaurentLastTwo (nodes₁ r ij.1) (nodes₂ r ij.2) (H_poly r)) (800 * R ^ 3) := by
        have hβ : nodes₂ r ij.2 ≠ 0 := by
          change ((ij.2.val : E) + 1) ≠ 0
          rw [← Nat.cast_succ]
          exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        obtain ⟨hD, hN⟩ := hDN_cw (nodes₁ r ij.1) (nodes₂ r ij.2) hβ
        have hR_ev : ComputedWithin (evalLaurentLastTwo (nodes₁ r ij.1) (nodes₂ r ij.2) R_poly)
            (130 * R) := by
          have hR_eq : evalLaurentLastTwo (nodes₁ r ij.1) (nodes₂ r ij.2) R_poly =
              MvPolynomial.C 1 + MvPolynomial.C (HahnSeries.C (-γ⁻¹)) *
                evalLaurentLastTwo (nodes₁ r ij.1) (nodes₂ r ij.2) D_poly := by
            dsimp only [R_poly]
            rw [map_sub, map_one, map_mul, evalLaurentLastTwo_C, map_one, map_neg, map_neg]
            ring
          rw [hR_eq]
          exact ((computedWithin_C _).add ((computedWithin_C _).mul hD)).mono (by omega)
        have hsum_ev : ComputedWithin
            (∑ k ∈ range (2 * r + 1),
              evalLaurentLastTwo (nodes₁ r ij.1) (nodes₂ r ij.2) R_poly ^ k)
            (2 * R * (2 * R * (130 * R + 1) + 2) + 1) := by
          refine (ComputedWithin.sum (range (2 * r + 1)) fun k hk => ?_).mono (by
            rw [card_range]
            exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega : 2 * r + 1 ≤ 2 * R)) 1)
          have hprod := ComputedWithin.prod (range k) (f := fun _ =>
            evalLaurentLastTwo (nodes₁ r ij.1) (nodes₂ r ij.2) R_poly) (fun _ _ => hR_ev)
          rw [prod_const, card_range] at hprod
          exact hprod.mono (Nat.add_le_add_right
            (Nat.mul_le_mul_right _ (by have := mem_range.mp hk; omega : k ≤ 2 * R)) 1)
        have hH_eq : evalLaurentLastTwo (nodes₁ r ij.1) (nodes₂ r ij.2) (H_poly r) =
            MvPolynomial.C (HahnSeries.C ((e : E) * γ)⁻¹) *
              evalLaurentLastTwo (nodes₁ r ij.1) (nodes₂ r ij.2) N_poly *
              ∑ k ∈ range (2 * r + 1),
                evalLaurentLastTwo (nodes₁ r ij.1) (nodes₂ r ij.2) R_poly ^ k := by
          dsimp only [H_poly]
          rw [map_mul, map_mul, map_sum, evalLaurentLastTwo_C]
          congr 1
          exact sum_congr rfl fun k _ => map_pow _ _ _
        rw [hH_eq]
        exact ((computedWithin_C _).mul (((computedWithin_C _).mul hN).mul hsum_ev)).mono
          (border_hterm_arith (by omega) hR6)
      refine (ComputedWithin.sum univ fun ij _ => hterm ij).mono ?_
      simp only [card_univ, Fintype.card_prod, Fintype.card_fin]
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul (by omega : r + 1 ≤ R) (by omega : r + 1 ≤ R))
        (show 800 * R ^ 3 + 1 ≤ 801 * R ^ 3 by have := Nat.one_le_pow 3 R (by omega); omega)
      have h802 : 802 * R ^ 5 ≤ R ^ 9 := six_pow_mul_le (k := 4) hR6 (by norm_num)
      have hR5 : (R * R) * (801 * R ^ 3) = 801 * R ^ 5 := by rw [← sq, mul_left_comm, ← pow_add]
      have h1_5 : 1 ≤ R ^ 5 := Nat.one_le_pow 5 R (by omega)
      omega
    refine ((computedWithin_C _).add (ComputedWithin.sum (Icc 1 d) hQr_cw)).mono ?_
    have hcard : #(Icc 1 d) ≤ R := by simp; omega
    have hmul := Nat.mul_le_mul hcard (show R ^ 9 + 1 ≤ 2 * R ^ 9 by
      have := Nat.one_le_pow 9 R (by omega)
      omega)
    have h3 : 3 * R ^ 10 ≤ R ^ 11 := six_pow_mul_le (k := 1) hR6 (by norm_num)
    have h1_10 : 3 ≤ R ^ 10 := (by omega : 3 ≤ 6).trans
      (hR6.trans (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ R) (by omega : 1 ≤ 10)))
    have hR10 : R * (2 * R ^ 9) = 2 * R ^ 10 := by rw [mul_left_comm, ← pow_succ']
    omega
  exact ⟨Q_E, hQ_E_approx, hQ_E_cw⟩

private lemma list_map_prod_eq_fin_prod {α M : Type*} [CommMonoid M] (l : List α) (f : α → M) :
    (l.map f).prod = ∏ i : Fin l.length, f (l.get i) := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.map_cons, List.prod_cons, ih]
    exact (Fin.prod_univ_succ fun i : Fin (tl.length + 1) => f ((a :: tl).get i)).symm

private theorem exists_fin_roots_of_monic_map {F L : Type*} [Field F] [Field L]
    [IsAlgClosed L] [Algebra F L] {μ : Polynomial F} (hμ_mon : μ.Monic) :
    ∃ β : Fin μ.natDegree → L,
      μ.map (algebraMap F L) =
        ∏ i : Fin μ.natDegree, ((Polynomial.X : Polynomial L) - Polynomial.C (β i)) := by
  have hsplit : Polynomial.Splits (μ.map (algebraMap F L)) := IsAlgClosed.splits _
  let rootsList := (μ.map (algebraMap F L)).roots.toList
  have hlen : rootsList.length = μ.natDegree := by
    rw [Multiset.length_toList, ← Polynomial.Splits.natDegree_eq_card_roots hsplit,
      Polynomial.natDegree_map_eq_of_injective (algebraMap F L).injective]
  refine ⟨fun i => rootsList.get (Fin.cast hlen.symm i), ?_⟩
  rw [Polynomial.Splits.eq_prod_roots_of_monic hsplit (hμ_mon.map _),
    show (μ.map (algebraMap F L)).roots = ↑rootsList from (Multiset.coe_toList _).symm,
    Multiset.map_coe, Multiset.prod_coe, list_map_prod_eq_fin_prod]
  exact Finset.prod_equiv (finCongr hlen) (fun _ => by simp) fun _ _ => rfl

private lemma adjoinRoot_eval_specZeroPoly_eq_zero {F : Type*} [Field F] {n : ℕ}
    {P_h : MvPolynomial (Fin (n + 1)) F} {μ : Polynomial F} [Fact (Irreducible μ)]
    (hμ_dvd : μ ∣ specZeroPoly P_h) :
    ((specZeroPoly P_h).map (algebraMap F (AdjoinRoot μ))).eval (AdjoinRoot.root μ) = 0 := by
  obtain ⟨v, hv⟩ := hμ_dvd
  rw [hv, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.eval_map, ← Polynomial.aeval_def,
    AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]

private theorem mvHenselRoot_map_algHom {F E L : Type*} [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra F L] {n : ℕ} {P_h : MvPolynomial (Fin (n + 1)) F}
    (hsep : (specZeroPoly P_h).Separable) {α : E} {β : L} (lift : E →ₐ[F] L)
    (hlift_α : lift α = β)
    (hroot_α : ((specZeroPoly P_h).map (algebraMap F E)).eval α = 0) :
    (mvHenselRoot P_h α).map lift.toRingHom = mvHenselRoot P_h β := by
  have hroot_β : ((specZeroPoly P_h).map (algebraMap F L)).eval β = 0 := by
    have h1 := congrArg lift hroot_α
    rw [map_zero, Polynomial.eval_map] at h1
    change lift.toRingHom _ = 0 at h1
    rw [Polynomial.hom_eval₂] at h1
    simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_algebraMap, hlift_α,
      ← Polynomial.eval_map] using h1
  have hderiv_α : ((specZeroPoly P_h).map (algebraMap F E)).derivative.eval α ≠ 0 := by
    rw [Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact (Polynomial.aeval_ne_zero_of_isCoprime hsep α).resolve_left
      (not_not.mpr (by rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact hroot_α))
  have hderiv_β : ((specZeroPoly P_h).map (algebraMap F L)).derivative.eval β ≠ 0 := by
    rw [Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact (Polynomial.aeval_ne_zero_of_isCoprime hsep β).resolve_left
      (not_not.mpr (by rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact hroot_β))
  obtain ⟨hα0, hα_root'⟩ := mvHenselRoot_spec P_h hroot_α hderiv_α
  refine mvHenselRoot_unique P_h hroot_β hderiv_β
      (by rw [MvPowerSeries.constantCoeff_map, hα0]; exact hlift_α) ?_
  have hmap_ev : (mvPolyToPowerSeriesPoly (L := L) P_h).eval
      ((mvHenselRoot P_h α).map lift.toRingHom) =
      ((mvPolyToPowerSeriesPoly (L := E) P_h).eval (mvHenselRoot P_h α)).map lift.toRingHom := by
    rw [eval_mvPolyToPowerSeriesPoly_eq_aeval, eval_mvPolyToPowerSeriesPoly_eq_aeval]
    have hhom : (MvPowerSeries.map lift.toRingHom).comp
        ((aeval (Fin.lastCases (mvHenselRoot P_h α) MvPowerSeries.X) :
          MvPolynomial (Fin (n + 1)) E →ₐ[E] _).toRingHom.comp
            (MvPolynomial.map (algebraMap F E))) =
        (aeval (Fin.lastCases ((mvHenselRoot P_h α).map lift.toRingHom) MvPowerSeries.X) :
          MvPolynomial (Fin (n + 1)) L →ₐ[L] _).toRingHom.comp
            (MvPolynomial.map (algebraMap F L)) :=
      MvPolynomial.ringHom_ext
        (fun c => by simp [MvPowerSeries.algebraMap_apply, MvPowerSeries.map_C])
        (fun k => Fin.lastCases (by simp) (fun j => by simp [MvPowerSeries.map_X]) k)
    exact (RingHom.congr_fun hhom P_h).symm
  rw [hmap_ev, hα_root', map_zero]

private theorem aw_prod_truncTotal_mvHenselRoot {F L : Type u} [Field F] [CharZero F]
    [Field L] [Algebra F L] {n d : ℕ}
    {P_h : MvPolynomial (Fin (n + 1)) F} (hsep : (specZeroPoly P_h).Separable)
    {μ : Polynomial F} (hμ_mon : μ.Monic) (hμ_irr : Irreducible μ)
    (hμ_dvd : μ ∣ specZeroPoly P_h)
    (β : Fin μ.natDegree → L)
    (hμ_split : μ.map (algebraMap F L) =
      ∏ i : Fin μ.natDegree, ((Polynomial.X : Polynomial L) - Polynomial.C (β i))) :
    haveI : Fact (Irreducible μ) := ⟨hμ_irr⟩
    let E := AdjoinRoot μ
    let d_u := μ.natDegree
    let B : Module.Basis (Fin d_u) F E :=
      (AdjoinRoot.powerBasis' hμ_mon).basis.reindex (finCongr (AdjoinRoot.powerBasis'_dim hμ_mon))
    let P_E : MvPolynomial (Fin n) E :=
      MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_h (AdjoinRoot.root μ))
    let g_P (s_idx : Fin (d_u + 1)) : MvPolynomial (Fin n) F :=
      if hs : s_idx.val < d_u then MvPolynomial.mapLinear (B.coord ⟨s_idx.val, hs⟩) P_E else 0
    let a_P (r_idx : Fin (d_u + 1)) : MvPolynomial (Fin n) F := MvPolynomial.C (μ.coeff r_idx.val)
    let h_P (s_idx : Fin (d_u + 1)) : MvPolynomial (Fin n) F :=
      MvPolynomial.C (if s_idx.val = 0 then (1 : F) else 0)
    let hchar_aw : CharZeroOrGt F (max (d_u ^ 2) (d_u ^ 2 * d_u + d_u)) :=
      CharZeroOrGt.of_charZero F _
    MvPolynomial.map (algebraMap F L)
      (aeval (awInputs a_P g_P h_P) (awUniversalFormula d_u d_u hchar_aw d_u).polynomial) =
      ∏ i : Fin d_u, MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_h (β i)) := by
  classical
  have _ : Fact (Irreducible μ) := ⟨hμ_irr⟩
  intro E d_u B P_E g_P a_P h_P hchar_aw
  let α : E := AdjoinRoot.root μ
  have hroot_h := adjoinRoot_eval_specZeroPoly_eq_zero hμ_dvd
  let ι : F →+* L := algebraMap F L
  let φ : MvPolynomial (Fin ((d_u + 1) + (d_u + 1) + (d_u + 1))) F →ₐ[F]
      MvPolynomial (Fin n) L :=
    (MvPolynomial.mapAlgHom (Algebra.ofId F L)).comp (aeval (awInputs a_P g_P h_P))
  change φ (awUniversalFormula d_u d_u hchar_aw d_u).polynomial = _
  rw [polynomial_awUniversalFormula]
  have hfact : (d_u.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d_u)
  have hα_root (i : Fin d_u) : Polynomial.aeval (β i) μ = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hμ_split, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (mem_univ i) (by simp)
  have ha_cond : ∀ r ≤ d_u,
      φ (if hr : r < d_u + 1 then
          X ((Fin.castAdd (d_u + 1) ⟨r, hr⟩).castAdd (d_u + 1)) else 0) =
        (Polynomial.C (φ (if h : d_u < d_u + 1 then
          X ((Fin.castAdd (d_u + 1) ⟨d_u, h⟩).castAdd (d_u + 1)) else 0)) *
          ∏ i : Fin d_u, (Polynomial.X - Polynomial.C (MvPolynomial.C (β i)))).coeff r := by
    intro r hr
    rw [dite_eq_left (Nat.lt_succ_of_le hr), dite_eq_left (Nat.lt_succ_self d_u)]
    have hval (j : Fin (d_u + 1)) :
        φ (X ((Fin.castAdd (d_u + 1) j).castAdd (d_u + 1))) =
          MvPolynomial.C (ι (μ.coeff j.val)) := by simp [φ, a_P, ι]
    rw [hval ⟨r, Nat.lt_succ_of_le hr⟩, hval ⟨d_u, Nat.lt_succ_self d_u⟩, hμ_mon.coeff_natDegree,
      map_one, map_one, map_one, one_mul,
      show (∏ i : Fin d_u, (Polynomial.X - Polynomial.C (MvPolynomial.C (β i)) :
        Polynomial (MvPolynomial (Fin n) L))) = Polynomial.map MvPolynomial.C (μ.map ι) by
          rw [hμ_split, Polynomial.map_prod]
          exact prod_congr rfl fun i _ => by simp,
      Polynomial.coeff_map, Polynomial.coeff_map]
  have hu_cond (i : Fin d_u) :
      (∑ s_idx ∈ range (d_u + 1),
        φ (if hs : s_idx < d_u + 1 then
          X (Fin.natAdd ((d_u + 1) + (d_u + 1)) ⟨s_idx, hs⟩) else 0) *
          MvPolynomial.C (β i) ^ s_idx) * 1 = 1 := by
    rw [mul_one, Finset.sum_eq_single 0]
    · rw [dite_eq_left (Nat.succ_pos d_u)]
      simp only [φ, AlgHom.comp_apply, aeval_X, awInputs_right, h_P, ↓reduceIte, map_one,
        pow_zero, mul_one]
    · intro s_idx hs_mem hs0
      rw [dite_eq_left (mem_range.mp hs_mem),
        show φ (X (Fin.natAdd ((d_u + 1) + (d_u + 1)) ⟨s_idx, mem_range.mp hs_mem⟩)) =
          MvPolynomial.map ι (h_P ⟨s_idx, mem_range.mp hs_mem⟩) by
            simp only [φ, AlgHom.comp_apply, aeval_X, awInputs_right,
              MvPolynomial.mapAlgHom_apply, ι]; rfl]
      simp [h_P, hs0]
    · exact fun h0 => False.elim (h0 (mem_range.mpr (Nat.succ_pos _)))
  have haw := (coeff_awPhiPoly_map F φ hfact
    (g := fun s_idx => if hs : s_idx < d_u + 1 then
      X ((Fin.natAdd (d_u + 1) ⟨s_idx, hs⟩).castAdd (d_u + 1)) else 0)
    (fun i => MvPolynomial.C (β i)) (fun _ => 1) ha_cond hu_cond).2 d_u
  have hden1 :
      φ (if h : d_u < d_u + 1 then
          X ((Fin.castAdd (d_u + 1) ⟨d_u, h⟩).castAdd (d_u + 1)) else 0) ^ (d_u * d_u) *
        ∏ i : Fin d_u, ∑ s_idx ∈ range (d_u + 1),
          φ (if hs : s_idx < d_u + 1 then
            X (Fin.natAdd ((d_u + 1) + (d_u + 1)) ⟨s_idx, hs⟩) else 0) *
            MvPolynomial.C (β i) ^ s_idx = 1 := by
    rw [show φ (if h : d_u < d_u + 1 then
        X ((Fin.castAdd (d_u + 1) ⟨d_u, h⟩).castAdd (d_u + 1)) else 0) = 1 by
      rw [dite_eq_left (Nat.lt_succ_self d_u)]
      simp only [φ, AlgHom.comp_apply, aeval_X, awInputs_left_left,
        MvPolynomial.mapAlgHom_apply, a_P]
      rw [show μ.coeff d_u = 1 from hμ_mon.coeff_natDegree, map_one, map_one], one_pow, one_mul]
    exact prod_eq_one fun i _ => by simpa using hu_cond i
  have hval_i (i : Fin d_u) :
      (∑ s_idx ∈ range (d_u + 1),
        φ (if hs : s_idx < d_u + 1 then
          X ((Fin.natAdd (d_u + 1) ⟨s_idx, hs⟩).castAdd (d_u + 1)) else 0) *
          MvPolynomial.C (β i) ^ s_idx) * 1 =
      MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_h (β i)) := by
    rw [mul_one]
    let lift_i : E →ₐ[F] L := AdjoinRoot.liftAlgHom μ (Algebra.ofId F L) (β i)
      (by simpa [Polynomial.aeval_def] using hα_root i)
    have hlift_α : lift_i α = β i :=
      AdjoinRoot.liftAlgHom_root (p := μ) (Algebra.ofId F L) (β i) _
    rw [← mvHenselRoot_map_algHom hsep lift_i hlift_α hroot_h,
      show MvPowerSeries.truncTotal (d + 1)
          (MvPowerSeries.map lift_i.toRingHom (mvHenselRoot P_h α)) =
        MvPolynomial.map lift_i.toRingHom P_E by
          ext u
          rw [MvPowerSeries.coeff_truncTotal_eq_ite, MvPolynomial.coeff_map,
            MvPowerSeries.coeff_truncTotal_eq_ite, MvPowerSeries.coeff_map]
          split_ifs <;> simp [α]]
    ext u
    rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_map, Finset.sum_range_succ,
      dite_eq_left (Nat.lt_succ_self d_u)]
    have hlast : ((φ (X ((Fin.natAdd (d_u + 1) ⟨d_u, Nat.lt_succ_self d_u⟩).castAdd (d_u + 1))) *
        MvPolynomial.C (β i) ^ d_u)).coeff u = 0 := by
      have h0 : φ (X ((Fin.natAdd (d_u + 1)
          ⟨d_u, Nat.lt_succ_self d_u⟩).castAdd (d_u + 1))) = 0 := by
        simp only [φ, AlgHom.comp_apply, aeval_X, awInputs_left_right, g_P, lt_irrefl,
          ↓reduceDIte, map_zero]
      rw [h0, zero_mul, AddMonoidAlgebra.coeff_zero]
      rfl
    rw [hlast, add_zero, ← Fin.sum_univ_eq_sum_range]
    change _ = lift_i (P_E.coeff u)
    conv_rhs => rw [← B.sum_repr (P_E.coeff u), map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [dite_eq_left (Nat.lt_succ_of_lt j.isLt), map_smul, Algebra.smul_def,
      show B j = α ^ (j : ℕ) by simp [B, α, AdjoinRoot.powerBasis'_gen], map_pow, hlift_α]
    have hφg : φ (X ((Fin.natAdd (d_u + 1)
        ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).castAdd (d_u + 1))) =
        MvPolynomial.map ι (g_P ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) := by
      simp only [φ, AlgHom.comp_apply, aeval_X, awInputs_left_right,
        MvPolynomial.mapAlgHom_apply, ι]
      rfl
    rw [hφg, ← C_pow, mul_comm, coeff_C_mul, MvPolynomial.coeff_map, mul_comm]
    simp only [g_P, dite_eq_left j.isLt, MvPolynomial.coeff_mapLinear]
    rfl
  rw [haw, hden1, one_mul, Finset.esymm_map_val,
    show powersetCard d_u (univ : Finset (Fin d_u)) = {univ} by
      convert powersetCard_self (univ : Finset (Fin d_u)); simp,
    sum_singleton]
  exact prod_congr rfl fun i _ => hval_i i

private theorem border_approx_irred_factor_of_mu {F : Type u} [Field F] [CharZero F]
    {n s d e : ℕ} (he1 : 1 ≤ e)
    {P_f P_h P_q : MvPolynomial (Fin (n + 1)) F}
    (hfac : P_f = P_h ^ e * P_q)
    (hsep : (specZeroPoly P_h).Separable)
    (hcop : IsCoprime (specZeroPoly P_h) (specZeroPoly P_q))
    (hPf_cw : ComputedWithin P_f (26 * s + 3))
    (hdPf_cw : ComputedWithin (MvPolynomial.pderiv (Fin.last n) P_f) (26 * s + 3))
    {μ : Polynomial F} (hμ_mon : μ.Monic) (hμ_irr : Irreducible μ)
    (hμ_dvd : μ ∣ specZeroPoly P_h) (hμ_deg : μ.natDegree ≤ d) :
    let d_u := μ.natDegree
    ∃ (Q_u : MvPolynomial (Fin n) F⸨X⸩) (Φ_u : MvPolynomial (Fin n) F),
      Approximates Q_u Φ_u ∧
      ComputedWithin Q_u ((s + d + 6) ^ 47) ∧
      Φ_u.totalDegree ≤ d_u * d ∧
      ∀ (L : Type u) [Field L] [IsAlgClosed L] [Algebra F L] (β : Fin d_u → L),
        μ.map (algebraMap F L) =
          ∏ i : Fin d_u, ((Polynomial.X : Polynomial L) - Polynomial.C (β i)) →
        MvPolynomial.map (algebraMap F L) Φ_u =
          ∏ i : Fin d_u, MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_h (β i)) := by
  classical
  have _ : Fact (Irreducible μ) := ⟨hμ_irr⟩
  let E := AdjoinRoot μ
  let d_u := μ.natDegree
  let B : Module.Basis (Fin d_u) F E :=
    (AdjoinRoot.powerBasis' hμ_mon).basis.reindex (finCongr (AdjoinRoot.powerBasis'_dim hμ_mon))
  obtain ⟨Q_E, hQ_E_approx, hQ_E_cw⟩ :=
    border_approx_hensel_root (E := E) he1 hfac hsep hcop hPf_cw hdPf_cw
      (adjoinRoot_eval_specZeroPoly_eq_zero hμ_dvd)
  set P_E : MvPolynomial (Fin n) E :=
    MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_h (AdjoinRoot.root μ))
  let g_Q (s_idx : Fin (d_u + 1)) : MvPolynomial (Fin n) F⸨X⸩ :=
    if hs : s_idx.val < d_u then
      MvPolynomial.mapLinear
        (Cslib.RingTheory.LaurentSeries.mapLinear (B.coord ⟨s_idx.val, hs⟩)) Q_E
    else 0
  let g_P (s_idx : Fin (d_u + 1)) : MvPolynomial (Fin n) F :=
    if hs : s_idx.val < d_u then MvPolynomial.mapLinear (B.coord ⟨s_idx.val, hs⟩) P_E else 0
  let a_Q (r_idx : Fin (d_u + 1)) : MvPolynomial (Fin n) F⸨X⸩ :=
    MvPolynomial.C (HahnSeries.C (μ.coeff r_idx.val))
  let a_P (r_idx : Fin (d_u + 1)) : MvPolynomial (Fin n) F := MvPolynomial.C (μ.coeff r_idx.val)
  let h_Q (s_idx : Fin (d_u + 1)) : MvPolynomial (Fin n) F⸨X⸩ :=
    MvPolynomial.C (HahnSeries.C (if s_idx.val = 0 then (1 : F) else 0))
  let h_P (s_idx : Fin (d_u + 1)) : MvPolynomial (Fin n) F :=
    MvPolynomial.C (if s_idx.val = 0 then (1 : F) else 0)
  have hchar_aw : CharZeroOrGt F (max (d_u ^ 2) (d_u ^ 2 * d_u + d_u)) :=
    CharZeroOrGt.of_charZero F _
  let F_aw : SPFormula F ((d_u + 1) + (d_u + 1) + (d_u + 1)) :=
    awUniversalFormula d_u d_u hchar_aw d_u
  let Q_u : MvPolynomial (Fin n) F⸨X⸩ :=
    aeval (awInputs a_Q g_Q h_Q) (MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩) F_aw.polynomial)
  let Φ_u : MvPolynomial (Fin n) F := aeval (awInputs a_P g_P h_P) F_aw.polynomial
  have hQ_u_approx : Approximates Q_u Φ_u := by
    refine (approximates_map_C F_aw.polynomial).aeval fun k => ?_
    refine Fin.addCases (fun k₁ => ?_) (fun _ => ?_) k
    · refine Fin.addCases (fun _ => ?_) (fun s_idx => ?_) k₁
      · rw [awInputs_left_left, awInputs_left_left]
        exact approximates_C_scalar _
      · rw [awInputs_left_right, awInputs_left_right]
        dsimp only [g_Q, g_P]
        split_ifs with hs
        · exact approximates_mapMvLinear _ hQ_E_approx
        · simpa using approximates_C_scalar (σ := Fin n) (0 : F)
    · rw [awInputs_right, awInputs_right]
      exact approximates_C_scalar _
  have hQ_u_cw : ComputedWithin Q_u ((s + d + 6) ^ 47) := by
    set R := s + d + 6
    have ⟨hR6, hdu_R⟩ : 6 ≤ R ∧ d_u ≤ R := by omega
    have hS_in : ∀ k, ComputedWithin (awInputs a_Q g_Q h_Q k) (R ^ 16) := fun k => by
      refine Fin.addCases (fun k₁ => ?_) (fun _ => ?_) k
      · refine Fin.addCases (fun _ => ?_) (fun s_idx => ?_) k₁
        · rw [awInputs_left_left]
          exact (computedWithin_C _).mono (Nat.one_le_pow 16 R (by omega))
        · rw [awInputs_left_right]
          dsimp only [g_Q]
          split_ifs with hs
          · refine (computedWithin_coord_descent B hQ_E_cw ⟨s_idx.val, hs⟩).mono ?_
            have h2 : d_u * (4 * d_u ^ 2 + 2) + 1 ≤ 7 * R ^ 3 := by
              have h1 : d_u ^ 2 ≤ R ^ 2 := Nat.pow_le_pow_left hdu_R 2
              have h1R : 1 ≤ R ^ 2 := Nat.one_le_pow 2 R (by omega)
              have h1R3 : 1 ≤ R ^ 3 := Nat.one_le_pow 3 R (by omega)
              have h6 : d_u * (4 * d_u ^ 2 + 2) ≤ 6 * R ^ 3 :=
                (Nat.mul_le_mul hdu_R (by omega : 4 * d_u ^ 2 + 2 ≤ 6 * R ^ 2)).trans_eq
                  (by rw [mul_left_comm, ← pow_succ'])
              omega
            exact ((Nat.mul_le_mul_left _ h2).trans_eq (by rw [mul_left_comm, ← pow_add])).trans
              (six_pow_mul_le (k := 2) hR6 (by norm_num))
          · simpa using (computedWithin_C (0 : F⸨X⸩)).mono (Nat.one_le_pow 16 R (by omega))
      · rw [awInputs_right]
        exact (computedWithin_C _).mono (Nat.one_le_pow 16 R (by omega))
    refine (computedWithin_aeval_spFormula (HahnSeries.C : F →+* F⸨X⸩) F_aw _ hS_in).mono ?_
    have hnc_Faw : 5 * F_aw.nodeCount ≤ 20 * (2 * R) ^ 18 := by
      have h1 := Nat.mul_le_mul_left 5 (nodeCount_awUniversalFormula_le d_u d_u hchar_aw d_u)
      have hcost : awUniversalCost d_u d_u ≤ 4 * (2 * R) ^ 18 :=
        Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 18)
      exact h1.trans ((Nat.mul_le_mul_left 5 hcost).trans_eq (by rw [← mul_assoc]; rfl))
    have h1_16 : R ^ 16 + 1 ≤ 2 * R ^ 16 := by have := Nat.one_le_pow 16 R (by omega); omega
    have hpow_eq : (20 * (2 * R) ^ 18) * (2 * R ^ 16) = (20 * 2 ^ 18 * 2) * R ^ 34 := by
      rw [mul_pow]
      calc 20 * (2 ^ 18 * R ^ 18) * (2 * R ^ 16)
          = (20 * 2 ^ 18 * 2) * (R ^ 18 * R ^ 16) := by
              simp only [mul_assoc, mul_left_comm (R ^ 18)]
        _ = (20 * 2 ^ 18 * 2) * R ^ 34 := by rw [← pow_add]
    exact (Nat.sub_le _ _).trans <| (Nat.mul_le_mul hnc_Faw h1_16).trans <| hpow_eq.trans_le <|
      six_pow_mul_le (k := 13) hR6 (by norm_num)
  have hspec : ∀ (L : Type u) [Field L] [IsAlgClosed L] [Algebra F L] (β : Fin d_u → L),
      μ.map (algebraMap F L) = ∏ i : Fin d_u, ((Polynomial.X : Polynomial L) - Polynomial.C (β i)) →
      MvPolynomial.map (algebraMap F L) Φ_u =
        ∏ i : Fin d_u, MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_h (β i)) :=
    fun L _ _ _ β hμ_split =>
      aw_prod_truncTotal_mvHenselRoot hsep hμ_mon hμ_irr hμ_dvd β hμ_split
  have hΦ_deg : Φ_u.totalDegree ≤ d_u * d := by
    let L := AlgebraicClosure F
    obtain ⟨β, hμ_prod⟩ := exists_fin_roots_of_monic_map (L := L) hμ_mon
    refine (totalDegree_le_map_of_injective (algebraMap F L).injective Φ_u).trans ?_
    rw [hspec L β hμ_prod]
    exact (MvPolynomial.totalDegree_finsetProd _ _).trans
      ((sum_le_sum fun _ _ => Nat.lt_succ_iff.mp (MvPowerSeries.totalDegree_truncTotal_lt _
        (Nat.succ_ne_zero d))).trans_eq
        (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]))
  exact ⟨Q_u, Φ_u, hQ_u_approx, hQ_u_cw, hΦ_deg, hspec⟩

private theorem exists_monic_irred_factorization {F : Type*} [Field F]
    {p : Polynomial F} (hp_mon : p.Monic) :
    ∃ (r_fac : ℕ) (μ : Fin r_fac → Polynomial F),
      r_fac ≤ p.natDegree ∧ p = ∏ u : Fin r_fac, μ u ∧
      ∀ u : Fin r_fac, (μ u).Monic ∧ Irreducible (μ u) ∧ (μ u).natDegree ≤ p.natDegree := by
  classical
  let facs := UniqueFactorizationMonoid.normalizedFactors p
  let L_fac := facs.toList
  let μ : Fin L_fac.length → Polynomial F := L_fac.get
  have hμ_mon_irr (u : Fin L_fac.length) : (μ u).Monic ∧ Irreducible (μ u) := by
    have hmem : μ u ∈ facs := Multiset.mem_toList.mp (List.get_mem _ _)
    have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor _ hmem
    exact ⟨(UniqueFactorizationMonoid.normalize_normalized_factor _ hmem) ▸
      Polynomial.monic_normalize hirr.ne_zero, hirr⟩
  have hprod_eq : p = ∏ u : Fin L_fac.length, μ u := by
    have hp : Associated (∏ u : Fin L_fac.length, μ u) p := by
      have hl : (L_fac.map id).prod = ∏ u : Fin L_fac.length, μ u :=
        list_map_prod_eq_fin_prod L_fac id
      rw [List.map_id] at hl
      have hfacs : Associated facs.prod p :=
        UniqueFactorizationMonoid.prod_normalizedFactors hp_mon.ne_zero
      rwa [show facs = ↑L_fac from (Multiset.coe_toList _).symm, Multiset.prod_coe, hl] at hfacs
    exact Polynomial.eq_of_monic_of_associated hp_mon
      (Polynomial.monic_prod_of_monic _ _ fun u _ => (hμ_mon_irr u).1) hp.symm
  have hr_le : L_fac.length ≤ p.natDegree := by
    rw [hprod_eq, Polynomial.natDegree_prod_of_monic _ _ fun u _ => (hμ_mon_irr u).1]
    calc L_fac.length = ∑ _u : Fin L_fac.length, 1 := by simp
      _ ≤ ∑ u : Fin L_fac.length, (μ u).natDegree := sum_le_sum fun u _ => by
          by_contra hlt
          have h0 : (μ u).natDegree = 0 := by omega
          have h1 : μ u = 1 := by
            rw [Polynomial.eq_C_of_natDegree_eq_zero h0,
              show (μ u).coeff 0 = 1 from h0 ▸ (hμ_mon_irr u).1.coeff_natDegree, map_one]
          exact (hμ_mon_irr u).2.not_isUnit (h1 ▸ isUnit_one)
  refine ⟨L_fac.length, μ, hr_le, hprod_eq, fun u => ⟨(hμ_mon_irr u).1, (hμ_mon_irr u).2, ?_⟩⟩
  rw [hprod_eq]
  exact Polynomial.natDegree_le_of_dvd (Finset.dvd_prod_of_mem _ (mem_univ u))
    (hprod_eq ▸ hp_mon.ne_zero)

private lemma multiset_map_finset_sum_prod {ι α M : Type*} [CommMonoid M] (s : Finset ι)
    (g : ι → Multiset α) (f : α → M) :
    ((∑ i ∈ s, g i).map f).prod = ∏ i ∈ s, ((g i).map f).prod := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Multiset.map_add, Multiset.prod_add, ih]

private theorem reconstruct_irred_from_mu_prod {F : Type u} [Field F] [CharZero F]
    {n d r_fac : ℕ} {a b : Fin n → F} {c_m : F} (hc_m : c_m ≠ 0)
    {h : MvPolynomial (Fin n) F} (hmd : h.totalDegree ≤ d)
    (hPh_mon : (lastVariableEquiv F n (MvPolynomial.C c_m⁻¹ * preprocPoly a b h)).Monic)
    (hspec_deg : (specZeroPoly (MvPolynomial.C c_m⁻¹ * preprocPoly a b h)).natDegree =
      h.totalDegree)
    (hspec_sep : (specZeroPoly (MvPolynomial.C c_m⁻¹ * preprocPoly a b h)).Separable)
    {μ : Fin r_fac → Polynomial F}
    (hspec_prod : specZeroPoly (MvPolynomial.C c_m⁻¹ * preprocPoly a b h) = ∏ u : Fin r_fac, μ u)
    (hμ_mon : ∀ u : Fin r_fac, (μ u).Monic)
    {Φ_u : Fin r_fac → MvPolynomial (Fin n) F}
    (hΦu_spec : ∀ (u : Fin r_fac) (L : Type u) [Field L] [IsAlgClosed L] [Algebra F L]
      (β : Fin (μ u).natDegree → L),
      (μ u).map (algebraMap F L) =
        ∏ i : Fin (μ u).natDegree, ((Polynomial.X : Polynomial L) - Polynomial.C (β i)) →
      MvPolynomial.map (algebraMap F L) (Φ_u u) =
        ∏ i : Fin (μ u).natDegree, MvPowerSeries.truncTotal (d + 1)
          (mvHenselRoot (MvPolynomial.C c_m⁻¹ * preprocPoly a b h) (β i))) :
    (MvPolynomial.shift (-b))
      (MvPolynomial.C ((-1 : F) ^ h.totalDegree * c_m) *
        truncateTotalDegree d (∏ u : Fin r_fac, Φ_u u)) = h := by
  classical
  set m := h.totalDegree
  set P_h := MvPolynomial.C c_m⁻¹ * preprocPoly a b h
  set Φ_all := ∏ u : Fin r_fac, Φ_u u
  let L := AlgebraicClosure F
  let ι : F →+* L := algebraMap F L
  apply MvPolynomial.map_injective ι ι.injective
  have hΦ_L : MvPolynomial.map ι Φ_all =
      ∏ γ ∈ ((specZeroPoly P_h).map ι).roots.toFinset,
        MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_h γ) := by
    choose β_u hβ_u using fun u => exists_fin_roots_of_monic_map (L := L) (hμ_mon u)
    have hroots_eq : ((specZeroPoly P_h).map ι).roots =
        ∑ u : Fin r_fac, ∑ i : Fin (μ u).natDegree, ({β_u u i} : Multiset L) := by
      rw [show (specZeroPoly P_h).map ι = ∏ u : Fin r_fac, ∏ i : Fin (μ u).natDegree,
          ((Polynomial.X : Polynomial L) - Polynomial.C (β_u u i)) by
        rw [hspec_prod, Polynomial.map_prod]; exact prod_congr rfl fun u _ => hβ_u u,
        Polynomial.roots_prod _ _ (prod_ne_zero_iff.mpr fun _ _ => prod_ne_zero_iff.mpr fun _ _ =>
          Polynomial.X_sub_C_ne_zero _)]
      refine sum_congr rfl fun u _ => ?_
      rw [Polynomial.roots_prod _ _ (prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _)]
      exact sum_congr rfl fun i _ => Polynomial.roots_X_sub_C _
    rw [show MvPolynomial.map ι Φ_all = ∏ u : Fin r_fac, ∏ i : Fin (μ u).natDegree,
          MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_h (β_u u i)) by
        rw [show Φ_all = ∏ u, Φ_u u from rfl, map_prod]
        exact prod_congr rfl fun u _ => hΦu_spec u L (β_u u) (hβ_u u)]
    symm
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr (Polynomial.nodup_roots hspec_sep.map), hroots_eq,
      multiset_map_finset_sum_prod]
    exact prod_congr rfl fun u _ => by rw [multiset_map_finset_sum_prod]; simp
  have hlhs0 : (mvPolyToPowerSeriesPoly (L := L) P_h).coeff 0 =
      (((MvPolynomial.C (ι c_m⁻¹) * MvPolynomial.shift (ι ∘ b) (MvPolynomial.map ι h) :
        MvPolynomial (Fin n) L)) : MvPowerSeries (Fin n) L) := by
    rw [Polynomial.coeff_zero_eq_eval_zero, eval_mvPolyToPowerSeriesPoly_eq_aeval]
    simp only [P_h, map_mul, MvPolynomial.map_C, aeval_C, MvPowerSeries.algebraMap_apply,
      MvPolynomial.coe_mul, MvPolynomial.coe_C]
    congr 1
    exact RingHom.congr_fun (MvPolynomial.ringHom_ext
      (fun c => by simp [MvPolynomial.shift, MvPowerSeries.algebraMap_apply])
      (fun i => by simp [MvPolynomial.shift, MvPowerSeries.algebraMap_apply]) :
        ((aeval (Fin.lastCases (0 : MvPowerSeries (Fin n) L) MvPowerSeries.X) :
          MvPolynomial (Fin (n + 1)) L →ₐ[L] _).toRingHom.comp
            ((MvPolynomial.map ι).comp (preprocPoly a b).toRingHom)) =
        MvPolynomial.coeToMvPowerSeries.ringHom.comp
          ((MvPolynomial.shift (ι ∘ b)).toRingHom.comp (MvPolynomial.map ι))) h
  have hZ_card : #((specZeroPoly P_h).map ι).roots.toFinset = m := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hspec_sep.map),
      ← Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits _),
      Polynomial.natDegree_map_eq_of_injective ι.injective, hspec_deg]
  have hrhs0 : (∏ γ ∈ ((specZeroPoly P_h).map ι).roots.toFinset,
        (Polynomial.X - Polynomial.C (mvHenselRoot P_h γ) :
          Polynomial (MvPowerSeries (Fin n) L))).coeff 0 =
      (-1 : MvPowerSeries (Fin n) L) ^ m *
        ∏ γ ∈ ((specZeroPoly P_h).map ι).roots.toFinset, mvHenselRoot P_h γ := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub]
    rw [Finset.prod_neg, hZ_card]
  have htrunc := congrArg (MvPowerSeries.truncTotal (d + 1))
    (hlhs0.symm.trans ((congrArg (fun P => P.coeff 0)
      (prod_X_sub_C_mvHenselRoot (L := L) hPh_mon hspec_sep)).trans hrhs0))
  have hdeg_lhs : (MvPolynomial.C (ι c_m⁻¹) *
      MvPolynomial.shift (ι ∘ b) (MvPolynomial.map ι h)).totalDegree < d + 1 := by
    have hsh : (MvPolynomial.shift (ι ∘ b) (MvPolynomial.map ι h)).totalDegree ≤ d :=
      (Cslib.ForMathlib.MvPolynomial.totalDegree_aeval_le (fun i => by total_degree) _).trans
        ((MvPolynomial.totalDegree_map_le ι h).trans hmd)
    have : (MvPolynomial.C (ι c_m⁻¹) *
      MvPolynomial.shift (ι ∘ b) (MvPolynomial.map ι h)).totalDegree ≤ d := by total_degree
    omega
  rw [(MvPowerSeries.truncTotal_coe_eq_self_iff _ (Nat.succ_ne_zero d)).mpr hdeg_lhs] at htrunc
  have htr_rhs : MvPowerSeries.truncTotal (d + 1)
      ((-1 : MvPowerSeries (Fin n) L) ^ m *
        ∏ γ ∈ ((specZeroPoly P_h).map ι).roots.toFinset, mvHenselRoot P_h γ) =
      MvPolynomial.C ((-1 : L) ^ m) * truncateTotalDegree d (MvPolynomial.map ι Φ_all) := by
    have hq := map_mul (MvPowerSeries.truncTotalAlgHom (Fin n) L (d + 1))
      ((-1 : MvPowerSeries (Fin n) L) ^ m)
      (∏ γ ∈ ((specZeroPoly P_h).map ι).roots.toFinset, mvHenselRoot P_h γ)
    rw [map_prod, show (-1 : MvPowerSeries (Fin n) L) ^ m = MvPowerSeries.C ((-1 : L) ^ m) by simp,
      show MvPowerSeries.truncTotalAlgHom (Fin n) L (d + 1) (MvPowerSeries.C ((-1 : L) ^ m)) =
        Ideal.Quotient.mk _ (MvPolynomial.C ((-1 : L) ^ m)) by
          rw [MvPowerSeries.truncTotalAlgHom_apply, ← MvPolynomial.coe_C,
            (MvPowerSeries.truncTotal_coe_eq_self_iff _ (Nat.succ_ne_zero d)).mpr
              (by rw [totalDegree_C]; exact Nat.succ_pos d)]] at hq
    simp_rw [MvPowerSeries.truncTotalAlgHom_apply] at hq
    rw [← map_prod, ← map_mul, ← hΦ_L] at hq
    have hmem := Ideal.Quotient.eq.mp hq
    ext u
    rw [coeff_C_mul, coeff_truncateTotalDegree, MvPowerSeries.coeff_truncTotal_eq_ite]
    by_cases hu : u.degree ≤ d
    · rw [ite_eq_left (Nat.lt_succ_of_le hu), ite_eq_left hu, ← sub_eq_zero]
      have h0 := (MvPolynomial.mem_pow_idealOfVars_iff' ..).mp hmem u (Nat.lt_succ_of_le hu)
      rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, MvPowerSeries.coeff_truncTotal_eq_ite,
        ite_eq_left (Nat.lt_succ_of_le hu), coeff_C_mul] at h0
      simpa using h0
    · rw [ite_eq_right (by omega), ite_eq_right hu, mul_zero]
  rw [htr_rhs] at htrunc
  have hmap_tr : MvPolynomial.map ι (truncateTotalDegree d Φ_all) =
      truncateTotalDegree d (MvPolynomial.map ι Φ_all) := map_truncateTotalDegree ι d Φ_all
  have hmul_eq : MvPolynomial.C ((-1 : L) ^ m * ι c_m) *
      truncateTotalDegree d (MvPolynomial.map ι Φ_all) =
      MvPolynomial.shift (ι ∘ b) (MvPolynomial.map ι h) := by
    have h2 := congrArg (MvPolynomial.C (ι c_m) * ·) htrunc
    rw [← mul_assoc, ← C_mul, ← map_mul, mul_inv_cancel₀ hc_m, map_one, map_one, one_mul,
      ← mul_assoc, ← C_mul, mul_comm (ι c_m)] at h2
    exact h2.symm
  have hcomm : MvPolynomial.map ι (MvPolynomial.shift (-b)
      (MvPolynomial.C ((-1 : F) ^ m * c_m) * truncateTotalDegree d Φ_all)) =
      MvPolynomial.shift (fun i => -(ι ∘ b) i)
        (MvPolynomial.map ι (MvPolynomial.C ((-1 : F) ^ m * c_m) *
          truncateTotalDegree d Φ_all)) := by
    have hhom : (MvPolynomial.map ι).comp (MvPolynomial.shift (-b)).toRingHom =
        (MvPolynomial.shift (fun i => -(ι ∘ b) i)).toRingHom.comp (MvPolynomial.map ι) :=
      MvPolynomial.ringHom_ext (fun c => by simp [MvPolynomial.shift])
        (fun i => by simp [MvPolynomial.shift])
    exact RingHom.congr_fun hhom _
  rw [hcomm, show MvPolynomial.map ι (MvPolynomial.C ((-1 : F) ^ m * c_m) *
        truncateTotalDegree d Φ_all) =
      MvPolynomial.C ((-1 : L) ^ m * ι c_m) *
        truncateTotalDegree d (MvPolynomial.map ι Φ_all) by
        rw [map_mul, MvPolynomial.map_C, map_mul, map_pow, map_neg, map_one, hmap_tr],
    hmul_eq, MvPolynomial.shift_neg_shift]

private theorem border_approx_irred_factor {F : Type u} [Field F] [CharZero F]
    {n s d : ℕ} {c_fin : Circuit (arithSignature F) n 1}
    {f_fin h : MvPolynomial (Fin n) F} (hs_fin : n + c_fin.size ≤ s)
    (hcf_fin : c_fin.polynomial 0 = f_fin) (hf_fin0 : f_fin ≠ 0)
    (hh_irr : Irreducible h) (hm1 : 1 ≤ h.totalDegree) (hmd : h.totalDegree ≤ d)
    (hh_dvd_f : h ∣ f_fin) :
    ApproximatedWithin h ((s + d + 6) ^ 76) := by
  classical
  have _ : Infinite F := Infinite.of_injective Nat.cast Nat.cast_injective
  set R := s + d + 6
  have hR6 : 6 ≤ R := by omega
  set m := h.totalDegree
  obtain ⟨e, q, he1, -, -, hndvd, hf_fac⟩ :=
    exists_pow_mul_not_dvd_of_irreducible hh_irr hf_fin0 hh_dvd_f
  have hpderiv : ∃ i₀ : Fin n, MvPolynomial.pderiv i₀ h ≠ 0 :=
    exists_pderiv_ne_zero_of_natCast_ne_zero hm1 fun k hk1 _ => Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨a, b, c_m, _, hc_m, hPh_mon, _, _, hspec_mon, hspec_deg, hspec_sep, _, hcop⟩ :=
    exists_valid_preproc_infinite hh_irr hndvd hpderiv
  change (specZeroPoly (MvPolynomial.C c_m⁻¹ * preprocPoly a b h)).natDegree = m at hspec_deg
  set P_f := preprocPoly a b f_fin
  set P_h := MvPolynomial.C c_m⁻¹ * preprocPoly a b h
  set P_q := MvPolynomial.C (c_m ^ e) * preprocPoly a b q
  have hP_fac : P_f = P_h ^ e * P_q := by
    dsimp only [P_f, P_h, P_q]
    rw [hf_fac, map_mul, map_pow, mul_pow, ← C_pow, ← mul_assoc,
      mul_right_comm (MvPolynomial.C (c_m⁻¹ ^ e)), ← C_mul, ← mul_pow,
      inv_mul_cancel₀ hc_m, one_pow, map_one, one_mul]
  have hcop_Pq : IsCoprime (specZeroPoly P_h) (specZeroPoly P_q) := by
    rw [show specZeroPoly P_q = Polynomial.C (c_m ^ e) * specZeroPoly (preprocPoly a b q) by
      simp [P_q, specZeroPoly]]
    exact IsCoprime.mul_right ⟨0, Polynomial.C (c_m ^ e)⁻¹, by
      rw [zero_mul, zero_add, ← Polynomial.C_mul, inv_mul_cancel₀ (pow_ne_zero e hc_m), map_one]⟩
      hcop
  obtain ⟨hPf_cw, hdPf_cw⟩ := computedWithin_preproc_and_deriv a b c_fin hs_fin
  rw [hcf_fin] at hPf_cw hdPf_cw
  obtain ⟨r_fac, μ, hr_le, hspec_prod, hμ_props⟩ := exists_monic_irred_factorization hspec_mon
  rw [hspec_deg] at hr_le
  choose Q_u Φ_u hQu_approx hQu_cw hΦu_deg hΦu_spec using fun u : Fin r_fac =>
    border_approx_irred_factor_of_mu he1 hP_fac hspec_sep hcop_Pq hPf_cw hdPf_cw
      (hμ_props u).1 (hμ_props u).2.1 (hspec_prod ▸ Finset.dvd_prod_of_mem μ (mem_univ u))
      ((hspec_deg ▸ (hμ_props u).2.2).trans hmd)
  let Q_all : MvPolynomial (Fin n) F⸨X⸩ := ∏ u : Fin r_fac, Q_u u
  let Φ_all : MvPolynomial (Fin n) F := ∏ u : Fin r_fac, Φ_u u
  have hQall_approx : Approximates Q_all Φ_all := Approximates.prod univ fun u _ => hQu_approx u
  have hQall_cw : ComputedWithin Q_all (R ^ 49) :=
    (ComputedWithin.prod univ fun u _ => hQu_cw u).mono (by
      rw [card_univ, Fintype.card_fin]
      exact card_mul_pow_add_one_le hR6 (by omega))
  have hΦall_deg : Φ_all.totalDegree ≤ d ^ 2 := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc ∑ u : Fin r_fac, (Φ_u u).totalDegree
        ≤ ∑ u : Fin r_fac, (μ u).natDegree * d := sum_le_sum fun u _ => hΦu_deg u
      _ = (∑ u : Fin r_fac, (μ u).natDegree) * d := (Finset.sum_mul _ _ _).symm
      _ = m * d := by
          rw [← hspec_deg, hspec_prod,
            Polynomial.natDegree_prod_of_monic _ _ fun u _ => (hμ_props u).1]
      _ ≤ d ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right d hmd
  let nodes_tr : Fin (d ^ 2 + 1) ↪ F :=
    ⟨fun i => (i.val : F), fun i j h => Fin.ext (Nat.cast_injective h)⟩
  let w_tr (k : Fin (d ^ 2 + 1)) : F :=
    ∑ r ∈ range (d + 1), (Lagrange.basis univ nodes_tr k).coeff r
  let Q_tr : MvPolynomial (Fin n) F⸨X⸩ :=
    ∑ k : Fin (d ^ 2 + 1), MvPolynomial.C (HahnSeries.C (w_tr k)) *
      aeval (fun i : Fin n => MvPolynomial.C (HahnSeries.C (nodes_tr k)) * X i) Q_all
  have hQtr_approx : Approximates Q_tr (truncateTotalDegree d Φ_all) := by
    have htr_eq := subsetLowPart_eq_sum_lagrange_scale nodes_tr univ (fun s hs => by
      rw [subsetDegree_univ]
      exact (le_totalDegree hs).trans hΦall_deg) d
    simp only [subsetLowPart_univ, mem_univ, ↓reduceIte] at htr_eq
    rw [htr_eq]
    exact Approximates.sum univ fun k _ => (approximates_C_scalar (w_tr k)).mul <|
      hQall_approx.aeval fun i => (approximates_C_scalar (nodes_tr k)).mul <| by
        simpa only [MvPolynomial.map_X] using approximates_map_C (X i : MvPolynomial (Fin n) F)
  have hQtr_cw : ComputedWithin Q_tr (R ^ 53) := by
    refine (ComputedWithin.sum univ fun k _ => ((computedWithin_C _).mul
      (ComputedWithin.of_isAffineProjection hQall_cw
        ⟨_, fun i => Or.inr ⟨i, (HahnSeries.C (nodes_tr k) : F⸨X⸩), 0, by simp⟩, rfl⟩)).mono
      (by omega : 1 + 5 * R ^ 49 + 1 ≤ 5 * R ^ 49 + 2)).mono ?_
    rw [card_univ, Fintype.card_fin]
    have hd2 : d ^ 2 + 1 ≤ R ^ 2 := by dsimp only [R]; nlinarith
    have h6 : 5 * R ^ 49 + 2 + 1 ≤ 6 * R ^ 49 := by
      have : 3 ≤ R ^ 49 := (by omega : 3 ≤ 6).trans
        (hR6.trans (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ R) (by omega : 1 ≤ 49)))
      omega
    have hmul := Nat.mul_le_mul hd2 h6
    have h7 : 7 * R ^ 51 ≤ R ^ 53 := six_pow_mul_le (k := 2) hR6 (by norm_num)
    have hR51 : R ^ 2 * (6 * R ^ 49) = 6 * R ^ 51 := by rw [mul_left_comm, ← pow_add]
    have h1_51 : 1 ≤ R ^ 51 := Nat.one_le_pow 51 R (by omega)
    omega
  have hscaled : ApproximatedWithin
      (MvPolynomial.C ((-1 : F) ^ m * c_m) * truncateTotalDegree d Φ_all) (R ^ 55) := by
    refine ⟨MvPolynomial.C (HahnSeries.C ((-1 : F) ^ m * c_m)) * Q_tr,
      (approximates_C_scalar _).mul hQtr_approx, ((computedWithin_C _).mul hQtr_cw).mono ?_⟩
    have h1 : 2 * R ^ 53 ≤ R ^ 55 := six_pow_mul_le (k := 2) hR6 (by norm_num)
    have h2 : 2 ≤ R ^ 53 := (by omega : 2 ≤ 6).trans
      (hR6.trans (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ R) (by omega : 1 ≤ 53)))
    omega
  have hshift_aff : IsAffineProjection h
      (MvPolynomial.C ((-1 : F) ^ m * c_m) * truncateTotalDegree d Φ_all) :=
    ⟨fun i => X i + MvPolynomial.C (-b i), fun i => Or.inr ⟨i, 1, -b i, by simp⟩,
      reconstruct_irred_from_mu_prod hc_m hmd hPh_mon hspec_deg hspec_sep hspec_prod
        (fun u => (hμ_props u).1) hΦu_spec⟩
  exact (ApproximatedWithin.of_isAffineProjection hscaled hshift_aff).mono
    ((six_pow_mul_le (k := 1) hR6 (by norm_num)).trans
      (Nat.pow_le_pow_right (by omega : 1 ≤ R) (by omega : 56 ≤ 76)))

/-- **Border complexity closure under polynomial factorization in characteristic zero**
([Burgisser2004]; [BhattacharjeeEtAl2025]).
If `f ≠ 0` is computed within `s` arithmetic circuit nodes over a characteristic-zero field `F`
(with arbitrarily high degree) and `g ∣ f` has `g.totalDegree ≤ d`, then `g` is approximated within
`borderFactorCost s d = (s + d + 6) ^ 80` nodes in border complexity over `F`. -/
theorem approximatedWithin_of_dvd {F : Type u} [Field F] [CharZero F] {σ : Type*}
    {f g : MvPolynomial σ F} {s d : ℕ} (hf0 : f ≠ 0) (hd : g.totalDegree ≤ d) (hdvd : g ∣ f)
    (hf : ComputedWithin f s) :
    ApproximatedWithin g (borderFactorCost s d) := by
  classical
  obtain ⟨n, x, c_fin, f_fin, g_fin, hs_fin, hcf_fin, -, hren_g, hf_fin0, hdvd_fin, hg_fin_deg⟩ :=
    exists_active_fin_factor hf0 hd hdvd hf
  have hg_fin0 : g_fin ≠ 0 := fun h0 => hf_fin0 (zero_dvd_iff.mp (h0 ▸ hdvd_fin))
  obtain ⟨c_g, k_irr, hs, _, hk_le, hg_eq, hhs⟩ := exists_prod_irreducible_of_ne_zero hg_fin0
  have hk_d : k_irr ≤ d := hk_le.trans hg_fin_deg
  set R := s + d + 6
  have hR6 : 6 ≤ R := by omega
  choose Q_j hQj_approx hQj_cw using fun j : Fin k_irr => by
    obtain ⟨hh_irr, hm1, hh_dvd_g⟩ := hhs j
    have hmd : (hs j).totalDegree ≤ d := by
      obtain ⟨v, hv⟩ := hh_dvd_g
      have htot := hv ▸ hg_fin_deg
      rw [MvPolynomial.totalDegree_mul_of_isDomain hh_irr.ne_zero
        (right_ne_zero_of_mul (hv ▸ hg_fin0))] at htot
      omega
    exact border_approx_irred_factor hs_fin hcf_fin hf_fin0 hh_irr hm1 hmd
      (hh_dvd_g.trans hdvd_fin)
  let Q_fin : MvPolynomial (Fin n) F⸨X⸩ :=
    MvPolynomial.C (HahnSeries.C c_g) * ∏ j : Fin k_irr, Q_j j
  have hQfin_approx : Approximates Q_fin g_fin :=
    hg_eq ▸ (approximates_C_scalar c_g).mul (Approximates.prod univ fun j _ => hQj_approx j)
  have hQfin_cw : ComputedWithin Q_fin (borderFactorCost s d) := by
    rw [borderFactorCost]
    refine ((computedWithin_C _).mul (ComputedWithin.prod univ fun j _ =>
      (hQj_cw j).mono le_rfl)).mono ?_
    rw [card_univ, Fintype.card_fin]
    have h1 : k_irr * (R ^ 76 + 1) + 1 ≤ R ^ 78 := card_mul_pow_add_one_le (a := 76) hR6 (by omega)
    have h2 : 2 * R ^ 78 ≤ R ^ 80 := six_pow_mul_le (k := 2) hR6 (by norm_num)
    have h3 : 2 ≤ R ^ 78 := (by omega : 2 ≤ 6).trans
      (hR6.trans (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ R) (by omega : 1 ≤ 78)))
    change 1 + (k_irr * (R ^ 76 + 1) + 1) + 1 ≤ R ^ 80
    omega
  refine ⟨MvPolynomial.rename x Q_fin, ?_, hQfin_cw.rename x⟩
  rw [← hren_g, MvPolynomial.rename_eq_aeval, MvPolynomial.rename_eq_aeval]
  exact hQfin_approx.aeval fun i => by
    simpa only [Function.comp_apply, MvPolynomial.map_X] using
      approximates_map_C (X (x i) : MvPolynomial σ F)

end BorderClosureMain

section SanityChecks

/-- Concrete ground witness: `g = X 0 - X 1` divides `f = (X 0 - X 1) * (X 0 + X 1)` over `ℚ`,
where `f` is computed within `9` nodes, so `approximatedWithin_of_dvd` certifies
`ApproximatedWithin g (borderFactorCost 9 1)`. -/
private example :
    ApproximatedWithin (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ)
      (borderFactorCost 9 1) := by
  let g : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 - MvPolynomial.X 1
  let h : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 + MvPolynomial.X 1
  have hg0 : g ≠ 0 := fun h0 => by
    have := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ℚ)) h0
    norm_num [g] at this
  have hh0 : h ≠ 0 := fun h0 => by
    have := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ℚ)) h0
    norm_num [h] at this
  have hdeg : g.totalDegree ≤ 1 := (MvPolynomial.totalDegree_sub _ _).trans
    (max_le (MvPolynomial.totalDegree_X _).le (MvPolynomial.totalDegree_X _).le)
  have hg_cw : ComputedWithin g 5 := by
    rw [show g = MvPolynomial.X 0 + MvPolynomial.C (-1) * MvPolynomial.X 1 by
      simp only [g, map_neg, map_one, neg_one_mul, sub_eq_add_neg]]
    exact ((computedWithin_X 0).add ((computedWithin_C (-1)).mul (computedWithin_X 1))).mono
      (by omega)
  have hf : ComputedWithin (g * h) 9 :=
    (hg_cw.mul ((computedWithin_X 0).add (computedWithin_X 1))).mono (by omega)
  exact approximatedWithin_of_dvd (mul_ne_zero hg0 hh0) hdeg (dvd_mul_right g h) hf

end SanityChecks

end Cslib.Circuits.Arithmetic
