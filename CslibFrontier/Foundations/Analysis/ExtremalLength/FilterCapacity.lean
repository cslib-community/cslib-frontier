/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/
module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.ExtremalLength.LandenCertificate
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Analysis.RCLike.Lemmas

/-!
# From a filter specification to two-slit capacities

A real-rational transfer function `H = P / Q` meets a two-band **gain specification** if its
squared gain `G(ω) = |P(i ω)|² / |Q(i ω)|²` satisfies `c / L ≤ G ≤ c` on the passband `[0, ω_p]`
and `G ≤ c / M` on the stopband `[ω_s, ∞)`, for a reference level `c > 0`, a passband ratio
`L = 1 + ε²` and a stopband ratio `M = A²` (`Complex.MeetsGainSpec`). The reference level is
explicit, so the same statement covers specifications read relative to the passband maximum and
relative to the DC gain.

**The reduction** (`Complex.twoSlitCap_le_mul_of_meetsGainSpec`, Lemma 1 of the proof of #10482,
milestone 6). In the variable `x = (ω / ω_s) ²`, the function `u = (c / G - 1) / (M - 1)` is a
real-rational function of degree at most `d = max (deg P) (deg Q)`. It maps the passband
`[0, (ω_p / ω_s) ²]` into `[0, (L - 1) / (M - 1)]` and the stopband `[1, ∞]` into `[1, ∞]`, so the
pull-back lemma `Complex.condenserCap_le_mul_of_rational` gives

  `twoSlitCap ((ω_p / ω_s) ^ 2) ≤ d * twoSlitCap ((L - 1) / (M - 1))`.

**The filter theorem** (`Complex.lt_max_natDegree_of_filterCertOk`) refutes this inequality with a
Landen certificate (`Complex.not_twoSlitCap_le_mul`): if the Boolean check `filterCertOk` holds for
rational band edges, a rational upper bound `e2 ≥ L - 1` and a rational lower bound `a2 ≤ M`, then
every `P / Q` meeting the specification has `max (deg P) (deg Q) > d`. The check is decidable by
the kernel, so a minimum-order claim for a concrete specification costs one `decide` call.

## Main definitions

* `Polynomial.magSq P`: the real polynomial with `P.magSq.eval (ω ^ 2) = ‖P (i ω)‖ ^ 2`.
* `Polynomial.gainSq P Q ω`: the squared gain `‖P (i ω)‖ ^ 2 / ‖Q (i ω)‖ ^ 2`.
* `Complex.MeetsGainSpec`: the two-band gain specification.
* `Complex.LandenCert`, `Complex.filterCertOk`: the certificate and the check.

## Main results

* `Polynomial.tendsto_eval_div_cocompact`: a rational function whose values at large positive
  reals lie in a closed set `F` tends to `F` or to `∞` at `∞`.
* `Complex.twoSlitCap_le_mul_of_eval_div`: a real-rational function of degree at most `d` mapping
  the plates of one two-slit ring into those of another compares their capacities.
* `Complex.twoSlitCap_le_mul_of_meetsGainSpec`: the reduction of a filter to two-slit rings.
* `Complex.lt_max_natDegree_of_filterCertOk`: the certified lower bound on the filter degree.
* `Real.rpow_div_le_of_pow_le`, `Real.le_rpow_div_of_pow_le`: rational enclosures of decibel
  ratios such as `10 ^ (1 / 10)`.

## Implementation notes

The reduction follows Lemma 1 of the proof recorded for #10482, milestone 6. The capacity of a
condenser is that of [Dubinin2014], §1.2, p. 6, and equals the modulus of the family of curves
joining its plates ([Ahlfors2010], Def. 4-1, p. 51); the reduction itself is proved here.

`|P(i ω)|²` is a polynomial in `ω ²` because `P` has real coefficients: `P(s) P(-s)` is even, so it
is `R(s ²)` for `R = contract 2 (P(X) P(-X))`, and `|P(i ω)|² = P(i ω) P(-i ω) = R(-ω ²)`.
`Polynomial.magSq P` is `R(-X)`, of degree at most `deg P`.

The numerator and denominator of `u` may have common zeros (for `H = (s - 1) / (s + 1)` the gain is
constant), and the pull-back lemma needs coprime ones. They are divided by their `gcd` over `ℂ`.
No common zero lies on the plates, because there `|Q(i ω)|² ≠ 0`, so the reduced function agrees
with `u` on both plates.

`Q(i ω) ≠ 0` on both bands is part of the specification: with Lean's `x / 0 = 0`, a pole of `H` in
the stopband would otherwise read as `G = 0` and satisfy the stopband bound.
-/

@[expose] public section

open Set Filter Topology Polynomial
open scoped ENNReal ComplexConjugate

namespace Polynomial

private theorem coeff_comp_neg_X {R : Type*} [CommRing R] (p : R[X]) (n : ℕ) :
    (p.comp (-X)).coeff n = (-1) ^ n * p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [add_comp, hp, hq, mul_add]
  | monomial k a =>
    rw [monomial_comp, neg_pow, ← mul_assoc, show (-1 : R[X]) ^ k = C ((-1) ^ k) by simp,
      ← C_mul, coeff_C_mul_X_pow]
    rcases eq_or_ne n k with rfl | h
    · simp [mul_comm]
    · simp [h, coeff_monomial]

/-- `P(X) P(-X)` is even, so it is the expansion of its contraction by `2`. -/
private theorem expand_contract_mul_comp_neg_X (P : ℝ[X]) :
    expand ℝ 2 (contract 2 (P * P.comp (-X))) = P * P.comp (-X) := by
  set R := P * P.comp (-X)
  have hR : R.comp (-X) = R := by
    simp only [R, mul_comp, comp_neg_X_comp_neg_X, mul_comm]
  ext n
  rw [coeff_expand two_pos, coeff_contract two_ne_zero]
  split_ifs with h
  · rw [Nat.div_mul_cancel h]
  · have h' := coeff_comp_neg_X R n
    rw [hR, Odd.neg_one_pow (Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp h))] at h'
    linarith

/-- The **squared-magnitude polynomial** of a real polynomial `P`: the real polynomial with
`P.magSq.eval (ω ^ 2) = ‖P (i ω)‖ ^ 2` (`Polynomial.eval_magSq`). It is `R(-X)`, where
`R(s ^ 2) = P(s) P(-s)`. -/
noncomputable def magSq (P : ℝ[X]) : ℝ[X] := (contract 2 (P * P.comp (-X))).comp (-X)

/-- `P.magSq` has degree at most that of `P`. -/
theorem natDegree_magSq_le (P : ℝ[X]) : P.magSq.natDegree ≤ P.natDegree := by
  refine natDegree_comp_le.trans ?_
  rw [natDegree_neg, natDegree_X, mul_one, natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [coeff_contract two_ne_zero]
  refine coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le).trans_lt ?_)
  rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one]
  have : P.natDegree < n := by exact_mod_cast hn
  omega

/-- **The squared magnitude at `i ω`.** `P.magSq.eval (ω ^ 2) = ‖P (i ω)‖ ^ 2`. -/
theorem eval_magSq (P : ℝ[X]) (ω : ℝ) :
    P.magSq.eval (ω ^ 2) = ‖aeval ((ω : ℂ) * Complex.I) P‖ ^ 2 := by
  set z := (ω : ℂ) * Complex.I
  apply Complex.ofReal_injective
  have hconj : conj z = -z := by simp [z]
  calc ((P.magSq.eval (ω ^ 2) : ℝ) : ℂ) = aeval (z ^ 2) (contract 2 (P * P.comp (-X))) := by
        have h := aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) (ω ^ 2) P.magSq
        rw [Complex.coe_algebraMap] at h
        rw [← h, magSq, aeval_comp]
        simp [z, mul_pow]
    _ = aeval z P * conj (aeval z P) := by
        rw [← expand_aeval, expand_contract_mul_comp_neg_X, map_mul, aeval_comp, ← aeval_conj,
          hconj]
        simp
    _ = _ := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- The **squared gain** `‖P (i ω)‖ ^ 2 / ‖Q (i ω)‖ ^ 2` of the real-rational transfer function
`P / Q` at the angular frequency `ω`. -/
noncomputable def gainSq (P Q : ℝ[X]) (ω : ℝ) : ℝ :=
  ‖aeval ((ω : ℂ) * Complex.I) P‖ ^ 2 / ‖aeval ((ω : ℂ) * Complex.I) Q‖ ^ 2

private theorem eventually_cocompact_eval_ne_zero {q : ℂ[X]} (hq : q ≠ 0) :
    ∀ᶠ z in cocompact ℂ, q.eval z ≠ 0 ∧ z ≠ 0 := by
  refine mem_cocompact.mpr ⟨insert 0 (q.roots.toFinset : Set ℂ),
    (q.roots.toFinset.finite_toSet.insert 0).isCompact, fun z hz => ?_⟩
  simp only [mem_compl_iff, mem_insert_iff, Finset.mem_coe, Multiset.mem_toFinset,
    mem_roots hq, IsRoot.def, not_or] at hz
  exact ⟨hz.2, hz.1⟩

/-- `p z = (reflect n p) (1 / z) * z ^ n` for `z ≠ 0`. -/
private theorem eval_eq_eval_reflect_inv_mul {p : ℂ[X]} {n : ℕ} (hp : p.natDegree ≤ n) {z : ℂ}
    (hz : z ≠ 0) : p.eval z = (reflect n p).eval z⁻¹ * z ^ n := by
  have := invertibleOfNonzero hz
  rw [← invOf_eq_inv]
  exact (eval₂_reflect_mul_pow (RingHom.id ℂ) z n p hp).symm

/-- If `q ≠ 0` and the leading coefficient of `q` in degree `n = max (deg p) (deg q)` vanishes,
then that of `p` does not. -/
private theorem eval_reflect_ne_zero {p q : ℂ[X]} (hq : q ≠ 0)
    (h0 : (reflect (max p.natDegree q.natDegree) q).eval 0 = 0) :
    (reflect (max p.natDegree q.natDegree) p).eval 0 ≠ 0 := by
  rw [← coeff_zero_eq_eval_zero, coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero] at h0 ⊢
  intro hp
  have hqn : q.natDegree ≠ max p.natDegree q.natDegree := fun he => by
    rw [← he] at h0
    exact hq (leadingCoeff_eq_zero.mp h0)
  have hpn : p.natDegree = max p.natDegree q.natDegree := by omega
  rw [← hpn] at hp
  have := leadingCoeff_eq_zero.mp hp
  subst this
  simp at hqn

/-- **A rational function at `∞`.** If `q ≠ 0` and `p x / q x` lies in the closed set `F` for all
large reals `x` off the zeros of `q`, then `p z / q z` tends to `F` or to `∞` as `z → ∞` in `ℂ`.
This is the hypothesis at `∞` of the pull-back lemma `Complex.condenserCap_le_mul_of_rational`.
With `n = max (deg p) (deg q)`, `p z / q z = P₁ (1 / z) / Q₁ (1 / z)` for the reflected
polynomials `P₁ = reflect n p` and `Q₁ = reflect n q`: if `Q₁ 0 ≠ 0` the limit is finite and,
being a limit along the reals, lies in `F`; otherwise `P₁ 0 ≠ 0` and the limit is `∞`. -/
theorem tendsto_eval_div_cocompact {p q : ℂ[X]} (hq : q ≠ 0) {F : Set ℂ} (hF : IsClosed F)
    (h : ∀ᶠ x : ℝ in atTop, q.eval (x : ℂ) ≠ 0 → p.eval (x : ℂ) / q.eval (x : ℂ) ∈ F) :
    Tendsto (fun z => p.eval z / q.eval z) (cocompact ℂ) (𝓝ˢ F ⊔ cocompact ℂ) := by
  set n := max p.natDegree q.natDegree
  have hq' := eventually_cocompact_eval_ne_zero hq
  have hinv : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  have heq : (fun z => (reflect n p).eval z⁻¹ / (reflect n q).eval z⁻¹) =ᶠ[cocompact ℂ]
      fun z => p.eval z / q.eval z := by
    filter_upwards [hq'] with z hz
    rw [eval_eq_eval_reflect_inv_mul (le_max_left _ _) hz.2,
      eval_eq_eval_reflect_inv_mul (le_max_right _ _) hz.2,
      mul_div_mul_right _ _ (pow_ne_zero _ hz.2)]
  by_cases h0 : (reflect n q).eval 0 = 0
  · -- the limit is `∞`
    refine (tendsto_norm_atTop_iff_cobounded.mp ?_).mono_right
      (Metric.cobounded_eq_cocompact.le.trans le_sup_right)
    have hnum : Tendsto (fun z : ℂ => ‖(reflect n p).eval z⁻¹‖) (cocompact ℂ)
        (𝓝 ‖(reflect n p).eval 0‖) :=
      (((reflect n p).continuous.tendsto 0).comp hinv).norm
    have hden : Tendsto (fun z : ℂ => ‖(reflect n q).eval z⁻¹‖) (cocompact ℂ) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa [h0] using (((reflect n q).continuous.tendsto 0).comp hinv).norm
      · filter_upwards [hq'] with z hz
        refine norm_pos_iff.mpr fun h' => hz.1 ?_
        rw [eval_eq_eval_reflect_inv_mul (le_max_right _ _) hz.2, h', zero_mul]
    refine (hnum.pos_mul_atTop (norm_pos_iff.mpr (eval_reflect_ne_zero hq h0))
      hden.inv_tendsto_nhdsGT_zero).congr' ?_
    filter_upwards [heq] with z hz
    rw [← hz, norm_div, div_eq_mul_inv, Pi.inv_apply]
  · -- the limit is finite, and lies in `F`
    set L := (reflect n p).eval 0 / (reflect n q).eval 0
    have hlim : Tendsto (fun z => p.eval z / q.eval z) (cocompact ℂ) (𝓝 L) :=
      ((((reflect n p).continuous.tendsto 0).div ((reflect n q).continuous.tendsto 0)
        h0).comp hinv).congr' heq
    have hreal : Tendsto (fun x : ℝ => (x : ℂ)) atTop (cocompact ℂ) := by
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      simpa [Complex.norm_real] using tendsto_abs_atTop_atTop
    have hL : L ∈ F := hF.mem_of_tendsto (hlim.comp hreal) (by
      filter_upwards [h, hreal.eventually hq'] with x hx hx' using hx hx'.1)
    exact hlim.mono_right ((nhds_le_nhdsSet hL).trans le_sup_left)

end Polynomial

namespace Complex

/-- Dividing two real polynomials by their `gcd` over `ℂ`: the reduced pair has no common zero and
agrees with `N / D` at each real point where `N` or `D` does not vanish. -/
private theorem exists_reduced {N D : ℝ[X]} (hD : D ≠ 0) :
    ∃ p q : ℂ[X], q ≠ 0 ∧ p.natDegree ≤ N.natDegree ∧ q.natDegree ≤ D.natDegree ∧
      (∀ z, q.eval z = 0 → p.eval z ≠ 0) ∧ ∀ x : ℝ, (N.eval x ≠ 0 ∨ D.eval x ≠ 0) →
        (q.eval (x : ℂ) = 0 ↔ D.eval x = 0) ∧
          p.eval (x : ℂ) / q.eval (x : ℂ) = ((N.eval x / D.eval x : ℝ) : ℂ) := by
  set Nc := N.map ofRealHom
  set Dc := D.map ofRealHom
  have hDc : Dc ≠ 0 := (Polynomial.map_ne_zero_iff ofRealHom.injective).mpr hD
  set g := gcd Nc Dc
  have hg : g ≠ 0 := gcd_ne_zero_of_right hDc
  have hNg : Nc = g * (Nc / g) := (EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left _ _)).symm
  have hDg : Dc = g * (Dc / g) := (EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right _ _)).symm
  have hev : ∀ (R : ℝ[X]) (x : ℝ), (R.map ofRealHom).eval (x : ℂ) = ((R.eval x : ℝ) : ℂ) :=
    fun R x => by rw [eval_map]; exact eval₂_at_apply ofRealHom x
  refine ⟨Nc / g, Dc / g, right_div_gcd_ne_zero hDc,
    (natDegree_le_natDegree (degree_div_le _ _)).trans natDegree_map_le,
    (natDegree_le_natDegree (degree_div_le _ _)).trans natDegree_map_le, fun z hq hp => ?_,
    fun x hx => ?_⟩
  · obtain ⟨a, b, hab⟩ := isCoprime_div_gcd_div_gcd (p := Nc) hDc
    have := congrArg (eval z) hab
    change eval z (a * (Nc / g) + b * (Dc / g)) = eval z 1 at this
    simp [hp, hq] at this
  · have hNx : Nc.eval (x : ℂ) = g.eval (x : ℂ) * (Nc / g).eval (x : ℂ) := by
      rw [← eval_mul, ← hNg]
    have hDx : Dc.eval (x : ℂ) = g.eval (x : ℂ) * (Dc / g).eval (x : ℂ) := by
      rw [← eval_mul, ← hDg]
    rw [hev] at hNx hDx
    have hgx : g.eval (x : ℂ) ≠ 0 := fun h0 => by
      rw [h0, zero_mul, ofReal_eq_zero] at hNx hDx
      rcases hx with hx | hx
      · exact hx hNx
      · exact hx hDx
    refine ⟨?_, ?_⟩
    · rw [← ofReal_eq_zero, hDx, mul_eq_zero, or_iff_right hgx]
    · rw [ofReal_div, hNx, hDx, mul_div_mul_left _ _ hgx]

/-- **A real-rational map of two-slit rings.** Let `N` and `D ≠ 0` be real polynomials of degree at
most `d`. If `N / D` maps `[0, s]` into `[0, s']` (with no zero of `D` there), maps `[1, ∞)` into
`[1, ∞]` (`D x = 0` being allowed only where `N x ≠ 0`), and `s' < 1`, then
`twoSlitCap s ≤ d * twoSlitCap s'`. The common zeros of `N` and `D` are cancelled over `ℂ`; the
behaviour at `∞` follows from that on `[1, ∞)` (`Polynomial.tendsto_eval_div_cocompact`). -/
theorem twoSlitCap_le_mul_of_eval_div {N D : ℝ[X]} {d : ℕ} {s s' : ℝ} (hD : D ≠ 0)
    (hN : N.natDegree ≤ d) (hDd : D.natDegree ≤ d) (hs : 0 ≤ s) (hs' : s' < 1)
    (hE : ∀ x ∈ Icc 0 s, D.eval x ≠ 0 ∧ N.eval x / D.eval x ∈ Icc 0 s')
    (hF : ∀ x, 1 ≤ x → D.eval x ≠ 0 → 1 ≤ N.eval x / D.eval x)
    (hpole : ∀ x, 1 ≤ x → D.eval x = 0 → N.eval x ≠ 0) :
    twoSlitCap s ≤ d * twoSlitCap s' := by
  obtain ⟨p, q, hq0, hpN, hqD, hpq, hval⟩ := exists_reduced (N := N) hD
  have hval' : ∀ x : ℝ, 1 ≤ x → (q.eval (x : ℂ) = 0 ↔ D.eval x = 0) ∧
      (D.eval x ≠ 0 → p.eval (x : ℂ) / q.eval (x : ℂ) = ((N.eval x / D.eval x : ℝ) : ℂ)) :=
    fun x hx => by
      by_cases hDx : D.eval x = 0
      · exact ⟨(hval x (Or.inl (hpole x hx hDx))).1, fun h => absurd hDx h⟩
      · exact ⟨(hval x (Or.inr hDx)).1, fun _ => (hval x (Or.inr hDx)).2⟩
  have hnc : ∀ w : ℂ, p - C w * q ≠ 0 := by
    intro w hw
    have hpw : ∀ z, p.eval z = w * q.eval z := fun z => by
      simpa [sub_eq_zero] using congrArg (eval z) hw
    have h0 := hval 0 (Or.inr (hE 0 ⟨le_rfl, hs⟩).1)
    have hq0' : q.eval ((0 : ℝ) : ℂ) ≠ 0 := fun h => (hE 0 ⟨le_rfl, hs⟩).1 (h0.1.mp h)
    rw [hpw, mul_div_cancel_right₀ _ hq0'] at h0
    obtain ⟨h1, h1'⟩ := hval' 1 le_rfl
    by_cases hD1 : D.eval 1 = 0
    · exact hpq _ (h1.mpr hD1) (by rw [hpw, h1.mpr hD1, mul_zero])
    have hq1 : q.eval ((1 : ℝ) : ℂ) ≠ 0 := fun h => hD1 (h1.mp h)
    have h1'' := h1' hD1
    rw [hpw, mul_div_cancel_right₀ _ hq1, h0.2, ofReal_inj] at h1''
    have := (hE 0 ⟨le_rfl, hs⟩).2.2
    have := hF 1 le_rfl hD1
    linarith
  have hmul := condenserCap_le_mul_of_rational (E := ((↑) : ℝ → ℂ) '' Icc 0 s')
    (F := ((↑) : ℝ → ℂ) '' Ici 1) (E' := ((↑) : ℝ → ℂ) '' Icc 0 s)
    (F' := ((↑) : ℝ → ℂ) '' Ici 1) hq0 (hpN.trans hN) (hqD.trans hDd) hnc hpq ?_ ?_ ?_
  · exact hmul
  · rintro _ ⟨x, hx, rfl⟩
    have h := hval x (Or.inr (hE x hx).1)
    exact ⟨fun h0 => (hE x hx).1 (h.1.mp h0), h.2 ▸ mem_image_of_mem _ (hE x hx).2⟩
  · rintro _ ⟨x, hx, rfl⟩
    by_cases hDx : D.eval x = 0
    · exact Or.inl ((hval' x hx).1.mpr hDx)
    · exact Or.inr ((hval' x hx).2 hDx ▸ mem_image_of_mem _ (hF x hx hDx))
  · refine tendsto_eval_div_cocompact hq0
      (isometry_ofReal.isClosedEmbedding.isClosedMap _ isClosed_Ici) ?_
    filter_upwards [eventually_ge_atTop 1] with x hx hqx
    have hDx : D.eval x ≠ 0 := fun h => hqx ((hval' x hx).1.mpr h)
    exact (hval' x hx).2 hDx ▸ mem_image_of_mem _ (hF x hx hDx)

/-- A real-rational transfer function `P / Q` meets the **two-band gain specification** with
passband `[0, wp]`, stopband `[ws, ∞)`, passband ratio `L` and stopband ratio `M` about the
reference level `c`: `Q (i ω) ≠ 0` on both bands, `c / L ≤ G ω ≤ c` on the passband and
`G ω ≤ c / M` on the stopband, for the squared gain `G = gainSq P Q`. In decibels, a ripple of
`r` dB and an attenuation of `a` dB are `L = 10 ^ (r / 10)` and `M = 10 ^ (a / 10)`. -/
structure MeetsGainSpec (P Q : ℝ[X]) (wp ws L M c : ℝ) : Prop where
  /-- On the passband, `H` has no pole and `c / L ≤ G ≤ c`. -/
  pass : ∀ ω ∈ Icc 0 wp, aeval ((ω : ℂ) * I) Q ≠ 0 ∧ c / L ≤ gainSq P Q ω ∧ gainSq P Q ω ≤ c
  /-- On the stopband, `H` has no pole and `G ≤ c / M`. -/
  stop : ∀ ω ∈ Ici ws, aeval ((ω : ℂ) * I) Q ≠ 0 ∧ gainSq P Q ω ≤ c / M

/-- A specification with a nonempty passband has passband ratio `L ≥ 1`. -/
theorem MeetsGainSpec.one_le {P Q : ℝ[X]} {wp ws L M c : ℝ} (h : MeetsGainSpec P Q wp ws L M c)
    (hc : 0 < c) (hwp : 0 ≤ wp) (hL : 0 < L) : 1 ≤ L := by
  obtain ⟨-, h1, h2⟩ := h.pass 0 ⟨le_rfl, hwp⟩
  have := h1.trans h2
  rwa [div_le_iff₀ hL, le_mul_iff_one_le_right hc] at this

/-- The gain specification in the variable `y = (ω / ws) ^ 2`, for `A` and `B` the squared
magnitudes of `P` and `Q` at `ω = ws √y`. -/
private theorem MeetsGainSpec.bands {P Q : ℝ[X]} {wp ws L M c : ℝ}
    (h : MeetsGainSpec P Q wp ws L M c) (hwp : 0 ≤ wp) (hws : 0 < ws) :
    let A := P.magSq.comp (C (ws ^ 2) * X)
    let B := Q.magSq.comp (C (ws ^ 2) * X)
    (∀ y ∈ Icc 0 ((wp / ws) ^ 2),
      0 < B.eval y ∧ c / L ≤ A.eval y / B.eval y ∧ A.eval y / B.eval y ≤ c) ∧
    (∀ y, 1 ≤ y → 0 < B.eval y ∧ A.eval y / B.eval y ≤ c / M) ∧ ∀ y, 0 ≤ y → 0 ≤ A.eval y := by
  intro A B
  set S : ℝ[X] := C (ws ^ 2) * X
  have hev : ∀ (R : ℝ[X]) (y : ℝ), 0 ≤ y →
      (R.magSq.comp S).eval y = ‖aeval (((ws * √y : ℝ) : ℂ) * I) R‖ ^ 2 := fun R y hy => by
    rw [eval_comp, eval_mul, eval_C, eval_X, ← eval_magSq, mul_pow, Real.sq_sqrt hy]
  have hG : ∀ y, 0 ≤ y → gainSq P Q (ws * √y) = A.eval y / B.eval y := fun y hy => by
    rw [hev P y hy, hev Q y hy, gainSq]
  have hB : ∀ y, 0 ≤ y → aeval (((ws * √y : ℝ) : ℂ) * I) Q ≠ 0 → 0 < B.eval y :=
    fun y hy hQy => by rw [hev Q y hy]; positivity
  have hA : ∀ y, 0 ≤ y → 0 ≤ A.eval y := fun y hy => by rw [hev P y hy]; positivity
  have hpass : ∀ y ∈ Icc 0 ((wp / ws) ^ 2),
      0 < B.eval y ∧ c / L ≤ A.eval y / B.eval y ∧ A.eval y / B.eval y ≤ c := fun y hy => by
    have hω : ws * √y ∈ Icc 0 wp := by
      refine ⟨by positivity, ?_⟩
      have := Real.sqrt_le_sqrt hy.2
      rw [Real.sqrt_sq (div_nonneg hwp hws.le)] at this
      calc ws * √y ≤ ws * (wp / ws) := by gcongr
        _ = wp := by field_simp
    obtain ⟨hQy, h1, h2⟩ := h.pass _ hω
    rw [hG y hy.1] at h1 h2
    exact ⟨hB y hy.1 hQy, h1, h2⟩
  have hstop : ∀ y, 1 ≤ y → 0 < B.eval y ∧ A.eval y / B.eval y ≤ c / M := fun y hy => by
    have hω : ws * √y ∈ Ici ws :=
      le_mul_of_one_le_right hws.le (Real.one_le_sqrt.mpr hy)
    obtain ⟨hQy, h1⟩ := h.stop _ hω
    rw [hG y (by linarith)] at h1
    exact ⟨hB y (by linarith) hQy, h1⟩
  exact ⟨hpass, hstop, hA⟩

/-- **The reduction of a filter to two-slit rings** (Lemma 1 of the proof for #10482,
milestone 6). If `P / Q` meets the gain specification with reference level `c > 0`, band edges
`0 ≤ wp` and `0 < ws`, and ratios `0 < L < M`, and `P` and `Q` have degree at most `d`, then
`twoSlitCap ((wp / ws) ^ 2) ≤ d * twoSlitCap ((L - 1) / (M - 1))`. The map is
`u = (c / G - 1) / (M - 1)` in the variable `x = (ω / ws) ^ 2`. -/
theorem twoSlitCap_le_mul_of_meetsGainSpec {P Q : ℝ[X]} {wp ws L M c : ℝ} {d : ℕ}
    (h : MeetsGainSpec P Q wp ws L M c) (hc : 0 < c) (hwp : 0 ≤ wp) (hws : 0 < ws) (hL : 0 < L)
    (hLM : L < M) (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d) :
    twoSlitCap ((wp / ws) ^ 2) ≤ d * twoSlitCap ((L - 1) / (M - 1)) := by
  have hL1 := h.one_le hc hwp hL
  have hM1 : 0 < M - 1 := by linarith
  obtain ⟨hpass, hstop, hA⟩ := h.bands hwp hws
  set S : ℝ[X] := C (ws ^ 2) * X
  set A := P.magSq.comp S
  set B := Q.magSq.comp S
  have hdeg : ∀ R : ℝ[X], (R.magSq.comp S).natDegree ≤ R.natDegree := fun R =>
    natDegree_comp_le.trans (by
      have := natDegree_magSq_le R
      have : S.natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
      nlinarith)
  refine twoSlitCap_le_mul_of_eval_div (N := C c * B - A) (D := C (M - 1) * A) ?_
    ((natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans
      ((hdeg Q).trans hQ)) ((hdeg P).trans hP)))
    ((natDegree_C_mul_le _ _).trans ((hdeg P).trans hP)) (by positivity)
    ((div_lt_one hM1).mpr (by linarith)) ?_ ?_ ?_
  · obtain ⟨hB0, h1, -⟩ := hpass 0 ⟨le_rfl, by positivity⟩
    intro h0
    have := congrArg (eval 0) h0
    rw [eval_mul, eval_C, eval_zero, mul_eq_zero, or_iff_right hM1.ne'] at this
    rw [this, zero_div] at h1
    exact absurd h1 (not_le.mpr (div_pos hc hL))
  · intro y hy
    obtain ⟨hB0, h1, h2⟩ := hpass y hy
    have hA0 : 0 < A.eval y := by
      have := (div_pos hc hL).trans_le h1
      exact (div_pos_iff_of_pos_right hB0).mp this
    rw [div_le_div_iff₀ hL hB0] at h1
    rw [div_le_iff₀ hB0] at h2
    simp only [eval_sub, eval_mul, eval_C]
    refine ⟨by positivity, div_nonneg (by linarith) (by positivity), ?_⟩
    rw [div_le_div_iff₀ (by positivity) hM1]
    nlinarith
  · intro y hy hD
    obtain ⟨hB0, h1⟩ := hstop y hy
    simp only [eval_sub, eval_mul, eval_C] at hD ⊢
    have hA0 : 0 < A.eval y :=
      lt_of_le_of_ne (hA y (by linarith)) (fun h => hD (by rw [← h, mul_zero]))
    rw [div_le_div_iff₀ hB0 (by linarith)] at h1
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  · intro y hy hD h0
    simp only [eval_sub, eval_mul, eval_C, mul_eq_zero, hM1.ne', false_or] at hD h0
    rw [hD, sub_zero] at h0
    exact (mul_pos hc (hstop y hy).1).ne' h0

/-- A **Landen certificate** for `Complex.landenCertOk`: an up-chain for the source ring, a
down-chain and annulus parameter for the target ring, the grid and number of squarings of the
`exp` upper bounds, lower bounds on the two logarithms, and an upper bound on `π`. -/
structure LandenCert where
  /-- The up-chain parameters, for a lower bound on the capacity of the source ring. -/
  up : List ℚ
  /-- The down-chain parameters, for an upper bound on the capacity of the target ring. -/
  down : List ℚ
  /-- The annulus parameter that ends the down-chain. -/
  annulus : ℚ
  /-- The rounding grid `1 / grid` of the `exp` upper bounds. -/
  grid : ℕ
  /-- The number of squarings in the `exp` upper bounds. -/
  squarings : ℕ
  /-- A lower bound on `log ((1 + e) / (1 - e))` at the end `e` of the up-chain. -/
  logUp : ℚ
  /-- A lower bound on `log (1 / annulus)`. -/
  logDown : ℚ
  /-- An upper bound on `π`, at least `3.141593`. -/
  piUpper : ℚ
deriving Repr

/-- **The filter certificate check.** For rational band edges `wp`, `ws`, a rational upper bound
`e2` on the passband ratio minus one and a rational lower bound `a2` on the stopband ratio, it
checks `0 ≤ wp`, `0 < ws`, `0 ≤ e2 < a2 - 1`, and the Landen certificate refuting
`twoSlitCap ((wp / ws) ^ 2) ≤ d * twoSlitCap (e2 / (a2 - 1))`. -/
def filterCertOk (wp ws e2 a2 : ℚ) (d : ℕ) (cert : LandenCert) : Bool :=
  decide (0 ≤ wp) && decide (0 < ws) && decide (0 ≤ e2) && decide (e2 < a2 - 1) &&
    landenCertOk ((wp / ws) ^ 2) (e2 / (a2 - 1)) d cert.up cert.down cert.annulus cert.grid
      cert.squarings cert.logUp cert.logDown cert.piUpper

/-- **The certified lower bound on the order of a filter.** If `filterCertOk wp ws e2 a2 d cert`
holds, then every real-rational `P / Q` meeting the gain specification with passband `[0, wp]`,
stopband `[ws, ∞)`, a reference level `c > 0`, a passband ratio `0 < L ≤ 1 + e2` and a stopband
ratio `M ≥ a2` has `max (deg P) (deg Q) > d`. -/
theorem lt_max_natDegree_of_filterCertOk {P Q : ℝ[X]} {wp ws e2 a2 : ℚ} {L M c : ℝ} {d : ℕ}
    {cert : LandenCert} (hcert : filterCertOk wp ws e2 a2 d cert = true)
    (h : MeetsGainSpec P Q wp ws L M c) (hc : 0 < c) (hL : 0 < L) (hLe : L ≤ 1 + e2)
    (hM : a2 ≤ M) : d < max P.natDegree Q.natDegree := by
  simp only [filterCertOk, Bool.and_eq_true, decide_eq_true_eq] at hcert
  obtain ⟨⟨⟨⟨hwp, hws⟩, he0⟩, hea⟩, hok⟩ := hcert
  have hwp' : (0 : ℝ) ≤ wp := by exact_mod_cast hwp
  have hws' : (0 : ℝ) < ws := by exact_mod_cast hws
  have hea' : (e2 : ℝ) < a2 - 1 := by exact_mod_cast hea
  have hL1 := h.one_le hc hwp' hL
  by_contra hle
  rw [not_lt] at hle
  have hcap := twoSlitCap_le_mul_of_meetsGainSpec h hc hwp' hws' hL (by linarith)
    (le_of_max_le_left hle) (le_of_max_le_right hle)
  refine not_twoSlitCap_le_mul hok ?_
  have hmono : (L - 1) / (M - 1) ≤ (e2 : ℝ) / (a2 - 1) := by
    calc (L - 1) / (M - 1) ≤ (L - 1) / (a2 - 1) :=
          div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
      _ ≤ e2 / (a2 - 1) := div_le_div_of_nonneg_right (by linarith) (by linarith)
  push_cast
  exact hcap.trans (by gcongr; exact twoSlitCap_mono hmono)

end Complex

namespace Real

/-- **A rational upper bound on a decibel ratio.** If `x ^ m ≤ q ^ n`, then `x ^ (m / n) ≤ q`; for
instance `10 ^ (1 / 10) ≤ q` (the power ratio of `1` dB) follows from `10 ≤ q ^ 10`. -/
theorem rpow_div_le_of_pow_le {x q : ℝ} {m n : ℕ} (hx : 0 ≤ x) (hq : 0 ≤ q) (hn : n ≠ 0)
    (h : x ^ m ≤ q ^ n) : x ^ ((m : ℝ) / n) ≤ q := by
  rw [div_eq_mul_inv, rpow_mul hx, rpow_natCast]
  calc (x ^ m) ^ (n⁻¹ : ℝ) ≤ (q ^ n) ^ (n⁻¹ : ℝ) :=
        rpow_le_rpow (by positivity) h (by positivity)
    _ = q := pow_rpow_inv_natCast hq hn

/-- **A rational lower bound on a decibel ratio.** If `q ^ n ≤ x ^ m` and `0 ≤ q`, then
`q ≤ x ^ (m / n)`. -/
theorem le_rpow_div_of_pow_le {x q : ℝ} {m n : ℕ} (hx : 0 ≤ x) (hq : 0 ≤ q) (hn : n ≠ 0)
    (h : q ^ n ≤ x ^ m) : q ≤ x ^ ((m : ℝ) / n) := by
  rw [div_eq_mul_inv, rpow_mul hx, rpow_natCast]
  calc q = (q ^ n) ^ (n⁻¹ : ℝ) := (pow_rpow_inv_natCast hq hn).symm
    _ ≤ (x ^ m) ^ (n⁻¹ : ℝ) := rpow_le_rpow (by positivity) h (by positivity)

end Real
