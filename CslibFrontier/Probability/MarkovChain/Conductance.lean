/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MarkovChain.Spectral
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conductance, Lawler–Sokal Cheeger inequality, and Markov expander mixing

For a finite Markov chain `P : MarkovChain S` and a reference distribution `π : PMF S`, the
**ergodic flow** (stationary edge flow) from `A` to `B` is
`Q(A, B) = ∑ x ∈ A, ∑ y ∈ B, π(x) P(x, y)` (`edgeFlow`, [LevinPeres2017], Section 7.2, `(7.5)`),
and the **conductance** (or **bottleneck ratio**) is
`Φ_* = inf { Q(A, Aᶜ) / π(A) | 0 < π(A) ≤ 1 / 2 }` (`conductance`, [LevinPeres2017], Section 7.2,
`(7.7)`, p. 89, and Section 13.2.2, p. 183; [LawlerSokal1988]; [SinclairJerrum1989]), with
convention `0` when `π` is a point mass. Zero-mass states (`π(x) = 0`) are supported cleanly
throughout, so degree-weighted walks on graphs with isolated vertices satisfy the same theorems
without positivity hypotheses.

For any finite reversible Markov chain `hrev : P.IsReversible π`:

1. **Easy half of Cheeger's inequality**: applying the Poincaré inequality to indicator functions
   yields the one-sided cut bound `γ · π(A) · (1 - π(A)) ≤ Q(A, Aᶜ)`
   (`IsReversible.spectralGap_mul_le_edgeFlow`) and hence `γ ≤ 2 Φ_*`
   (`IsReversible.spectralGap_le_two_mul_conductance`, [LevinPeres2017], Section 13.2.2,
   Theorem 13.10, `(13.6)`, p. 183; [LawlerSokal1988]; [SinclairJerrum1989]).
2. **Sweep-cut rounding and hard half of Cheeger's inequality**: splitting any `π`-mean-zero
   function at a `π`-weighted median, peeling level sets of `φ²` on `π.support`, and applying
   Cauchy–Schwarz produces an explicit threshold sweep cut `A` (`0 < π(A) ≤ 1 / 2`) with
   `1 - √(1 - (Q(A, Aᶜ) / π(A))²) ≤ 𝓔(f) / Var_π(f)` (`IsReversible.exists_sweep_cut_le`,
   generalizing [Chung1997], §2.3, pp. 26–28, to arbitrary reversible chains). Taking the infimum
   over `f` yields the strengthened quadratic bound `1 - √(1 - Φ_*²) ≤ γ`
   (`IsReversible.one_sub_sqrt_one_sub_conductance_sq_le_spectralGap`; cf. the proof of
   [LevinPeres2017], Theorem 13.10, p. 185, and [Chung1997], Theorem 2.3, p. 27;
   [LawlerSokal1988]; [SinclairJerrum1989]) and hence Cheeger's lower bound `Φ_*² / 2 ≤ γ`
   (`IsReversible.conductance_sq_div_two_le_spectralGap`, [LevinPeres2017], Section 13.2.2,
   Theorem 13.10, `(13.6)`, p. 183; [LawlerSokal1988]; [SinclairJerrum1989]), strict when
   `0 < Φ_*` (`IsReversible.conductance_sq_div_two_lt_spectralGap`), together with the resulting
   lazy conductance mixing-time bound (`IsReversible.mixingTime_lazy_le_of_conductance_pos`).
3. **Stationary / reversible expander mixing**: for any `π`-stationary chain and `t : ℕ`,
   `|Q_{P^t}(A, B) - π(A) π(B)| ≤ λ_*^t √(π(A)(1 - π(A)) π(B)(1 - π(B)))`
   (`IsStationary.abs_edgeFlow_pow_sub_le`, `IsStationary.abs_edgeFlow_sub_le`).
4. **Reversible walks from symmetric edge conductances**: `ofSymmetricWeights` and
   `stationaryOfWeights` build a reversible Markov chain from any symmetric nonnegative edge
   weights `c(x, y)` dominated by vertex weights `w(x) ≥ ∑_y c(x, y)` with `∑_x w(x) > 0`,
   placing the excess `w(x) - ∑_y c(x, y)` on a holding self-loop. Specializing the theorems here
   unifies normalized graph Cheeger, combinatorial graph Cheeger, and regular-multigraph Cheeger.

## Main definitions

* `Cslib.Probability.MarkovChain.edgeFlow`: stationary edge flow `Q(A, B)`.
* `Cslib.Probability.MarkovChain.conductance`: bottleneck ratio / conductance `Φ_*`.
* `Cslib.Probability.MarkovChain.stationaryOfWeights`,
  `Cslib.Probability.MarkovChain.ofSymmetricWeights`: reversible Markov chain induced by symmetric
  edge conductances `c(x, y)` and vertex weights `w(x) ≥ ∑_y c(x, y)`.

## Main results

* `Cslib.Probability.MarkovChain.IsReversible.spectralGap_mul_le_edgeFlow`,
  `Cslib.Probability.MarkovChain.IsReversible.spectralGap_le_two_mul_conductance`: easy half of
  Cheeger's inequality (`γ ≤ 2 Φ_*`).
* `Cslib.Probability.MarkovChain.IsReversible.exists_sweep_cut_le`: explicit threshold sweep-cut
  rounding for any `π`-mean-zero function of positive `ℓ²(π)` norm.
* `Cslib.Probability.MarkovChain.IsReversible.one_sub_sqrt_one_sub_conductance_sq_le_spectralGap`,
  `Cslib.Probability.MarkovChain.IsReversible.conductance_sq_div_two_le_spectralGap`,
  `Cslib.Probability.MarkovChain.IsReversible.conductance_sq_div_two_lt_spectralGap`: hard half of
  Cheeger's inequality (`Φ_*² / 2 ≤ 1 - √(1 - Φ_*²) ≤ γ`).
* `Cslib.Probability.MarkovChain.IsReversible.mixingTime_lazy_le_of_conductance_pos`: lazy mixing
  time bounded in terms of `4 / Φ_*²`.
* `Cslib.Probability.MarkovChain.IsStationary.abs_edgeFlow_pow_sub_le`,
  `Cslib.Probability.MarkovChain.IsStationary.abs_edgeFlow_sub_le`: Markov-chain expander mixing.
* `Cslib.Probability.MarkovChain.isReversible_ofSymmetricWeights`,
  `Cslib.Probability.MarkovChain.edgeFlow_ofSymmetricWeights_of_disjoint`,
  `Cslib.Probability.MarkovChain.dirichletForm_ofSymmetricWeights`: reversibility, disjoint-set
  edge flow, and Dirichlet form of `ofSymmetricWeights`.

## References

* [F. R. K. Chung, *Spectral Graph Theory*][Chung1997], §2.3 (pp. 26–28, Theorem 2.3).
* [G. F. Lawler and A. D. Sokal, *Bounds on the L² Spectrum for Markov Chains and Markov
  Processes: A Generalization of Cheeger's Inequality*][LawlerSokal1988].
* [A. Sinclair and M. Jerrum, *Approximate Counting, Uniform Generation and Rapidly Mixing Markov
  Chains*][SinclairJerrum1989].
* [D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*][LevinPeres2017], Sections 7.2
  (`(7.5)`, `(7.7)`, p. 89), 12.2 (Theorem 12.4, p. 163), 13.2.1, and 13.2.2 (Theorem 13.10,
  `(13.6)`, pp. 183–185).
-/

public section

open scoped BigOperators ENNReal Cslib.Probability.PMF

namespace Cslib.Probability.MarkovChain

open Finset Cslib.Probability.PMF

variable {S : Type*}

/-! ### Ergodic flow `Q(A, B)` and conductance `Φ_*` -/

/-- The **ergodic flow** (stationary edge flow) `Q(A, B) = ∑ x ∈ A, ∑ y ∈ B, π(x) P(x, y)`
([LevinPeres2017], Section 7.2, `(7.5)`). -/
noncomputable def edgeFlow (P : MarkovChain S) (π : PMF S) (A B : Finset S) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ B, (π x).toReal * (P x y).toReal

theorem edgeFlow_eq_sum (P : MarkovChain S) (π : PMF S) (A B : Finset S) :
    P.edgeFlow π A B = ∑ x ∈ A, ∑ y ∈ B, (π x).toReal * (P x y).toReal := by
  rfl

theorem edgeFlow_nonneg (P : MarkovChain S) (π : PMF S) (A B : Finset S) :
    0 ≤ P.edgeFlow π A B :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

theorem edgeFlow_univ_right [Fintype S] (P : MarkovChain S) (π : PMF S) (A : Finset S) :
    P.edgeFlow π A univ = ∑ x ∈ A, (π x).toReal := by
  rw [edgeFlow_eq_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum, sum_toReal, mul_one]

/-- Under detailed balance, ergodic flow is symmetric: `Q(A, B) = Q(B, A)`. -/
theorem IsReversible.edgeFlow_comm {P : MarkovChain S} {π : PMF S}
    (hrev : P.IsReversible π) (A B : Finset S) :
    P.edgeFlow π A B = P.edgeFlow π B A := by
  rw [edgeFlow_eq_sum, edgeFlow_eq_sum, sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => hrev.toReal_mul_eq x y

theorem edgeFlow_add_compl_right [Fintype S] [DecidableEq S] (P : MarkovChain S) (π : PMF S)
    (A B : Finset S) :
    P.edgeFlow π A B + P.edgeFlow π A Bᶜ = ∑ x ∈ A, (π x).toReal := by
  rw [edgeFlow_eq_sum, edgeFlow_eq_sum, ← sum_add_distrib]
  refine (sum_congr rfl fun x _ => sum_add_sum_compl B _).trans ?_
  exact P.edgeFlow_univ_right π A

theorem edgeFlow_le_sum (P : MarkovChain S) (π : PMF S) (A B : Finset S) :
    P.edgeFlow π A B ≤ ∑ x ∈ A, (π x).toReal := by
  rw [edgeFlow_eq_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sum]
  refine mul_le_of_le_one_right ENNReal.toReal_nonneg ?_
  calc ∑ y ∈ B, (P x y).toReal
      ≤ ∑' y, (P x y).toReal := (summable_toReal (P x)).sum_le_tsum B fun _ _ =>
        ENNReal.toReal_nonneg
    _ = 1 := tsum_toReal (P x)

/-- Passing to the lazy chain halves ergodic flow `Q(A, B)` between disjoint sets `A` and `B`. -/
theorem edgeFlow_lazy_of_disjoint (P : MarkovChain S) (π : PMF S) {A B : Finset S}
    (hAB : Disjoint A B) :
    P.lazy.edgeFlow π A B = P.edgeFlow π A B / 2 := by
  rw [edgeFlow_eq_sum, edgeFlow_eq_sum, sum_div]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_div]
  refine sum_congr rfl fun y hy => ?_
  have hxy : x ≠ y := fun h => Finset.disjoint_left.1 hAB hx (h ▸ hy)
  rw [lazy_apply_of_ne P hxy, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

variable [Fintype S]

/-- For a reversible chain, the Dirichlet form of the indicator `1_A` equals the cut flow
`Q(A, Aᶜ)`. -/
theorem IsReversible.dirichletForm_indicator [DecidableEq S] {P : MarkovChain S} {π : PMF S}
    (hrev : P.IsReversible π) (A : Finset S) :
    P.dirichletForm π (fun x => if x ∈ A then (1 : ℝ) else 0) = P.edgeFlow π A Aᶜ := by
  have hflow_ite (B C : Finset S) :
      ∑ x, ∑ y, (π x).toReal * (P x y).toReal * (if x ∈ B ∧ y ∈ C then (1 : ℝ) else 0) =
        P.edgeFlow π B C := by
    rw [edgeFlow_eq_sum]
    simp [mul_ite, ite_and, sum_ite_mem]
  have hsplit : ∑ x, ∑ y, (π x).toReal * (P x y).toReal *
      ((if x ∈ A then (1 : ℝ) else 0) - if y ∈ A then 1 else 0) ^ 2 =
      P.edgeFlow π A Aᶜ + P.edgeFlow π Aᶜ A := by
    rw [← hflow_ite A Aᶜ, ← hflow_ite Aᶜ A]
    simp_rw [← sum_add_distrib, ← mul_add]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [hx, hy]
  rw [dirichletForm_eq_sum, hsplit, hrev.edgeFlow_comm Aᶜ A]
  ring

/-- The **conductance** (or **bottleneck ratio**) `Φ_*` of `(P, π)` ([LevinPeres2017],
Section 7.2, `(7.7)`, p. 89, and Section 13.2.2, p. 183; [LawlerSokal1988]; [SinclairJerrum1989]):
the infimum of `Q(A, Aᶜ) / π(A)` over all cuts `A` with `0 < π(A) ≤ 1 / 2`, or `0` when no such cut
exists. -/
noncomputable def conductance [DecidableEq S] (P : MarkovChain S) (π : PMF S) : ℝ :=
  ⨅ A : {A : Finset S // 0 < (∑ x ∈ A, (π x).toReal) ∧ (∑ x ∈ A, (π x).toReal) ≤ 1 / 2},
    P.edgeFlow π A.val A.valᶜ / ∑ x ∈ A.val, (π x).toReal

theorem conductance_eq_iInf [DecidableEq S] (P : MarkovChain S) (π : PMF S) :
    P.conductance π =
      ⨅ A : {A : Finset S // 0 < (∑ x ∈ A, (π x).toReal) ∧ (∑ x ∈ A, (π x).toReal) ≤ 1 / 2},
        P.edgeFlow π A.val A.valᶜ / ∑ x ∈ A.val, (π x).toReal := by
  rfl

theorem conductance_nonneg [DecidableEq S] (P : MarkovChain S) (π : PMF S) :
    0 ≤ P.conductance π :=
  Real.iInf_nonneg fun A => div_nonneg (P.edgeFlow_nonneg π A.val A.valᶜ) A.property.1.le

private theorem bddBelow_conductance [DecidableEq S] (P : MarkovChain S) (π : PMF S) :
    BddBelow (Set.range fun A : {A : Finset S //
        0 < (∑ x ∈ A, (π x).toReal) ∧ (∑ x ∈ A, (π x).toReal) ≤ 1 / 2} =>
      P.edgeFlow π A.val A.valᶜ / ∑ x ∈ A.val, (π x).toReal) :=
  ⟨0, by rintro _ ⟨A, rfl⟩; exact div_nonneg (P.edgeFlow_nonneg π A.val A.valᶜ) A.property.1.le⟩

theorem conductance_mul_le [DecidableEq S] (P : MarkovChain S) (π : PMF S) {A : Finset S}
    (hA : (∑ x ∈ A, (π x).toReal) ≤ 1 / 2) :
    P.conductance π * (∑ x ∈ A, (π x).toReal) ≤ P.edgeFlow π A Aᶜ := by
  have hnn : 0 ≤ ∑ x ∈ A, (π x).toReal := sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  rcases hnn.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    exact P.edgeFlow_nonneg π A Aᶜ
  · rw [← le_div_iff₀ hpos]
    exact ciInf_le (P.bddBelow_conductance π) ⟨A, hpos, hA⟩

theorem conductance_le_one [DecidableEq S] (P : MarkovChain S) (π : PMF S) :
    P.conductance π ≤ 1 := by
  by_cases hne : Nonempty {A : Finset S //
      0 < (∑ x ∈ A, (π x).toReal) ∧ (∑ x ∈ A, (π x).toReal) ≤ 1 / 2}
  · obtain ⟨A⟩ := hne
    exact (ciInf_le (P.bddBelow_conductance π) A).trans
      ((div_le_one A.property.1).mpr (P.edgeFlow_le_sum π A.val A.valᶜ))
  · have : IsEmpty {A : Finset S //
        0 < (∑ x ∈ A, (π x).toReal) ∧ (∑ x ∈ A, (π x).toReal) ≤ 1 / 2} :=
      not_nonempty_iff.mp hne
    rw [conductance, Real.iInf_of_isEmpty]
    exact zero_le_one

omit [Fintype S] in
private theorem nonempty_validCut_of_support_nontrivial {π : PMF S}
    (hπ : π.support.Nontrivial) :
    Nonempty {A : Finset S // 0 < (∑ x ∈ A, (π x).toReal) ∧ (∑ x ∈ A, (π x).toReal) ≤ 1 / 2} := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := hπ
  have ha_pos : 0 < (π a).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff π a).1 ha) (π.apply_ne_top a)
  have hb_pos : 0 < (π b).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff π b).1 hb) (π.apply_ne_top b)
  have hpair : (π a).toReal + (π b).toReal ≤ 1 := by
    calc (π a).toReal + (π b).toReal
        = ∑ x ∈ ({a, b} : Finset S), (π x).toReal :=
          (sum_pair (f := fun x => (π x).toReal) hab).symm
      _ ≤ ∑' x, (π x).toReal :=
          (summable_toReal π).sum_le_tsum ({a, b} : Finset S) fun _ _ => ENNReal.toReal_nonneg
      _ = 1 := tsum_toReal π
  rcases le_total (π a).toReal (π b).toReal with hle | hle
  · exact ⟨⟨{a}, by simpa using ha_pos, by rw [sum_singleton]; linarith⟩⟩
  · exact ⟨⟨{b}, by simpa using hb_pos, by rw [sum_singleton]; linarith⟩⟩

omit [Fintype S] in
private theorem isEmpty_validCut_of_support_subsingleton {π : PMF S}
    (hπ : π.support.Subsingleton) :
    IsEmpty {A : Finset S // 0 < (∑ x ∈ A, (π x).toReal) ∧ (∑ x ∈ A, (π x).toReal) ≤ 1 / 2} := by
  classical
  refine ⟨fun ⟨A, hpos, hhalf⟩ => ?_⟩
  obtain ⟨x₀, hx₀⟩ := π.support_nonempty
  have hzero : ∀ x, x ≠ x₀ → (π x).toReal = 0 := fun x hx => by
    have hnot : x ∉ π.support := fun hmem => hx (hπ hmem hx₀)
    have hpx : π x = 0 := not_not.1 ((PMF.mem_support_iff π x).not.1 hnot)
    rw [hpx, ENNReal.toReal_zero]
  have hx₀_eq : (π x₀).toReal = 1 := by
    have h1 := tsum_toReal π
    rw [tsum_eq_single x₀ fun x hx => hzero x hx] at h1
    exact h1
  by_cases hmem : x₀ ∈ A
  · have hA1 : ∑ x ∈ A, (π x).toReal = 1 := by
      rw [← add_sum_erase _ _ hmem, sum_eq_zero fun x hx => hzero x (ne_of_mem_erase hx),
        add_zero, hx₀_eq]
    linarith
  · have hA0 : ∑ x ∈ A, (π x).toReal = 0 :=
      sum_eq_zero fun x hx => hzero x (fun heq => hmem (heq ▸ hx))
    linarith

theorem conductance_eq_zero_of_support_subsingleton [DecidableEq S] (P : MarkovChain S)
    {π : PMF S} (hπ : π.support.Subsingleton) : P.conductance π = 0 := by
  have := isEmpty_validCut_of_support_subsingleton hπ
  exact Real.iInf_of_isEmpty _

theorem le_conductance_iff [DecidableEq S] (P : MarkovChain S) {π : PMF S}
    (hπ : π.support.Nontrivial) {c : ℝ} :
    c ≤ P.conductance π ↔
      ∀ A : Finset S, 0 < (∑ x ∈ A, (π x).toReal) → (∑ x ∈ A, (π x).toReal) ≤ 1 / 2 →
        c * (∑ x ∈ A, (π x).toReal) ≤ P.edgeFlow π A Aᶜ := by
  have := nonempty_validCut_of_support_nontrivial hπ
  refine ⟨fun h A _ hhalf =>
    (mul_le_mul_of_nonneg_right h (sum_nonneg fun _ _ => ENNReal.toReal_nonneg)).trans
      (P.conductance_mul_le π hhalf),
    fun h => le_ciInf fun ⟨A, hpos, hhalf⟩ => (le_div_iff₀ hpos).2 (h A hpos hhalf)⟩

/-- Passing to the lazy chain halves the conductance `Φ_*`. -/
theorem conductance_lazy [DecidableEq S] (P : MarkovChain S) (π : PMF S) :
    P.lazy.conductance π = P.conductance π / 2 := by
  unfold conductance
  simp_rw [edgeFlow_lazy_of_disjoint P π disjoint_compl_right, div_right_comm _ (2 : ℝ),
    div_eq_mul_inv _ (2 : ℝ), mul_comm _ (2 : ℝ)⁻¹]
  rw [← Real.mul_iInf_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹)]

/-! ### Easy half of Cheeger's inequality (`γ ≤ 2 Φ_*`) -/

private theorem sum_indicator_sub_mean_sq [DecidableEq S] (π : PMF S) (A : Finset S) :
    ∑ x, (π x).toReal * ((if x ∈ A then (1 : ℝ) else 0) - ∑ y ∈ A, (π y).toReal) ^ 2 =
      (∑ x ∈ A, (π x).toReal) * (1 - ∑ x ∈ A, (π x).toReal) := by
  set p := ∑ y ∈ A, (π y).toReal
  have hc : ∑ x ∈ Aᶜ, (π x).toReal = 1 - p := by
    have h := sum_add_sum_compl A fun x => (π x).toReal
    rw [sum_toReal] at h
    linarith
  rw [← sum_add_sum_compl A]
  have h1 : ∑ x ∈ A, (π x).toReal * ((if x ∈ A then (1 : ℝ) else 0) - p) ^ 2 =
      p * (1 - p) ^ 2 := by
    calc ∑ x ∈ A, (π x).toReal * ((if x ∈ A then (1 : ℝ) else 0) - p) ^ 2
        = ∑ x ∈ A, (π x).toReal * (1 - p) ^ 2 := sum_congr rfl fun x hx => by simp [hx]
      _ = p * (1 - p) ^ 2 := by rw [← sum_mul]
  have h2 : ∑ x ∈ Aᶜ, (π x).toReal * ((if x ∈ A then (1 : ℝ) else 0) - p) ^ 2 =
      (1 - p) * p ^ 2 := by
    calc ∑ x ∈ Aᶜ, (π x).toReal * ((if x ∈ A then (1 : ℝ) else 0) - p) ^ 2
        = ∑ x ∈ Aᶜ, (π x).toReal * p ^ 2 := sum_congr rfl fun x hx => by simp [mem_compl.1 hx]
      _ = (1 - p) * p ^ 2 := by rw [← sum_mul, hc]
  rw [h1, h2]
  ring

/-- **One-sided cut bound from the spectral gap**: for a finite reversible Markov chain, every
subset `A` satisfies `γ · π(A) · (1 - π(A)) ≤ Q(A, Aᶜ)`. -/
theorem IsReversible.spectralGap_mul_le_edgeFlow [DecidableEq S] {P : MarkovChain S} {π : PMF S}
    (hrev : P.IsReversible π) (A : Finset S) :
    P.spectralGap π * ((∑ x ∈ A, (π x).toReal) * (1 - ∑ x ∈ A, (π x).toReal)) ≤
      P.edgeFlow π A Aᶜ := by
  have hmean : ∑ y, (π y).toReal * (if y ∈ A then (1 : ℝ) else 0) = ∑ y ∈ A, (π y).toReal := by
    simp [mul_ite]
  have hpoinc := P.spectralGap_mul_le_dirichletForm π (fun x => if x ∈ A then (1 : ℝ) else 0)
  rwa [hmean, sum_indicator_sub_mean_sq, hrev.dirichletForm_indicator] at hpoinc

/-- **Easy half of Cheeger's inequality** ([LevinPeres2017], Section 13.2.2, Theorem 13.10,
`(13.6)`, p. 183; [LawlerSokal1988]; [SinclairJerrum1989]): `γ ≤ 2 Φ_*` for every finite reversible
Markov chain. -/
theorem IsReversible.spectralGap_le_two_mul_conductance [DecidableEq S] {P : MarkovChain S}
    {π : PMF S} (hrev : P.IsReversible π) :
    P.spectralGap π ≤ 2 * P.conductance π := by
  rcases π.support.subsingleton_or_nontrivial with hsub | hnt
  · rw [P.spectralGap_eq_zero_of_support_subsingleton hsub,
      P.conductance_eq_zero_of_support_subsingleton hsub, mul_zero]
  · have := nonempty_validCut_of_support_nontrivial hnt
    rw [conductance, Real.mul_iInf_of_nonneg zero_le_two]
    refine le_ciInf fun ⟨A, hpos, hhalf⟩ => ?_
    have hcut := hrev.spectralGap_mul_le_edgeFlow A
    have hgap_nn : 0 ≤ P.spectralGap π := P.spectralGap_nonneg π
    have hle : P.spectralGap π * ((∑ x ∈ A, (π x).toReal) / 2) ≤ P.edgeFlow π A Aᶜ := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hgap_nn) hcut
      nlinarith
    rw [mul_div_assoc', le_div_iff₀ hpos]
    linarith

/-! ### Weighted medians, co-area peeling, sweep-cut rounding, and hard half of Cheeger -/

private theorem exists_weighted_median (π : PMF S) (f : S → ℝ) :
    ∃ m : ℝ,
      (∑ x with m < f x, (π x).toReal) ≤ 1 / 2 ∧
      (∑ x with f x < m, (π x).toReal) ≤ 1 / 2 := by
  classical
  have : Nonempty S := π.support_nonempty.nonempty
  set A : Finset S := univ.filter fun u => 1 / 2 ≤ ∑ x with f x ≤ f u, (π x).toReal
  obtain ⟨v_max, -, hv_max⟩ := univ.exists_max_image f univ_nonempty
  have hA_ne : A.Nonempty := by
    refine ⟨v_max, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
    have hall : (univ.filter fun x => f x ≤ f v_max) = univ :=
      filter_true_of_mem fun x _ => hv_max x (mem_univ x)
    rw [hall, sum_toReal]
    norm_num
  obtain ⟨v₀, hv₀A, hv₀_min⟩ := A.exists_min_image f hA_ne
  refine ⟨f v₀, ?_, ?_⟩
  · have hv₀W : 1 / 2 ≤ ∑ x with f x ≤ f v₀, (π x).toReal := (mem_filter.1 hv₀A).2
    have hsplit : (∑ x with f x ≤ f v₀, (π x).toReal) +
        (∑ x with f v₀ < f x, (π x).toReal) = 1 := by
      simpa only [not_le, sum_toReal] using
        sum_filter_add_sum_filter_not univ (fun x => f x ≤ f v₀) fun x => (π x).toReal
    linarith
  · set L : Finset S := univ.filter fun x => f x < f v₀
    rcases L.eq_empty_or_nonempty with hL | hL
    · rw [hL, sum_empty]; norm_num
    · obtain ⟨v₁, hv₁L, hv₁_max⟩ := L.exists_max_image f hL
      have hv₁_lt : f v₁ < f v₀ := (mem_filter.1 hv₁L).2
      have hv₁_notA : v₁ ∉ A := fun hmem => not_le.2 hv₁_lt (hv₀_min v₁ hmem)
      simp only [A, mem_filter, mem_univ, true_and, not_le] at hv₁_notA
      have hL_eq : L = univ.filter fun x => f x ≤ f v₁ := by
        ext x
        simp only [L, mem_filter, mem_univ, true_and]
        exact ⟨fun hx => hv₁_max x (mem_filter.2 ⟨mem_univ x, hx⟩),
          fun hx => lt_of_le_of_lt hx hv₁_lt⟩
      rw [hL_eq]
      exact hv₁_notA.le

private theorem sq_max_sub_max_add_sq_max_sub_max_le (a b : ℝ) :
    (max a 0 - max b 0) ^ 2 + (max (-a) 0 - max (-b) 0) ^ 2 ≤ (a - b) ^ 2 := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb <;>
    simp only [max_eq_left, max_eq_right, ha, hb, neg_nonneg, neg_nonpos] <;> nlinarith

private theorem sq_max_add_sq_max (a : ℝ) : max a 0 ^ 2 + max (-a) 0 ^ 2 = a ^ 2 := by
  rcases le_total a 0 with ha | ha <;>
    simp only [max_eq_left, max_eq_right, ha, neg_nonneg, neg_nonpos] <;> ring

private theorem abs_sub_peel_min [DecidableEq S] {T : Finset S} {ψ : S → ℝ}
    (hψ : ∀ x, 0 ≤ ψ x) (hT : ∀ x ∉ T, ψ x = 0) {x₀ : S} (hmin : ∀ x ∈ T, ψ x₀ ≤ ψ x)
    (x y : S) :
    let ψ' : S → ℝ := fun z => if z ∈ T then ψ z - ψ x₀ else 0
    |ψ x - ψ y| =
      |ψ' x - ψ' y| + ψ x₀ * ((if x ∈ T ∧ y ∈ Tᶜ then 1 else 0) +
        if x ∈ Tᶜ ∧ y ∈ T then 1 else 0) := by
  intro ψ'
  have habs : ∀ z ∈ T, |ψ z - ψ x₀| = ψ z - ψ x₀ := fun z hz =>
    abs_of_nonneg (sub_nonneg.2 (hmin z hz))
  by_cases h₁ : x ∈ T <;> by_cases h₂ : y ∈ T <;>
    simp only [ψ', mem_compl, h₁, h₂, hT, habs, ↓reduceIte, abs_of_nonneg (hψ _),
      not_true_eq_false, not_false_eq_true, and_true, and_false, sub_zero, zero_sub, abs_neg,
      sub_sub_sub_cancel_right] <;> ring

/-- **Reversible Markov co-area inequality**: if every positive upper level set
`{x | ψ u ≤ ψ x}` (`0 < ψ u`) satisfies `c * π(A) ≤ Q(A, Aᶜ)`, then
`2 * c * ∑ x, π(x) ψ(x) ≤ ∑ x, ∑ y, π(x) P(x, y) |ψ x - ψ y|`. -/
private theorem IsReversible.two_mul_sum_le_sum_abs_sub [DecidableEq S] {P : MarkovChain S}
    {π : PMF S} (hrev : P.IsReversible π) {c : ℝ} (ψ : S → ℝ) (hψ : ∀ x, 0 ≤ ψ x)
    (hlevel : ∀ u, 0 < ψ u →
      c * (∑ x with ψ u ≤ ψ x, (π x).toReal) ≤
        P.edgeFlow π (univ.filter fun x => ψ u ≤ ψ x) (univ.filter fun x => ψ u ≤ ψ x)ᶜ) :
    2 * c * ∑ x, (π x).toReal * ψ x ≤
      ∑ x, ∑ y, (π x).toReal * (P x y).toReal * |ψ x - ψ y| := by
  set T : Finset S := univ.filter fun x => 0 < ψ x
  have hT_zero : ∀ x ∉ T, ψ x = 0 := fun x hx => by
    simp only [T, mem_filter, mem_univ, true_and, not_lt] at hx
    exact le_antisymm hx (hψ x)
  rcases T.eq_empty_or_nonempty with hT | hT_ne
  · have hzero : ∀ x, ψ x = 0 := fun x => hT_zero x (hT ▸ notMem_empty x)
    simp only [hzero, mul_zero, sum_const_zero, sub_self, abs_zero, le_rfl]
  · obtain ⟨x₀, hx₀T, hmin⟩ := T.exists_min_image ψ hT_ne
    have hx₀_pos : 0 < ψ x₀ := (mem_filter.1 hx₀T).2
    have hT_eq : T = univ.filter fun x => ψ x₀ ≤ ψ x := by
      ext x
      simp only [T, mem_filter, mem_univ, true_and]
      exact ⟨fun hx => hmin x (mem_filter.2 ⟨mem_univ x, hx⟩), fun hx => lt_of_lt_of_le hx₀_pos hx⟩
    let ψ' : S → ℝ := fun x => if x ∈ T then ψ x - ψ x₀ else 0
    have hψ'_nn : ∀ x, 0 ≤ ψ' x := fun x => by
      by_cases hx : x ∈ T <;> simp only [ψ', hx, ↓reduceIte, sub_nonneg, hmin, le_rfl]
    have hsub : (univ.filter fun x => 0 < ψ' x) ⊂ T := by
      rw [ssubset_iff_subset_ne]
      refine ⟨fun x hx => ?_, fun heq => ?_⟩
      · have hx' : 0 < ψ' x := (mem_filter.1 hx).2
        by_contra hnot
        simp only [ψ', hnot, ↓reduceIte, lt_irrefl] at hx'
      · have hmem : x₀ ∈ univ.filter fun x => 0 < ψ' x := heq ▸ hx₀T
        simp only [mem_filter, mem_univ, true_and, ψ', hx₀T, ↓reduceIte, sub_self,
          lt_irrefl] at hmem
    have hlevel' : ∀ u, 0 < ψ' u →
        c * (∑ x with ψ' u ≤ ψ' x, (π x).toReal) ≤
          P.edgeFlow π (univ.filter fun x => ψ' u ≤ ψ' x) (univ.filter fun x => ψ' u ≤ ψ' x)ᶜ := by
      intro u hu'
      have huT : u ∈ T := hsub.1 (mem_filter.2 ⟨mem_univ u, hu'⟩)
      have hu_pos : 0 < ψ u := (mem_filter.1 huT).2
      have hset_eq : (univ.filter fun x => ψ' u ≤ ψ' x) = univ.filter fun x => ψ u ≤ ψ x := by
        ext x
        simp only [mem_filter, mem_univ, true_and, ψ', huT, ↓reduceIte]
        by_cases hxT : x ∈ T
        · simp only [hxT, ↓reduceIte, sub_le_sub_iff_right]
        · simp only [hxT, ↓reduceIte, hT_zero x hxT]
          exact iff_of_false (not_le.2 (by simpa only [ψ', huT, ↓reduceIte] using hu'))
            (not_le.2 hu_pos)
      rw [hset_eq]
      exact hlevel u hu_pos
    have ih := hrev.two_mul_sum_le_sum_abs_sub ψ' hψ'_nn hlevel'
    have hsum_w : ∑ x, (π x).toReal * ψ' x =
        (∑ x, (π x).toReal * ψ x) - ψ x₀ * ∑ x ∈ T, (π x).toReal := by
      have hsplit : ∑ x, (π x).toReal * ψ x = ∑ x ∈ T, (π x).toReal * ψ x :=
        (sum_subset (subset_univ T) fun x _ hx => by rw [hT_zero x hx, mul_zero]).symm
      have hsplit' : ∑ x, (π x).toReal * ψ' x = ∑ x ∈ T, (π x).toReal * (ψ x - ψ x₀) := by
        rw [← sum_subset (subset_univ T)]
        · exact sum_congr rfl fun x hx => by simp only [ψ', hx, ↓reduceIte]
        · intro x _ hx; simp only [ψ', hx, ↓reduceIte, mul_zero]
      rw [hsplit, hsplit', mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by ring
    have hpeel : ∑ x, ∑ y, (π x).toReal * (P x y).toReal * |ψ x - ψ y| =
        (∑ x, ∑ y, (π x).toReal * (P x y).toReal * |ψ' x - ψ' y|) +
          2 * ψ x₀ * P.edgeFlow π T Tᶜ := by
      have hterm (x y : S) : (π x).toReal * (P x y).toReal * |ψ x - ψ y| =
          (π x).toReal * (P x y).toReal * |ψ' x - ψ' y| +
            (ψ x₀ * ((π x).toReal * (P x y).toReal * (if x ∈ T ∧ y ∈ Tᶜ then 1 else 0)) +
              ψ x₀ * ((π x).toReal * (P x y).toReal * (if x ∈ Tᶜ ∧ y ∈ T then 1 else 0))) := by
        rw [abs_sub_peel_min hψ hT_zero hmin x y]
        ring
      have hflow (A B : Finset S) :
          ∑ x, ∑ y, (π x).toReal * (P x y).toReal * (if x ∈ A ∧ y ∈ B then 1 else 0) =
            P.edgeFlow π A B := by
        rw [edgeFlow_eq_sum]
        rw [← sum_subset (subset_univ A) fun x _ hx =>
          sum_eq_zero fun y _ => by simp only [hx, false_and, ↓reduceIte, mul_zero]]
        refine sum_congr rfl fun x hx => ?_
        rw [← sum_subset (subset_univ B) fun y _ hy => by
          simp only [hy, and_false, ↓reduceIte, mul_zero]]
        exact sum_congr rfl fun y hy => by simp only [hx, hy, and_self, ↓reduceIte, mul_one]
      simp_rw [hterm, sum_add_distrib, ← mul_sum, hflow, hrev.edgeFlow_comm Tᶜ T]
      ring
    rw [hpeel]
    have hcut_T : c * (∑ x ∈ T, (π x).toReal) ≤ P.edgeFlow π T Tᶜ := by
      simpa only [← hT_eq] using hlevel x₀ hx₀_pos
    have hmul_T := mul_le_mul_of_nonneg_left hcut_T hx₀_pos.le
    rw [hsum_w] at ih
    linarith
termination_by #{x | 0 < ψ x}
decreasing_by exact card_lt_card hsub

/-- **Cauchy–Schwarz + co-area quadratic inequality** for a nonnegative observable `φ` under a
reversible chain: `(2 c N)² ≤ 4 E (2 N - E)` where `N = ∑ π(x) φ(x)²` and `E = 𝓔(φ)`. -/
private theorem IsReversible.four_mul_sq_mul_sum_sq_le [DecidableEq S] {P : MarkovChain S}
    {π : PMF S} (hrev : P.IsReversible π) {c : ℝ} (hc₀ : 0 ≤ c) (φ : S → ℝ) (hφ : ∀ x, 0 ≤ φ x)
    (hlevel : ∀ u, 0 < φ u →
      c * (∑ x with φ u ≤ φ x, (π x).toReal) ≤
        P.edgeFlow π (univ.filter fun x => φ u ≤ φ x) (univ.filter fun x => φ u ≤ φ x)ᶜ) :
    (2 * c * ∑ x, (π x).toReal * φ x ^ 2) ^ 2 ≤
      4 * P.dirichletForm π φ *
        (2 * (∑ x, (π x).toReal * φ x ^ 2) - P.dirichletForm π φ) := by
  have hlevel_sq : ∀ u, 0 < φ u ^ 2 →
      c * (∑ x with φ u ^ 2 ≤ φ x ^ 2, (π x).toReal) ≤
        P.edgeFlow π (univ.filter fun x => φ u ^ 2 ≤ φ x ^ 2)
          (univ.filter fun x => φ u ^ 2 ≤ φ x ^ 2)ᶜ := by
    intro u hu2
    have hu : 0 < φ u := by nlinarith [hφ u]
    have heq : (fun x => φ u ^ 2 ≤ φ x ^ 2) = (fun x => φ u ≤ φ x) :=
      funext fun x => propext (pow_le_pow_iff_left₀ (hφ u) (hφ x) two_ne_zero)
    simpa only [heq] using hlevel u hu
  have hco := hrev.two_mul_sum_le_sum_abs_sub (fun x => φ x ^ 2) (fun _ => sq_nonneg _) hlevel_sq
  let w : S × S → ℝ := fun p => (π p.1).toReal * (P p.1 p.2).toReal
  have hw_nn : ∀ p : S × S, 0 ≤ w p := fun _ =>
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (S × S))
    (fun p => Real.sqrt (w p) * |φ p.1 - φ p.2|)
    (fun p => Real.sqrt (w p) * (φ p.1 + φ p.2))
  have hL : (∑ p : S × S,
      (Real.sqrt (w p) * |φ p.1 - φ p.2|) * (Real.sqrt (w p) * (φ p.1 + φ p.2))) =
      ∑ x, ∑ y, (π x).toReal * (P x y).toReal * |φ x ^ 2 - φ y ^ 2| := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    have hfact : |φ x ^ 2 - φ y ^ 2| = |φ x - φ y| * (φ x + φ y) := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (hφ x) (hφ y)), mul_comm]
    calc (Real.sqrt (w (x, y)) * |φ x - φ y|) * (Real.sqrt (w (x, y)) * (φ x + φ y))
        = Real.sqrt (w (x, y)) ^ 2 * (|φ x - φ y| * (φ x + φ y)) := by ring
      _ = w (x, y) * |φ x ^ 2 - φ y ^ 2| := by rw [Real.sq_sqrt (hw_nn _), hfact]
  have hR1 : (∑ p : S × S, (Real.sqrt (w p) * |φ p.1 - φ p.2|) ^ 2) =
      2 * P.dirichletForm π φ := by
    rw [Fintype.sum_prod_type, dirichletForm_eq_sum, ← mul_assoc,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [mul_pow, Real.sq_sqrt (hw_nn _), sq_abs]
  have hR2 : (∑ p : S × S, (Real.sqrt (w p) * (φ p.1 + φ p.2)) ^ 2) =
      4 * (∑ x, (π x).toReal * φ x ^ 2) - 2 * P.dirichletForm π φ := by
    have hcross : ∑ x, ∑ y, (π x).toReal * (P x y).toReal * (4 * φ x * φ y) =
        4 * ∑ x, (π x).toReal * φ x * P.stepOp φ x := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [stepOp_apply, mul_sum, mul_sum]
      exact sum_congr rfl fun y _ => by ring
    have hE : ∑ x, ∑ y, (π x).toReal * (P x y).toReal * (φ x - φ y) ^ 2 =
        2 * P.dirichletForm π φ := by
      rw [dirichletForm_eq_sum]; ring
    calc ∑ p : S × S, (Real.sqrt (w p) * (φ p.1 + φ p.2)) ^ 2
        = ∑ x, ∑ y, ((π x).toReal * (P x y).toReal * (φ x - φ y) ^ 2 +
            (π x).toReal * (P x y).toReal * (4 * φ x * φ y)) := by
          rw [Fintype.sum_prod_type]
          refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
          rw [mul_pow, Real.sq_sqrt (hw_nn _)]
          ring
      _ = 2 * P.dirichletForm π φ + 4 * ∑ x, (π x).toReal * φ x * P.stepOp φ x := by
          simp_rw [sum_add_distrib]
          rw [hE, hcross]
      _ = 4 * (∑ x, (π x).toReal * φ x ^ 2) - 2 * P.dirichletForm π φ := by
          linarith [hrev.dirichletForm_eq_sub φ]
  rw [hL, hR1, hR2] at hcs
  have hco_nn : 0 ≤ 2 * c * ∑ x, (π x).toReal * φ x ^ 2 :=
    mul_nonneg (mul_nonneg zero_le_two hc₀)
      (sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
  calc (2 * c * ∑ x, (π x).toReal * φ x ^ 2) ^ 2
      ≤ (∑ x, ∑ y, (π x).toReal * (P x y).toReal * |φ x ^ 2 - φ y ^ 2|) ^ 2 :=
        pow_le_pow_left₀ hco_nn hco 2
    _ ≤ 2 * P.dirichletForm π φ *
          (4 * (∑ x, (π x).toReal * φ x ^ 2) - 2 * P.dirichletForm π φ) := hcs
    _ = 4 * P.dirichletForm π φ *
          (2 * (∑ x, (π x).toReal * φ x ^ 2) - P.dirichletForm π φ) := by ring

private theorem IsReversible.exists_level_cut_of_nonneg [DecidableEq S] {P : MarkovChain S}
    {π : PMF S} (hrev : P.IsReversible π) {φ : S → ℝ} (hφ : ∀ x, 0 ≤ φ x)
    (hpos : 0 < ∑ x, (π x).toReal * φ x ^ 2)
    (hsupp : (∑ x with 0 < φ x, (π x).toReal) ≤ 1 / 2) :
    ∃ u : S,
      let A : Finset S := univ.filter fun x => π x ≠ 0 ∧ φ u ≤ φ x
      0 < (∑ x ∈ A, (π x).toReal) ∧ (∑ x ∈ A, (π x).toReal) ≤ 1 / 2 ∧
        1 - Real.sqrt (1 - (P.edgeFlow π A Aᶜ / ∑ x ∈ A, (π x).toReal) ^ 2) ≤
          P.dirichletForm π φ / ∑ x, (π x).toReal * φ x ^ 2 ∧
        P.edgeFlow π A Aᶜ / ∑ x ∈ A, (π x).toReal ≤
          Real.sqrt (2 * (P.dirichletForm π φ / ∑ x, (π x).toReal * φ x ^ 2)) := by
  let φ₀ : S → ℝ := fun x => if π x = 0 then 0 else φ x
  have hφ₀_nn : ∀ x, 0 ≤ φ₀ x := fun x => by
    simp only [φ₀]; split_ifs <;> [exact le_rfl; exact hφ x]
  have hN_eq : ∑ x, (π x).toReal * φ₀ x ^ 2 = ∑ x, (π x).toReal * φ x ^ 2 := by
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : π x = 0 <;> simp only [φ₀, hx, ↓reduceIte, ENNReal.toReal_zero, zero_mul]
  have hE_eq : P.dirichletForm π φ₀ = P.dirichletForm π φ := by
    rw [dirichletForm_eq_sum, dirichletForm_eq_sum]
    congr 1
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases hx : π x = 0
    · simp only [hx, ENNReal.toReal_zero, zero_mul]
    · by_cases hy : π y = 0
      · have hzero : (π x).toReal * (P x y).toReal = 0 := by
          rw [hrev.toReal_mul_eq x y, hy, ENNReal.toReal_zero, zero_mul]
        rw [hzero, zero_mul, zero_mul]
      · simp only [φ₀, hx, hy, ↓reduceIte]
  have hN_pos : 0 < ∑ x, (π x).toReal * φ₀ x ^ 2 := hN_eq.symm ▸ hpos
  have hne0 : ∀ {u}, 0 < φ₀ u → π u ≠ 0 := fun {u} hu h0 => by
    simp only [φ₀, h0, ↓reduceIte, lt_irrefl] at hu
  have hφ₀_eq : ∀ {u}, 0 < φ₀ u → φ₀ u = φ u := fun hu => by simp only [φ₀, hne0 hu, ↓reduceIte]
  set T₀ : Finset S := univ.filter fun x => 0 < φ₀ x
  have hT₀_ne : T₀.Nonempty := by
    obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero hN_pos.ne'
    refine ⟨x, mem_filter.2 ⟨mem_univ x, (hφ₀_nn x).lt_of_ne fun h => hx ?_⟩⟩
    rw [← h, zero_pow two_ne_zero, mul_zero]
  have hT₀_sub : T₀ ⊆ univ.filter fun x => 0 < φ x := fun x hx =>
    mem_filter.2 ⟨mem_univ x, hφ₀_eq (mem_filter.1 hx).2 ▸ (mem_filter.1 hx).2⟩
  let cutOf : S → Finset S := fun u => univ.filter fun x => φ₀ u ≤ φ₀ x
  have hcut_eq : ∀ u ∈ T₀, cutOf u = univ.filter fun x => π x ≠ 0 ∧ φ u ≤ φ x := by
    intro u hu
    have hu_val : φ₀ u = φ u := hφ₀_eq (mem_filter.1 hu).2
    ext x
    simp only [cutOf, mem_filter, mem_univ, true_and, hu_val]
    by_cases hx : π x = 0
    · simp only [φ₀, hx, ↓reduceIte, ne_eq, not_true_eq_false, false_and, iff_false, not_le]
      exact hu_val ▸ (mem_filter.1 hu).2
    · simp only [φ₀, hx, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
  have hcut_valid : ∀ u ∈ T₀,
      0 < (∑ x ∈ cutOf u, (π x).toReal) ∧ (∑ x ∈ cutOf u, (π x).toReal) ≤ 1 / 2 := by
    intro u hu
    have hu_pos : 0 < φ₀ u := (mem_filter.1 hu).2
    have hπu : 0 < (π u).toReal := ENNReal.toReal_pos (hne0 hu_pos) (π.apply_ne_top u)
    have hu_in : u ∈ cutOf u := mem_filter.2 ⟨mem_univ u, le_rfl⟩
    have hsub : cutOf u ⊆ T₀ := fun x hx =>
      mem_filter.2 ⟨mem_univ x, lt_of_lt_of_le hu_pos (mem_filter.1 hx).2⟩
    refine ⟨lt_of_lt_of_le hπu (single_le_sum (fun _ _ => ENNReal.toReal_nonneg) hu_in), ?_⟩
    exact (sum_le_sum_of_subset_of_nonneg (hsub.trans hT₀_sub)
      fun _ _ _ => ENNReal.toReal_nonneg).trans hsupp
  obtain ⟨u_min, hu_min, hmin_cond⟩ :=
    T₀.exists_min_image (fun u => P.edgeFlow π (cutOf u) (cutOf u)ᶜ /
      ∑ x ∈ cutOf u, (π x).toReal) hT₀_ne
  set c := P.edgeFlow π (cutOf u_min) (cutOf u_min)ᶜ / ∑ x ∈ cutOf u_min, (π x).toReal
  have hc₀ : 0 ≤ c :=
    div_nonneg (P.edgeFlow_nonneg π _ _) (hcut_valid u_min hu_min).1.le
  have hlevel : ∀ u, 0 < φ₀ u →
      c * (∑ x with φ₀ u ≤ φ₀ x, (π x).toReal) ≤ P.edgeFlow π (cutOf u) (cutOf u)ᶜ := by
    intro u hu_pos
    have huT : u ∈ T₀ := mem_filter.2 ⟨mem_univ u, hu_pos⟩
    exact (le_div_iff₀ (hcut_valid u huT).1).1 (hmin_cond u huT)
  have hquad := hrev.four_mul_sq_mul_sum_sq_le hc₀ φ₀ hφ₀_nn hlevel
  set N := ∑ x, (π x).toReal * φ₀ x ^ 2
  set W := P.dirichletForm π φ₀ / N
  have hE_W : P.dirichletForm π φ₀ = W * N := (div_mul_cancel₀ _ hN_pos.ne').symm
  rw [hE_W] at hquad
  have hc_W : c ^ 2 ≤ W * (2 - W) := by
    have h4N : 0 < 4 * N ^ 2 := by positivity
    nlinarith
  have h1 : 1 - Real.sqrt (1 - c ^ 2) ≤ W := by
    linarith [le_abs_self (1 - W), Real.abs_le_sqrt (x := 1 - W) (y := 1 - c ^ 2) (by linarith)]
  have h2 : c ≤ Real.sqrt (2 * W) :=
    (le_abs_self c).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg W]))
  obtain ⟨hv_pos, hv_half⟩ := hcut_valid u_min hu_min
  refine ⟨u_min, ?_⟩
  dsimp only
  rw [← hcut_eq u_min hu_min, ← hE_eq, ← hN_eq]
  exact ⟨hv_pos, hv_half, h1, h2⟩

private theorem exists_half_rayleigh_le {P : MarkovChain S} {π : PMF S} {f : S → ℝ}
    (horth : ∑ x, (π x).toReal * f x = 0) (hpos : 0 < ∑ x, (π x).toReal * f x ^ 2) :
    ∃ (m : ℝ) (d : S → ℝ),
      (d = (fun x => f x - m) ∨ d = (fun x => -(f x - m))) ∧
        (∑ x with 0 < max (d x) 0, (π x).toReal) ≤ 1 / 2 ∧
        0 < ∑ x, (π x).toReal * max (d x) 0 ^ 2 ∧
        P.dirichletForm π (fun x => max (d x) 0) / ∑ x, (π x).toReal * max (d x) 0 ^ 2 ≤
          P.dirichletForm π f / ∑ x, (π x).toReal * f x ^ 2 := by
  classical
  obtain ⟨m, hm_hi, hm_lo⟩ := exists_weighted_median π f
  let g_pos : S → ℝ := fun x => max (f x - m) 0
  let g_neg : S → ℝ := fun x => max (-(f x - m)) 0
  have hsupp_pos : (∑ x with 0 < g_pos x, (π x).toReal) ≤ 1 / 2 := by
    have heq : (univ.filter fun x => 0 < g_pos x) = univ.filter fun x => m < f x := by
      ext x
      simp only [g_pos, mem_filter, mem_univ, true_and, lt_max_iff, lt_irrefl, or_false, sub_pos]
    rwa [heq]
  have hsupp_neg : (∑ x with 0 < g_neg x, (π x).toReal) ≤ 1 / 2 := by
    have heq : (univ.filter fun x => 0 < g_neg x) = univ.filter fun x => f x < m := by
      ext x
      simp only [g_neg, mem_filter, mem_univ, true_and, lt_max_iff, lt_irrefl, or_false,
        neg_pos, sub_neg]
    rwa [heq]
  set N_pos := ∑ x, (π x).toReal * g_pos x ^ 2
  set N_neg := ∑ x, (π x).toReal * g_neg x ^ 2
  have hN_pos_nn : 0 ≤ N_pos := sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hN_neg_nn : 0 ≤ N_neg := sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hN_sum : ∑ x, (π x).toReal * f x ^ 2 ≤ N_pos + N_neg := by
    have h1 : N_pos + N_neg = ∑ x, (π x).toReal * (f x - m) ^ 2 := by
      simp only [N_pos, N_neg, g_pos, g_neg, ← sum_add_distrib, ← mul_add, sq_max_add_sq_max]
    have h2 : ∑ x, (π x).toReal * (f x - m) ^ 2 =
        (∑ x, (π x).toReal * f x ^ 2) - 2 * m * (∑ x, (π x).toReal * f x) +
          m ^ 2 * ∑ x, (π x).toReal := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [h1, h2, horth, sum_toReal]
    nlinarith [sq_nonneg m]
  have hE_sum : P.dirichletForm π g_pos + P.dirichletForm π g_neg ≤ P.dirichletForm π f := by
    rw [dirichletForm_eq_sum, dirichletForm_eq_sum, dirichletForm_eq_sum,
      ← mul_add, ← sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (by positivity)
    rw [← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    simpa only [g_pos, g_neg, sub_sub_sub_cancel_right] using
      sq_max_sub_max_add_sq_max_sub_max_le (f x - m) (f y - m)
  have hE_pos_nn : 0 ≤ P.dirichletForm π g_pos := P.dirichletForm_nonneg π g_pos
  have hE_neg_nn : 0 ≤ P.dirichletForm π g_neg := P.dirichletForm_nonneg π g_neg
  rcases hN_pos_nn.eq_or_lt with h0p | hgtp
  · have hgtn : 0 < N_neg := by linarith
    exact ⟨m, fun x => -(f x - m), Or.inr rfl, hsupp_neg, hgtn,
      (div_le_div_iff₀ hgtn hpos).2 (by nlinarith)⟩
  · rcases hN_neg_nn.eq_or_lt with h0n | hgtn
    · exact ⟨m, fun x => f x - m, Or.inl rfl, hsupp_pos, hgtp,
        (div_le_div_iff₀ hgtp hpos).2 (by nlinarith)⟩
    · by_cases hcmp : P.dirichletForm π g_pos / N_pos ≤ P.dirichletForm π g_neg / N_neg
      · have hcross := (div_le_div_iff₀ hgtp hgtn).1 hcmp
        clear hcmp
        exact ⟨m, fun x => f x - m, Or.inl rfl, hsupp_pos, hgtp,
          (div_le_div_iff₀ hgtp hpos).2 (by nlinarith)⟩
      · push Not at hcmp
        have hcross := (div_lt_div_iff₀ hgtn hgtp).1 hcmp
        clear hcmp
        exact ⟨m, fun x => -(f x - m), Or.inr rfl, hsupp_neg, hgtn,
          (div_le_div_iff₀ hgtn hpos).2 (by nlinarith)⟩

/-- **Explicit sweep-cut rounding for reversible Markov chains** (generalizing the weighted-median
sweep-cut argument of [Chung1997], §2.3, pp. 26–28, to arbitrary finite reversible chains; cf.
[LawlerSokal1988]; [SinclairJerrum1989]; and the proof of [LevinPeres2017], Theorem 13.10,
pp. 184–185): for every `f : S → ℝ` with `∑ x, π(x) f(x) = 0` and `0 < ∑ x, π(x) f(x)²`, there is a
threshold sweep cut `A = {x | π x ≠ 0 ∧ t ≤ f x}` or `{x | π x ≠ 0 ∧ f x ≤ t}` satisfying
`0 < π(A) ≤ 1 / 2`, `1 - √(1 - (Q(A, Aᶜ) / π(A))²) ≤ 𝓔(f) / Var_π(f)`, and
`Q(A, Aᶜ) / π(A) ≤ √(2 𝓔(f) / Var_π(f))`. -/
theorem IsReversible.exists_sweep_cut_le [DecidableEq S] {P : MarkovChain S} {π : PMF S}
    (hrev : P.IsReversible π) {f : S → ℝ}
    (horth : ∑ x, (π x).toReal * f x = 0) (hpos : 0 < ∑ x, (π x).toReal * f x ^ 2) :
    ∃ A : Finset S,
      ((∃ t : ℝ, A = univ.filter fun x => π x ≠ 0 ∧ t ≤ f x) ∨
        ∃ t : ℝ, A = univ.filter fun x => π x ≠ 0 ∧ f x ≤ t) ∧
      0 < (∑ x ∈ A, (π x).toReal) ∧ (∑ x ∈ A, (π x).toReal) ≤ 1 / 2 ∧
      1 - Real.sqrt (1 - (P.edgeFlow π A Aᶜ / ∑ x ∈ A, (π x).toReal) ^ 2) ≤
        P.dirichletForm π f / ∑ x, (π x).toReal * f x ^ 2 ∧
      P.edgeFlow π A Aᶜ / ∑ x ∈ A, (π x).toReal ≤
        Real.sqrt (2 * (P.dirichletForm π f / ∑ x, (π x).toReal * f x ^ 2)) := by
  obtain ⟨m, d, hd_cases, hsupp, hgt, hray_le⟩ := exists_half_rayleigh_le horth hpos
  obtain ⟨u, hv_pos, hv_half, h1, h2⟩ :=
    hrev.exists_level_cut_of_nonneg (fun _ => le_max_right _ _) hgt hsupp
  set A : Finset S := univ.filter fun x => π x ≠ 0 ∧ max (d u) 0 ≤ max (d x) 0
  have hdu_pos : 0 < d u := by
    by_contra hle
    have hdu : max (d u) 0 = 0 := max_eq_right (not_lt.1 hle)
    have hA_all : A = univ.filter fun x => π x ≠ 0 := by
      ext x
      simp only [A, hdu, mem_filter, mem_univ, true_and, and_iff_left (le_max_right _ _)]
    have hA_mass : ∑ x ∈ A, (π x).toReal = 1 := by
      rw [hA_all, ← sum_toReal π]
      refine sum_subset (subset_univ _) fun x _ hx => ?_
      simp only [mem_filter, mem_univ, true_and, not_not] at hx
      rw [hx, ENNReal.toReal_zero]
    linarith only [hv_half, hA_mass]
  have hA_eq : A = univ.filter fun x => π x ≠ 0 ∧ d u ≤ d x := by
    have hdu : max (d u) 0 = d u := max_eq_left hdu_pos.le
    ext x
    simp only [A, hdu, mem_filter, mem_univ, true_and, le_max_iff]
    exact and_congr_right fun _ =>
      ⟨fun h => by rcases h with h | h <;> linarith only [h, hdu_pos], fun h => Or.inl h⟩
  rcases hd_cases with rfl | rfl
  · exact ⟨A, Or.inl ⟨f u, by simpa only [sub_le_sub_iff_right] using hA_eq⟩, hv_pos, hv_half,
      h1.trans hray_le,
      h2.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hray_le zero_le_two))⟩
  · exact ⟨A, Or.inr ⟨f u, by simpa only [neg_le_neg_iff, sub_le_sub_iff_right] using hA_eq⟩,
      hv_pos, hv_half, h1.trans hray_le,
      h2.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hray_le zero_le_two))⟩

/-- **Strengthened Lawler–Sokal / Cheeger lower bound** (cf. the proof of [LevinPeres2017],
Theorem 13.10, p. 185, and [Chung1997], Theorem 2.3, p. 27; [LawlerSokal1988];
[SinclairJerrum1989]): `1 - √(1 - Φ_*²) ≤ γ` for every finite reversible Markov chain. -/
theorem IsReversible.one_sub_sqrt_one_sub_conductance_sq_le_spectralGap [DecidableEq S]
    {P : MarkovChain S} {π : PMF S} (hrev : P.IsReversible π) :
    1 - Real.sqrt (1 - P.conductance π ^ 2) ≤ P.spectralGap π := by
  rcases π.support.subsingleton_or_nontrivial with hsub | hnt
  · rw [P.conductance_eq_zero_of_support_subsingleton hsub,
      P.spectralGap_eq_zero_of_support_subsingleton hsub]
    simp only [zero_pow two_ne_zero, sub_zero, Real.sqrt_one, sub_self, le_rfl]
  · refine (le_spectralGap_iff_of_support_nontrivial hnt).2 fun f horth hpos => ?_
    obtain ⟨A, -, hA_pos, hA_half, h1, -⟩ := hrev.exists_sweep_cut_le horth hpos
    have hc_le : P.conductance π ≤ P.edgeFlow π A Aᶜ / ∑ x ∈ A, (π x).toReal :=
      (le_div_iff₀ hA_pos).2 (P.conductance_mul_le π hA_half)
    have hsq_le : P.conductance π ^ 2 ≤ (P.edgeFlow π A Aᶜ / ∑ x ∈ A, (π x).toReal) ^ 2 :=
      pow_le_pow_left₀ (P.conductance_nonneg π) hc_le 2
    have hsqrt_le : Real.sqrt (1 - (P.edgeFlow π A Aᶜ / ∑ x ∈ A, (π x).toReal) ^ 2) ≤
        Real.sqrt (1 - P.conductance π ^ 2) :=
      Real.sqrt_le_sqrt (by linarith)
    linarith

/-- **Lawler–Sokal / Sinclair–Jerrum Cheeger lower bound** ([LevinPeres2017], Section 13.2.2,
Theorem 13.10, `(13.6)`, p. 183; [LawlerSokal1988]; [SinclairJerrum1989]): `Φ_*² / 2 ≤ γ`. -/
theorem IsReversible.conductance_sq_div_two_le_spectralGap [DecidableEq S]
    {P : MarkovChain S} {π : PMF S} (hrev : P.IsReversible π) :
    P.conductance π ^ 2 / 2 ≤ P.spectralGap π := by
  have hc0 : 0 ≤ P.conductance π := P.conductance_nonneg π
  have hc1 : P.conductance π ≤ 1 := P.conductance_le_one π
  have hsqrt : Real.sqrt (1 - P.conductance π ^ 2) ≤ 1 - P.conductance π ^ 2 / 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by nlinarith, by nlinarith [sq_nonneg (P.conductance π ^ 2)]⟩
  linarith [hrev.one_sub_sqrt_one_sub_conductance_sq_le_spectralGap]

/-- **Strict Cheeger lower bound**: whenever `0 < Φ_*`, `Φ_*² / 2 < γ`. -/
theorem IsReversible.conductance_sq_div_two_lt_spectralGap [DecidableEq S]
    {P : MarkovChain S} {π : PMF S} (hrev : P.IsReversible π) (hpos : 0 < P.conductance π) :
    P.conductance π ^ 2 / 2 < P.spectralGap π := by
  have hc1 : P.conductance π ≤ 1 := P.conductance_le_one π
  have h1_sub_pos : 0 < 1 - P.conductance π ^ 2 / 2 := by nlinarith
  have hsqrt : Real.sqrt (1 - P.conductance π ^ 2) < 1 - P.conductance π ^ 2 / 2 := by
    refine (Real.sqrt_lt' h1_sub_pos).2 ?_
    have hpow4 : 0 < P.conductance π ^ 4 := by positivity
    nlinarith
  linarith [hrev.one_sub_sqrt_one_sub_conductance_sq_le_spectralGap]

/-- **Lazy conductance mixing-time bound** ([LevinPeres2017], Theorems 12.4 and 13.10):
if `0 < Φ_*` and `π_min ≤ π(x)` everywhere, then
`t_mix^{lazy}(ε) ≤ ⌈(4 / Φ_*²) ((1 / 2) log(1 / π_min) + log(1 / (2 ε)))⌉₊`. -/
theorem IsReversible.mixingTime_lazy_le_of_conductance_pos [DecidableEq S]
    {P : MarkovChain S} {π : PMF S} (hrev : P.IsReversible π)
    {π_min : ℝ} (hpos : 0 < π_min) (hmin : ∀ x, π_min ≤ (π x).toReal)
    (hΦ : 0 < P.conductance π) {ε : ℝ} (hε : 0 < ε) :
    P.lazy.mixingTime π ε ≤
      (⌈(4 / P.conductance π ^ 2) *
        ((1 / 2) * Real.log (1 / π_min) + Real.log (1 / (2 * ε)))⌉₊ : ℕ) := by
  have hπ_nz : ∀ x, π x ≠ 0 := fun x hx0 => by
    have := hmin x
    rw [hx0, ENNReal.toReal_zero] at this
    linarith
  have hnt_supp : π.support.Nontrivial := by
    by_contra hnot
    rw [P.conductance_eq_zero_of_support_subsingleton (Set.not_nontrivial_iff.1 hnot)] at hΦ
    exact lt_irrefl 0 hΦ
  have : Nontrivial S := hnt_supp.coe_sort |> fun _ => by
    obtain ⟨a, _, b, _, hab⟩ := hnt_supp
    exact ⟨⟨a, b, hab⟩⟩
  have hgap_lb : P.conductance π ^ 2 / 4 ≤ P.lazy.absSpectralGap π := by
    rw [hrev.absSpectralGap_lazy hπ_nz]
    linarith [hrev.conductance_sq_div_two_le_spectralGap]
  have hpos_lb : 0 < P.conductance π ^ 2 / 4 := by positivity
  have hgap_pos : 0 < P.lazy.absSpectralGap π := lt_of_lt_of_le hpos_lb hgap_lb
  refine (hrev.lazy.mixingTime_le_of_absSpectralGap_pos hpos hmin hgap_pos hε).trans ?_
  set L := (1 / 2) * Real.log (1 / π_min) + Real.log (1 / (2 * ε))
  by_cases hL : L ≤ 0
  · rw [Nat.ceil_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hgap_pos.le) hL)]
    exact zero_le
  · push Not at hL
    exact ENat.natCast_le_natCast.mpr (Nat.ceil_mono (mul_le_mul_of_nonneg_right
      ((inv_anti₀ hpos_lb hgap_lb).trans_eq (inv_div _ _)) hL.le))

/-! ### Stationary / reversible expander mixing lemma -/

/-- **`t`-step Markov expander mixing lemma**: for any finite `π`-stationary chain and `A, B ⊆ S`,
`|Q_{P^t}(A, B) - π(A) π(B)| ≤ λ_*^t √(π(A)(1 - π(A)) π(B)(1 - π(B)))`. -/
theorem IsStationary.abs_edgeFlow_pow_sub_le {P : MarkovChain S} {π : PMF S}
    (hπ : P.IsStationary π) (A B : Finset S) (t : ℕ) :
    |(P ^ t).edgeFlow π A B - (∑ x ∈ A, (π x).toReal) * (∑ y ∈ B, (π y).toReal)| ≤
      P.spectralContraction π ^ t *
        Real.sqrt ((∑ x ∈ A, (π x).toReal) * (1 - ∑ x ∈ A, (π x).toReal) *
          (∑ y ∈ B, (π y).toReal) * (1 - ∑ y ∈ B, (π y).toReal)) := by
  classical
  set pA := ∑ x ∈ A, (π x).toReal
  set pB := ∑ y ∈ B, (π y).toReal
  let f : S → ℝ := fun x => (if x ∈ A then 1 else 0) - pA
  let g : S → ℝ := fun y => (if y ∈ B then 1 else 0) - pB
  let q : S → ℝ := fun x => ∑ y ∈ B, ((P ^ t) x y).toReal
  have hg_mean : ∑ y, (π y).toReal * g y = 0 := by
    simp_rw [g, mul_sub, sum_sub_distrib, ← sum_mul, sum_toReal, one_mul, mul_ite, mul_one,
      mul_zero, sum_ite_mem, univ_inter, pB, sub_self]
  have hstep_g (x : S) : (P ^ t).stepOp g x = q x - pB := by
    rw [stepOp_sub_const, stepOp_apply]
    simp only [q, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]
  have hpair : ∑ x, (π x).toReal * f x * (P ^ t).stepOp g x =
      (P ^ t).edgeFlow π A B - pA * pB := by
    have hstat_B : ∑ x, (π x).toReal * q x = pB := by
      have h := (hπ.pow t).sum_mul_stepOp (fun y => if y ∈ B then (1 : ℝ) else 0)
      simp only [stepOp_apply, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter] at h
      exact h
    have hAB : ∑ x, (π x).toReal * (if x ∈ A then (1 : ℝ) else 0) * q x =
        (P ^ t).edgeFlow π A B := by
      rw [edgeFlow_eq_sum]
      simp_rw [q, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_mem, univ_inter, mul_sum]
    have hA_sum : ∑ x, (π x).toReal * (if x ∈ A then (1 : ℝ) else 0) = pA := by
      simp [mul_ite, pA]
    have hexp : ∑ x, (π x).toReal * f x * (P ^ t).stepOp g x =
        (∑ x, (π x).toReal * (if x ∈ A then (1 : ℝ) else 0) * q x) -
          pB * (∑ x, (π x).toReal * (if x ∈ A then (1 : ℝ) else 0)) -
          pA * (∑ x, (π x).toReal * q x) +
          pA * pB * (∑ x, (π x).toReal) := by
      simp_rw [f, hstep_g, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [hexp, hAB, hA_sum, hstat_B, sum_toReal]
    ring
  have hf_sq : ∑ x, (π x).toReal * f x ^ 2 = pA * (1 - pA) :=
    sum_indicator_sub_mean_sq π A
  have hg_sq : ∑ y, (π y).toReal * g y ^ 2 = pB * (1 - pB) :=
    sum_indicator_sub_mean_sq π B
  have hpA_nn : 0 ≤ pA := sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hpA_le : pA ≤ 1 :=
    (sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg).trans_eq (sum_toReal π)
  have hpB_nn : 0 ≤ pB := sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hpB_le : pB ≤ 1 :=
    (sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg).trans_eq (sum_toReal π)
  have hprod_nn : 0 ≤ pA * (1 - pA) * pB * (1 - pB) :=
    mul_nonneg (mul_nonneg (mul_nonneg hpA_nn (sub_nonneg.2 hpA_le)) hpB_nn) (sub_nonneg.2 hpB_le)
  refine abs_le_of_sq_le_sq ?_
    (mul_nonneg (pow_nonneg (P.spectralContraction_nonneg π) t) (Real.sqrt_nonneg _))
  rw [← hpair]
  calc (∑ x, (π x).toReal * f x * (P ^ t).stepOp g x) ^ 2
      ≤ (∑ x, (π x).toReal * f x ^ 2) *
          (∑ x, (π x).toReal * (P ^ t).stepOp g x ^ 2) :=
        sq_sum_mul_le π f ((P ^ t).stepOp g)
    _ ≤ (∑ x, (π x).toReal * f x ^ 2) *
          (P.spectralContraction π ^ (2 * t) * ∑ y, (π y).toReal * g y ^ 2) :=
        mul_le_mul_of_nonneg_left (hπ.sum_mul_stepOp_pow_sq_le hg_mean t)
          (sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
    _ = (P.spectralContraction π ^ t * Real.sqrt (pA * (1 - pA) * pB * (1 - pB))) ^ 2 := by
        rw [hf_sq, hg_sq, mul_pow, Real.sq_sqrt hprod_nn, pow_mul']
        ring

/-- **One-step Markov expander mixing lemma**: for any finite `π`-stationary chain (in particular
any reversible chain via `hrev.isStationary`) and `A, B ⊆ S`,
`|Q(A, B) - π(A) π(B)| ≤ λ_* √(π(A)(1 - π(A)) π(B)(1 - π(B)))`. -/
theorem IsStationary.abs_edgeFlow_sub_le {P : MarkovChain S} {π : PMF S}
    (hπ : P.IsStationary π) (A B : Finset S) :
    |P.edgeFlow π A B - (∑ x ∈ A, (π x).toReal) * (∑ y ∈ B, (π y).toReal)| ≤
      P.spectralContraction π *
        Real.sqrt ((∑ x ∈ A, (π x).toReal) * (1 - ∑ x ∈ A, (π x).toReal) *
          (∑ y ∈ B, (π y).toReal) * (1 - ∑ y ∈ B, (π y).toReal)) := by
  simpa only [pow_one] using hπ.abs_edgeFlow_pow_sub_le A B 1

/-! ### Reversible walks from symmetric edge conductances and vertex weights -/

/-- Stationary distribution `π(x) = w(x) / ∑_z w(z)` induced by nonnegative vertex weights `w` with
positive total weight. -/
noncomputable def stationaryOfWeights (w : S → ℝ) (hw_nn : ∀ x, 0 ≤ w x)
    (hW : 0 < ∑ x, w x) : PMF S :=
  PMF.ofFintype (fun x => ENNReal.ofReal (w x / ∑ z, w z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => div_nonneg (hw_nn x) hW.le,
      ← sum_div, div_self hW.ne', ENNReal.ofReal_one])

theorem stationaryOfWeights_apply_toReal (w : S → ℝ) (hw_nn : ∀ x, 0 ≤ w x)
    (hW : 0 < ∑ x, w x) (x : S) :
    (stationaryOfWeights w hw_nn hW x).toReal = w x / ∑ z, w z := by
  rw [stationaryOfWeights, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (div_nonneg (hw_nn x) hW.le)]

theorem stationaryOfWeights_ne_zero_iff (w : S → ℝ) (hw_nn : ∀ x, 0 ≤ w x)
    (hW : 0 < ∑ x, w x) (x : S) :
    stationaryOfWeights w hw_nn hW x ≠ 0 ↔ w x ≠ 0 := by
  rw [stationaryOfWeights, PMF.ofFintype_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le,
    div_pos_iff_of_pos_right hW]
  exact ⟨fun h => h.ne', fun h => (hw_nn x).lt_of_ne' h⟩

/-- Reversible Markov chain induced by symmetric nonnegative edge weights `c(x, y)` and vertex
weights `w(x) ≥ ∑_y c(x, y)`: from `x` with `w(x) > 0`, move to `y` with probability
`(c(x, y) + 1_{y = x} (w(x) - ∑_z c(x, z))) / w(x)`; from `x` with `w(x) = 0`, stay put. -/
noncomputable def ofSymmetricWeights [DecidableEq S] (c : S → S → ℝ) (w : S → ℝ)
    (hc_nn : ∀ x y, 0 ≤ c x y) (hw : ∀ x, ∑ y, c x y ≤ w x) : MarkovChain S where
  step x :=
    if hx : 0 < w x then
      PMF.ofFintype
        (fun y => ENNReal.ofReal ((c x y + if y = x then w x - ∑ z, c x z else 0) / w x))
        (by
          have hnn : ∀ y, 0 ≤ (c x y + if y = x then w x - ∑ z, c x z else 0) / w x := fun y =>
            div_nonneg (add_nonneg (hc_nn x y) (by split_ifs <;> linarith [hw x])) hx.le
          rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => hnn y, ← sum_div, sum_add_distrib]
          simp only [sum_ite_eq', mem_univ, ↓reduceIte, add_sub_cancel, div_self hx.ne',
            ENNReal.ofReal_one])
    else
      PMF.pure x

private theorem toReal_mul_ofSymmetricWeights_of_ne [DecidableEq S]
    (c : S → S → ℝ) (w : S → ℝ) (hc_nn : ∀ x y, 0 ≤ c x y)
    (hw : ∀ x, ∑ y, c x y ≤ w x) (hW : 0 < ∑ x, w x) {x y : S} (hxy : x ≠ y) :
    (stationaryOfWeights w (fun z => (sum_nonneg fun u _ => hc_nn z u).trans (hw z)) hW x).toReal *
      (ofSymmetricWeights c w hc_nn hw x y).toReal = c x y / ∑ z, w z := by
  have hw_nn : ∀ z, 0 ≤ w z := fun z => (sum_nonneg fun u _ => hc_nn z u).trans (hw z)
  rw [stationaryOfWeights_apply_toReal]
  change (w x / ∑ z, w z) * ((ofSymmetricWeights c w hc_nn hw).step x y).toReal = _
  simp only [ofSymmetricWeights]
  split_ifs with hx
  · rw [PMF.ofFintype_apply, ite_eq_right hxy.symm, add_zero,
      ENNReal.toReal_ofReal (div_nonneg (hc_nn x y) hx.le)]
    field_simp [hx.ne', hW.ne']
  · have hwx0 : w x = 0 := le_antisymm (not_lt.1 hx) (hw_nn x)
    have hc0 : c x y = 0 := le_antisymm
      ((single_le_sum (fun u _ => hc_nn x u) (mem_univ y)).trans (hw x |>.trans_eq hwx0))
      (hc_nn x y)
    rw [hwx0, hc0, zero_div, zero_mul]

/-- `ofSymmetricWeights c w` satisfies detailed balance with respect to `stationaryOfWeights w`. -/
theorem isReversible_ofSymmetricWeights [DecidableEq S]
    (c : S → S → ℝ) (w : S → ℝ) (hc_nn : ∀ x y, 0 ≤ c x y) (hc_symm : ∀ x y, c x y = c y x)
    (hw : ∀ x, ∑ y, c x y ≤ w x) (hW : 0 < ∑ x, w x) :
    (ofSymmetricWeights c w hc_nn hw).IsReversible
      (stationaryOfWeights w (fun z => (sum_nonneg fun u _ => hc_nn z u).trans (hw z)) hW) := by
  intro x y
  rcases eq_or_ne x y with rfl | hxy
  · rfl
  · refine (ENNReal.toReal_eq_toReal_iff'
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))).1 ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
      toReal_mul_ofSymmetricWeights_of_ne c w hc_nn hw hW hxy,
      toReal_mul_ofSymmetricWeights_of_ne c w hc_nn hw hW hxy.symm, hc_symm x y]

/-- Edge flow of `ofSymmetricWeights c w` between disjoint sets `A` and `B` equals
`(∑_{x ∈ A, y ∈ B} c x y) / ∑_z w z`. -/
theorem edgeFlow_ofSymmetricWeights_of_disjoint [DecidableEq S]
    (c : S → S → ℝ) (w : S → ℝ) (hc_nn : ∀ x y, 0 ≤ c x y)
    (hw : ∀ x, ∑ y, c x y ≤ w x) (hW : 0 < ∑ x, w x) {A B : Finset S} (hAB : Disjoint A B) :
    (ofSymmetricWeights c w hc_nn hw).edgeFlow
        (stationaryOfWeights w (fun z => (sum_nonneg fun u _ => hc_nn z u).trans (hw z)) hW) A B =
      (∑ x ∈ A, ∑ y ∈ B, c x y) / ∑ z, w z := by
  rw [edgeFlow_eq_sum, sum_div]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_div]
  refine sum_congr rfl fun y hy => ?_
  exact toReal_mul_ofSymmetricWeights_of_ne c w hc_nn hw hW
    (fun h => Finset.disjoint_left.1 hAB hx (h ▸ hy))

/-- Dirichlet form of `ofSymmetricWeights c w` equals
`((1 / 2) * ∑ x, ∑ y, c x y * (f x - f y) ^ 2) / ∑ z, w z`. -/
theorem dirichletForm_ofSymmetricWeights [DecidableEq S]
    (c : S → S → ℝ) (w : S → ℝ) (hc_nn : ∀ x y, 0 ≤ c x y)
    (hw : ∀ x, ∑ y, c x y ≤ w x) (hW : 0 < ∑ x, w x) (f : S → ℝ) :
    (ofSymmetricWeights c w hc_nn hw).dirichletForm
        (stationaryOfWeights w (fun z => (sum_nonneg fun u _ => hc_nn z u).trans (hw z)) hW) f =
      ((1 / 2) * ∑ x, ∑ y, c x y * (f x - f y) ^ 2) / ∑ z, w z := by
  rw [dirichletForm_eq_sum, mul_div_assoc, sum_div]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun y _ => ?_
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · rw [toReal_mul_ofSymmetricWeights_of_ne c w hc_nn hw hW hxy, div_mul_eq_mul_div]

end Cslib.Probability.MarkovChain
