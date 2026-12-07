/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
module
-- upstream: candidate

public import CslibFrontier.Probability.AlmostEntropicCone
public import CslibFrontier.Probability.SubspaceRankEntropy
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.PMF.Map
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid

/-!
# Non-Closure of the Entropic Region, Conditional Ingleton, and Chan–Yeung Group Density

This module extends `CslibFrontier/Probability/AlmostEntropicCone.lean` and
`CslibFrontier/Probability/SubspaceRankEntropy.lean` in namespace `Cslib.Probability.PMF` with
three structural results on the entropic region `EntropicRegion n` ($\Gamma^*_n$), the
almost-entropic cone `AlmostEntropicCone n` ($\overline{\Gamma^*_n}$), and the group-characterizable
region `GroupCharacterizableRegion n` ($\Upsilon_n$):

1. **Non-closure of the entropic region for all $n \ge 3$** ([ZhangYeung1997]):
   - `entropic_xor3_eq_logb_nat`: if $h \in \Gamma^*_n$ has three coordinates $i, j, k$ with
     $h\{i\} = h\{j\} = h\{k\} = c$ and
     $h\{i, j\} = h\{i, k\} = h\{j, k\} = h\{i, j, k\} = 2c$, then $c = \log_2 m$ for some
     positive integer $m$.
   - `entropicRegion_ssubset_almostEntropic`: $\Gamma^*_n \subsetneq \overline{\Gamma^*_n}$ for
     every $n \ge 3$, witnessed by $\frac{1}{2} h_{\mathrm{XOR3}}$ since
     $\sqrt{2} \notin \mathbb{N}$.

2. **Essentially conditional Ingleton inequality `(I5')`** ([KacedRomashchenko2013],
   `arXiv:1207.5742v4`, §III-B Corollary 1 `(I5')` p. 8, and §IV-A Theorem 3 & Claim 5 eq. (9)
   pp. 9, 11):
   - `ingleton_of_condMutualInfo_eq_zero`: every $h \in \overline{\Gamma^*_n}$ satisfying
     $I(C; D \mid A) = 0$ and $I(A; C \mid D) = 0$ obeys Ingleton's inequality
     $0 \le \square(C, D; A, B)$ (as the $s \to \infty$ limit of `matusFirst_ineq_almostEntropic`).
   - `ingleton_condMutualInfo_not_relaxable`: for every $n \ge 4$ and all real multipliers
     $l_1, l_2 \in \mathbb{R}$, there exists $h \in \Gamma^*_n$ with
     $\square(C, D; A, B) + l_1 I(C; D \mid A) + l_2 I(A; C \mid D) < 0$, proved via
     the 4-atom binary distribution of [KacedRomashchenko2013], Claim 5, p. 11.

3. **Chan–Yeung group density and linear-inequality equivalence** ([ChanYeung2002], §IV Theorem 4.1
   & Corollary 4.1 pp. 1993–1994, and §V eqs. (21)–(25) p. 1994):
   - `entropicRegion_approx_groupCharacterizable`: every $h \in \Gamma^*_n$ is the limit of
     $(1 / (k + 1)) \cdot g_k$ for $g_k \in \Upsilon_n$, constructed via coordinate stabilizers in
     $\mathrm{Sym}(\mathrm{Fin}\, (k + 1))$ acting on empirical type classes.
   - `closure_cone_groupCharacterizable_eq_almostEntropic`:
     $\overline{\mathrm{cone}(\Upsilon_n)} = \overline{\Gamma^*_n}$.
   - `linear_ineq_groupCharacterizable_iff_almostEntropic` and
     `linear_ineq_groupCharacterizable_iff_entropic`: a homogeneous linear inequality
     $0 \le \sum_S c_S h(S)$ holds on `GroupCharacterizableRegion n` if and only if it holds on
     `EntropicRegion n`, if and only if it holds on `AlmostEntropicCone n`.

## References

- [ZhangYeung1997] Z. Zhang and R. W. Yeung, *A non-Shannon-type conditional inequality of
  information quantities*, IEEE Trans. Inform. Theory 43(6):1982–1986, 1997.
- [ChanYeung2002] T. H. Chan and R. W. Yeung, *On a relation between information inequalities and
  group theory*, IEEE Trans. Inform. Theory 48(7):1992–1995, 2002 (MIT 6.454 PDF, §IV Theorem 4.1
  & Corollary 4.1 pp. 1993–1994, §V eqs. (21)–(25) p. 1994).
- [KacedRomashchenko2013] T. Kaced and A. Romashchenko, *Conditional information inequalities for
  entropic and almost entropic points*, IEEE Trans. Inform. Theory 59(11):7149–7167, 2013
  (`arXiv:1207.5742v4`, §III-B Corollary 1 `(I5')` p. 8, §IV-A Theorem 3 & Claim 5 eq. (9)
  pp. 9, 11).
-/

public section

namespace Cslib.Probability.PMF

open Filter Topology
open scoped BigOperators ENNReal

/-! ### Section 1: Non-Closure of `EntropicRegion n` (`n ≥ 3`) -/

section NonClosure

private lemma pmf_apply_eq_one_of_surprisal_eq_zero {α : Type*} (p : PMF α) {a : α}
    (ha : a ∈ p.support) (hs : surprisal p a = 0) : p a = 1 := by
  have hpos : 0 < (p a).toReal := ENNReal.toReal_pos ha (PMF.apply_ne_top p a)
  have hlog : Real.logb 2 (p a).toReal = 0 := by
    unfold surprisal at hs
    linarith
  have h1 : (p a).toReal = 1 := by
    have hr := Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hpos
    rw [hlog, Real.rpow_zero] at hr
    exact hr.symm
  exact (ENNReal.toReal_eq_one_iff (p a)).mp h1

private lemma conditionalEntropy_eq_zero_apply_eq_fst {α β : Type*} [Finite α] [Finite β]
    (joint : PMF (α × β)) (h0 : conditionalEntropy joint = 0) {a : α} {b : β}
    (hab : (a, b) ∈ joint.support) :
    joint (a, b) = (joint.map Prod.fst) a := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rw [conditionalEntropy_eq_sum_surprisal] at h0
  have hnn : ∀ pair : α × β, pair ∈ Finset.univ →
      0 ≤ (joint pair).toReal * surprisal (conditionalSnd joint pair.1) pair.2 := fun pair _ =>
    mul_nonneg ENNReal.toReal_nonneg (surprisal_nonneg _ _)
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0 (a, b) (Finset.mem_univ _)
  have hpos : 0 < (joint (a, b)).toReal := ENNReal.toReal_pos hab (PMF.apply_ne_top joint _)
  have hsurp : surprisal (conditionalSnd joint a) b = 0 :=
    (mul_eq_zero.mp hterm).resolve_left hpos.ne'
  have hcond_supp : b ∈ (conditionalSnd joint a).support := by
    intro hb0
    have hmul := marginal_mul_conditionalSnd joint a b
    rw [hb0, mul_zero] at hmul
    exact hab hmul.symm
  have hcond1 := pmf_apply_eq_one_of_surprisal_eq_zero (conditionalSnd joint a) hcond_supp hsurp
  have hmul := marginal_mul_conditionalSnd joint a b
  rw [hcond1, mul_one] at hmul
  exact hmul.symm

private lemma mutualInfo_eq_zero_apply_eq_mul {α β : Type*} [Finite α] [Finite β]
    (joint : PMF (α × β)) (h0 : mutualInfo joint = 0) (a : α) (b : β) :
    joint (a, b) = (joint.map Prod.fst) a * (joint.map Prod.snd) b := by
  have hind := (mutualInfo_eq_zero_iff joint).mp h0
  conv_lhs => rw [hind]
  rw [PMF.bind_apply, tsum_eq_single a]
  · congr 1
    rw [PMF.map_apply, tsum_eq_single b]
    · simp
    · intro b' hb'
      simp [hb'.symm]
  · intro a' ha'
    have hzero : ((joint.map Prod.snd).map (a', ·)) (a, b) = 0 := by
      rw [PMF.map_apply]
      simp [ha'.symm]
    rw [hzero, mul_zero]

private lemma xor3_pmf_const_on_support {α β γ : Type*} [Finite α] [Finite β] [Finite γ]
    (P : PMF ((α × β) × γ))
    (hXY : mutualInfo (P.map Prod.fst) = 0)
    (hXZ : mutualInfo (P.map fun t => (t.1.1, t.2)) = 0)
    (hYZ : mutualInfo (P.map fun t => (t.1.2, t.2)) = 0)
    (hZ : conditionalEntropy P = 0)
    (hX : conditionalEntropy (P.map fun t => ((t.1.2, t.2), t.1.1)) = 0) :
    ∀ x₁ x₂ : α, x₁ ∈ (P.map fun t => t.1.1).support →
      x₂ ∈ (P.map fun t => t.1.1).support →
      (P.map fun t => t.1.1) x₁ = (P.map fun t => t.1.1) x₂ := by
  intro x₁ x₂ hx₁ hx₂
  let PX := P.map fun t => t.1.1
  let PY := P.map fun t => t.1.2
  let PZ := P.map Prod.snd
  have heq_x_z : ∀ (x : α) (y : β) (z : γ), ((x, y), z) ∈ P.support → PX x = PZ z := by
    intro x y z hmem
    have h1 := conditionalEntropy_eq_zero_apply_eq_fst P hZ hmem
    have h2 := mutualInfo_eq_zero_apply_eq_mul (P.map Prod.fst) hXY x y
    simp only [PMF.map_comp] at h2
    have hmem' : ((y, z), x) ∈ (P.map fun t => ((t.1.2, t.2), t.1.1)).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨((x, y), z), hmem, rfl⟩
    have h3 := conditionalEntropy_eq_zero_apply_eq_fst _ hX hmem'
    have h4 : (P.map fun t => ((t.1.2, t.2), t.1.1)) ((y, z), x) = P ((x, y), z) := by
      rw [PMF.map_apply, tsum_eq_single ((x, y), z)]
      · simp
      · rintro ⟨⟨x', y'⟩, z'⟩ hne
        have hneq : ((y, z), x) ≠ ((y', z'), x') := fun heq =>
          hne (by cases heq; rfl)
        simp [hneq]
    have h5 := mutualInfo_eq_zero_apply_eq_mul (P.map fun t => (t.1.2, t.2)) hYZ y z
    simp only [PMF.map_comp] at h3 h5
    have h3' : (P.map fun t => ((t.1.2, t.2), t.1.1)) ((y, z), x) =
        (P.map fun t => (t.1.2, t.2)) (y, z) := h3
    have hprod : PX x * PY y = PY y * PZ z := by
      change (P.map (Prod.fst ∘ Prod.fst)) x * (P.map (Prod.snd ∘ Prod.fst)) y =
        (P.map (Prod.fst ∘ fun t => (t.1.2, t.2))) y * (P.map (Prod.snd ∘ fun t => (t.1.2, t.2))) z
      rw [← h2, ← h1, ← h4, h3', h5]
    have hy_supp : y ∈ PY.support := (PMF.mem_support_map_iff _ _ _).mpr ⟨((x, y), z), hmem, rfl⟩
    rw [mul_comm (PX x)] at hprod
    exact (ENNReal.mul_right_inj hy_supp (PMF.apply_ne_top PY y)).mp hprod
  obtain ⟨y₀, hy₀⟩ := PY.support_nonempty
  have hxy₀ : (x₁, y₀) ∈ (P.map Prod.fst).support := by
    have hmul := mutualInfo_eq_zero_apply_eq_mul (P.map Prod.fst) hXY x₁ y₀
    simp only [PMF.map_comp] at hmul
    change (P.map Prod.fst) (x₁, y₀) ≠ 0
    rw [hmul]
    exact mul_ne_zero hx₁ hy₀
  obtain ⟨⟨⟨x₁', y₀'⟩, z₀⟩, hmem₁, heq₁⟩ := (PMF.mem_support_map_iff _ _ _).mp hxy₀
  rcases Prod.mk.inj heq₁ with ⟨rfl, rfl⟩
  have hz₀ : z₀ ∈ PZ.support := (PMF.mem_support_map_iff _ _ _).mpr ⟨((x₁', y₀'), z₀), hmem₁, rfl⟩
  have hxz₀ : (x₂, z₀) ∈ (P.map fun t => (t.1.1, t.2)).support := by
    have hmul := mutualInfo_eq_zero_apply_eq_mul (P.map fun t => (t.1.1, t.2)) hXZ x₂ z₀
    simp only [PMF.map_comp] at hmul
    change (P.map fun t => (t.1.1, t.2)) (x₂, z₀) ≠ 0
    rw [hmul]
    exact mul_ne_zero hx₂ hz₀
  obtain ⟨⟨⟨x₂', y₁⟩, z₀'⟩, hmem₂, heq₂⟩ := (PMF.mem_support_map_iff _ _ _).mp hxz₀
  rcases Prod.mk.inj heq₂ with ⟨rfl, rfl⟩
  exact (heq_x_z x₁' y₀' z₀' hmem₁).trans (heq_x_z x₂' y₁ z₀' hmem₂).symm

private lemma entropy_eq_logb_card_of_const_on_support {α : Type*} [Finite α] (p : PMF α)
    (hconst : ∀ x y : α, x ∈ p.support → y ∈ p.support → p x = p y) :
    ∃ m : ℕ, 1 ≤ m ∧ entropy p = Real.logb 2 (m : ℝ) := by
  classical
  let := Fintype.ofFinite α
  let s : Finset α := Finset.univ.filter fun x => x ∈ p.support
  obtain ⟨x₀, hx₀⟩ := p.support_nonempty
  have hs : s.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀⟩⟩
  have hsum : (s.card : ℝ≥0∞) * p x₀ = 1 := by
    have h1 : ∑ x : α, p x = 1 := (tsum_fintype (f := fun x => p x)).symm.trans p.tsum_coe
    have h2 : ∑ x : α, p x = ∑ x ∈ s, p x := by
      symm
      refine Finset.sum_subset (Finset.subset_univ s) fun x _ hx => ?_
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, PMF.mem_support_iff,
        not_not] at hx
      exact hx
    have h3 : ∑ x ∈ s, p x = ∑ _x ∈ s, p x₀ :=
      Finset.sum_congr rfl fun x hx => hconst x x₀ (Finset.mem_filter.mp hx).2 hx₀
    rw [h2, h3, Finset.sum_const, nsmul_eq_mul] at h1
    exact h1
  have hpx₀ : p x₀ = (s.card : ℝ≥0∞)⁻¹ := by
    have hcard_ne0 : (s.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
    have hcard_top : (s.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top s.card
    rw [← ENNReal.mul_left_inj hcard_ne0 hcard_top, mul_comm (p x₀), hsum,
      ENNReal.inv_mul_cancel hcard_ne0 hcard_top]
  have hp_eq : p = PMF.uniformOfFinset s hs := by
    ext x
    by_cases hx : x ∈ s
    · simp only [PMF.uniformOfFinset_apply, hx, ↓reduceIte]
      rw [hconst x x₀ (Finset.mem_filter.mp hx).2 hx₀, hpx₀]
    · simp only [PMF.uniformOfFinset_apply, hx, ↓reduceIte]
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, PMF.mem_support_iff,
        not_not] at hx
      exact hx
  refine ⟨s.card, hs.card_pos, ?_⟩
  rw [hp_eq, entropy_uniformOfFinset s hs]

private lemma entVec_eq_entropy_map_one {n : ℕ} {α : Fin n → Type*} [∀ r, Finite (α r)]
    (P : PMF (∀ r, α r)) (i : Fin n) :
    entVec P {i} = entropy (P.map fun x => x i) := by
  unfold entVec
  have he : Function.Injective (fun y : (∀ r : ↥({i} : Finset (Fin n)), α r) => y ⟨i, by simp⟩) :=
    fun y₁ y₂ h => funext fun ⟨r, hr⟩ => by
      obtain rfl := Finset.mem_singleton.mp hr
      exact h
  rw [← entropy_map_of_injective _ he, PMF.map_comp]
  rfl

private lemma entVec_eq_entropy_map_pair {n : ℕ} {α : Fin n → Type*} [∀ r, Finite (α r)]
    (P : PMF (∀ r, α r)) (i j : Fin n) :
    entVec P ({i} ∪ {j}) = entropy (P.map fun x => (x i, x j)) := by
  unfold entVec
  let g : (∀ r : ↥(({i} ∪ {j} : Finset (Fin n))), α r) → α i × α j :=
    fun y => (y ⟨i, by simp⟩, y ⟨j, by simp⟩)
  have hg : Function.Injective g := fun y₁ y₂ h => funext fun ⟨r, hr⟩ => by
    rcases Finset.mem_union.mp hr with h1 | h2
    · obtain rfl := Finset.mem_singleton.mp h1
      exact congrArg Prod.fst h
    · obtain rfl := Finset.mem_singleton.mp h2
      exact congrArg Prod.snd h
  rw [← entropy_map_of_injective _ hg, PMF.map_comp]
  rfl

private lemma entVec_eq_entropy_map_triple {n : ℕ} {α : Fin n → Type*} [∀ r, Finite (α r)]
    (P : PMF (∀ r, α r)) (i j k : Fin n) :
    entVec P ({i} ∪ {j} ∪ {k}) = entropy (P.map fun x => ((x i, x j), x k)) := by
  unfold entVec
  let g : (∀ r : ↥(({i} ∪ {j} ∪ {k} : Finset (Fin n))), α r) → (α i × α j) × α k :=
    fun y => ((y ⟨i, by simp⟩, y ⟨j, by simp⟩), y ⟨k, by simp⟩)
  have hg : Function.Injective g := fun y₁ y₂ h => funext fun ⟨r, hr⟩ => by
    rcases Finset.mem_union.mp hr with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · obtain rfl := Finset.mem_singleton.mp h1
        exact congrArg (Prod.fst ∘ Prod.fst) h
      · obtain rfl := Finset.mem_singleton.mp h2
        exact congrArg (Prod.snd ∘ Prod.fst) h
    · obtain rfl := Finset.mem_singleton.mp h3
      exact congrArg Prod.snd h
  rw [← entropy_map_of_injective _ hg, PMF.map_comp]
  rfl

/-- **Three-variable pairwise-independent functional-determination uniformity lemma**
([ZhangYeung1997]): if an entropic vector `h ∈ EntropicRegion n` has three coordinates `i, j, k`
satisfying `h {i} = h {j} = h {k} = c` and
`h ({i} ∪ {j}) = h ({i} ∪ {k}) = h ({j} ∪ {k}) = h ({i} ∪ {j} ∪ {k}) = 2 * c`,
then `c = Real.logb 2 m` for some positive integer `m`. -/
theorem entropic_xor3_eq_logb_nat {n : ℕ} {h : Finset (Fin n) → ℝ} (hh : h ∈ EntropicRegion n)
    {i j k : Fin n} (c : ℝ)
    (hi : h {i} = c) (hj : h {j} = c) (hk : h {k} = c)
    (hij : h ({i} ∪ {j}) = 2 * c) (hik : h ({i} ∪ {k}) = 2 * c)
    (hjk : h ({j} ∪ {k}) = 2 * c) (hijk : h ({i} ∪ {j} ∪ {k}) = 2 * c) :
    ∃ m : ℕ, 1 ≤ m ∧ c = Real.logb 2 (m : ℝ) := by
  rcases hh with ⟨α, hfin, P, rfl⟩
  let P3 : PMF ((α i × α j) × α k) := P.map fun x => ((x i, x j), x k)
  rw [entVec_eq_entropy_map_one] at hi hj hk
  rw [entVec_eq_entropy_map_pair] at hij hik hjk
  rw [entVec_eq_entropy_map_triple] at hijk
  have hXY : mutualInfo (P3.map Prod.fst) = 0 := by
    have hEq : P3.map Prod.fst = P.map fun x => (x i, x j) := by
      simp only [P3, PMF.map_comp, Function.comp_def]
    rw [hEq, mutualInfo_map]
    linarith
  have hXZ : mutualInfo (P3.map fun t => (t.1.1, t.2)) = 0 := by
    have hEq : (P3.map fun t => (t.1.1, t.2)) = P.map fun x => (x i, x k) := by
      simp only [P3, PMF.map_comp, Function.comp_def]
    rw [hEq, mutualInfo_map]
    linarith
  have hYZ : mutualInfo (P3.map fun t => (t.1.2, t.2)) = 0 := by
    have hEq : (P3.map fun t => (t.1.2, t.2)) = P.map fun x => (x j, x k) := by
      simp only [P3, PMF.map_comp, Function.comp_def]
    rw [hEq, mutualInfo_map]
    linarith
  have hZ : conditionalEntropy P3 = 0 := by
    have hmi := mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy P3
    have hmap : mutualInfo P3 =
        entropy (P3.map Prod.fst) + entropy (P3.map Prod.snd) - entropy P3 := by
      simpa only [P3, PMF.map_comp, Function.comp_def] using
        mutualInfo_map P (fun x => (x i, x j)) (fun x => x k)
    have h1 : entropy (P3.map Prod.fst) = 2 * c := by
      simpa only [P3, PMF.map_comp, Function.comp_def] using hij
    have h2 : entropy (P3.map Prod.snd) = c := by
      simpa only [P3, PMF.map_comp, Function.comp_def] using hk
    linarith
  have hX : conditionalEntropy (P3.map fun t => ((t.1.2, t.2), t.1.1)) = 0 := by
    let Q := P3.map fun t => ((t.1.2, t.2), t.1.1)
    have hmi := mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy Q
    have hsw : entropy Q = entropy P3 :=
      entropy_map_of_injective P3 fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h => by
        cases h
        rfl
    have hmap : mutualInfo Q =
        entropy (Q.map Prod.fst) + entropy (Q.map Prod.snd) - entropy Q := by
      simpa only [Q, P3, PMF.map_comp, Function.comp_def] using
        mutualInfo_map P (fun x => (x j, x k)) (fun x => x i)
    have h1 : entropy (Q.map Prod.fst) = 2 * c := by
      simpa only [Q, P3, PMF.map_comp, Function.comp_def] using hjk
    have h2 : entropy (Q.map Prod.snd) = c := by
      simpa only [Q, P3, PMF.map_comp, Function.comp_def] using hi
    linarith
  have hconst := xor3_pmf_const_on_support P3 hXY hXZ hYZ hZ hX
  obtain ⟨m, hm1, hm_eq⟩ := entropy_eq_logb_card_of_const_on_support (P3.map fun t => t.1.1) hconst
  refine ⟨m, hm1, ?_⟩
  simp only [P3, PMF.map_comp, Function.comp_def] at hm_eq
  linarith

private noncomputable def xor3PMF (n : ℕ) : PMF (Fin n → Bool) :=
  (PMF.uniformOfFintype (Bool × Bool)).map fun q r =>
    if r.val = 0 then q.1 else if r.val = 1 then q.2 else if r.val = 2 then xor q.1 q.2 else false

private lemma xor3PMF_singletons {n : ℕ} (hn : 3 ≤ n) :
    entVec (xor3PMF n) {⟨0, by omega⟩} = 1 ∧
    entVec (xor3PMF n) {⟨1, by omega⟩} = 1 ∧
    entVec (xor3PMF n) {⟨2, by omega⟩} = 1 := by
  have hunif : ∀ f : Bool × Bool → Bool,
      ((PMF.uniformOfFintype (Bool × Bool)).map f) = PMF.uniformOfFintype Bool →
      entropy ((PMF.uniformOfFintype (Bool × Bool)).map f) = 1 := fun f hf => by
    rw [hf, entropy_uniform, Fintype.card_bool]
    exact Real.logb_self_eq_one (by norm_num)
  have hmap : ∀ f : Bool × Bool → Bool,
      (∀ b : Bool, (Finset.univ.filter fun q : Bool × Bool => f q = b).card = 2) →
      ((PMF.uniformOfFintype (Bool × Bool)).map f) = PMF.uniformOfFintype Bool := fun f hc => by
    ext b
    rw [PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply, Fintype.card_bool]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_prod, Fintype.card_bool,
      eq_comm (a := b)]
    rw [← Finset.sum_filter, Finset.sum_const, hc b, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [entVec_eq_entropy_map_one, xor3PMF, PMF.map_comp]
    exact hunif _ (hmap _ fun b => by
      simp only [Function.comp_def, ↓reduceIte]
      cases b <;> decide)
  · rw [entVec_eq_entropy_map_one, xor3PMF, PMF.map_comp]
    exact hunif _ (hmap _ fun b => by
      simp only [Function.comp_def, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
      cases b <;> decide)
  · rw [entVec_eq_entropy_map_one, xor3PMF, PMF.map_comp]
    exact hunif _ (hmap _ fun b => by
      simp only [Function.comp_def, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
        ↓reduceIte]
      cases b <;> decide)

private lemma xor3PMF_pairs_and_triple {n : ℕ} (hn : 3 ≤ n) :
    entVec (xor3PMF n) ({⟨0, by omega⟩} ∪ {⟨1, by omega⟩}) = 2 ∧
    entVec (xor3PMF n) ({⟨0, by omega⟩} ∪ {⟨2, by omega⟩}) = 2 ∧
    entVec (xor3PMF n) ({⟨1, by omega⟩} ∪ {⟨2, by omega⟩}) = 2 ∧
    entVec (xor3PMF n) ({⟨0, by omega⟩} ∪ {⟨1, by omega⟩} ∪ {⟨2, by omega⟩}) = 2 := by
  have hlog4 : entropy (PMF.uniformOfFintype (Bool × Bool)) = 2 := by
    rw [entropy_uniform, Fintype.card_prod, Fintype.card_bool]
    have h4 : ((2 * 2 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [entVec_eq_entropy_map_pair, xor3PMF, PMF.map_comp]
    rw [entropy_map_of_injective _ (fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
      simp only [Function.comp_def, ↓reduceIte, Prod.mk.injEq] at h
      exact Prod.ext h.1 h.2)]
    exact hlog4
  · rw [entVec_eq_entropy_map_pair, xor3PMF, PMF.map_comp]
    rw [entropy_map_of_injective _ (fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
      simp only [Function.comp_def, ↓reduceIte, Prod.mk.injEq, show (2 : ℕ) ≠ 0 by omega,
        show (2 : ℕ) ≠ 1 by omega] at h
      cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp_all)]
    exact hlog4
  · rw [entVec_eq_entropy_map_pair, xor3PMF, PMF.map_comp]
    rw [entropy_map_of_injective _ (fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
      simp only [Function.comp_def, ↓reduceIte, Prod.mk.injEq, show (1 : ℕ) ≠ 0 by omega,
        show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega] at h
      cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp_all)]
    exact hlog4
  · rw [entVec_eq_entropy_map_triple, xor3PMF, PMF.map_comp]
    rw [entropy_map_of_injective _ (fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
      simp only [Function.comp_def, ↓reduceIte, Prod.mk.injEq, show (1 : ℕ) ≠ 0 by omega] at h
      exact Prod.ext h.1.1 h.1.2)]
    exact hlog4

/-- **Non-closure of the entropic region for all `n ≥ 3`** ([ZhangYeung1997]):
`EntropicRegion n ⊂ AlmostEntropicCone n` ($\Gamma^*_n \subsetneq \overline{\Gamma^*_n}$),
witnessed by `(1 / 2) • entVec (xor3PMF n)`. -/
theorem entropicRegion_ssubset_almostEntropic {n : ℕ} (hn : 3 ≤ n) :
    EntropicRegion n ⊂ AlmostEntropicCone n := by
  refine ⟨subset_closure, fun hsub => ?_⟩
  let h : Finset (Fin n) → ℝ := (1 / 2 : ℝ) • entVec (xor3PMF n)
  have hh_alm : h ∈ AlmostEntropicCone n :=
    almostEntropicCone_smul_mem (by norm_num)
      (subset_closure ⟨fun _ => Bool, inferInstance, xor3PMF n, rfl⟩)
  have hh_ent : h ∈ EntropicRegion n := hsub hh_alm
  obtain ⟨hs0, hs1, hs2⟩ := xor3PMF_singletons hn
  obtain ⟨hp01, hp02, hp12, ht012⟩ := xor3PMF_pairs_and_triple hn
  obtain ⟨m, hm1, hm_log⟩ := entropic_xor3_eq_logb_nat hh_ent
    (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (k := ⟨2, by omega⟩) (1 / 2)
    (by simp only [h, Pi.smul_apply, smul_eq_mul, hs0]; norm_num)
    (by simp only [h, Pi.smul_apply, smul_eq_mul, hs1]; norm_num)
    (by simp only [h, Pi.smul_apply, smul_eq_mul, hs2]; norm_num)
    (by simp only [h, Pi.smul_apply, smul_eq_mul, hp01]; norm_num)
    (by simp only [h, Pi.smul_apply, smul_eq_mul, hp02]; norm_num)
    (by simp only [h, Pi.smul_apply, smul_eq_mul, hp12]; norm_num)
    (by simp only [h, Pi.smul_apply, smul_eq_mul, ht012]; norm_num)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hlog2 : Real.logb 2 ((m : ℝ) ^ (2 : ℕ)) = 1 := by
    rw [Real.logb_pow, ← hm_log]
    ring
  have hm2 : (m : ℝ) ^ (2 : ℕ) = 2 := by
    have hpow := Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
      (pow_pos hm_pos 2)
    rw [hlog2, Real.rpow_one] at hpow
    exact hpow.symm
  have hm2_nat : m ^ 2 = 2 := by exact_mod_cast hm2
  rcases m with _ | _ | m
  · norm_num at hm2_nat
  · norm_num at hm2_nat
  · simp only [pow_two, add_mul, mul_add] at hm2_nat
    omega

end NonClosure

/-! ### Section 2: Kaced–Romashchenko (2013) Essentially Conditional Ingleton `(I5')` -/

section ConditionalIngleton

/-- **Conditional Ingleton inequality `(I5')` on `AlmostEntropicCone n`**
([KacedRomashchenko2013], `arXiv:1207.5742v4`, §III-B, Corollary 1 `(I5')`, p. 8):
every `h ∈ AlmostEntropicCone n` satisfying `I(C; D | A) = 0` and `I(A; C | D) = 0` obeys
Ingleton's inequality `0 ≤ ingletonExpr h C D A B`. -/
theorem ingleton_of_condMutualInfo_eq_zero {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : h ∈ AlmostEntropicCone n) (A B C D : Finset (Fin n))
    (h1 : vecCondMutualInfo h C D A = 0) (h2 : vecCondMutualInfo h A C D = 0) :
    0 ≤ ingletonExpr h C D A B := by
  by_contra hneg
  push Not at hneg
  have hpos : 0 < -ingletonExpr h C D A B := by linarith
  obtain ⟨s, hs⟩ := exists_nat_gt (vecCondMutualInfo h A D C / (-ingletonExpr h C D A B))
  have hm := matusFirst_ineq_almostEntropic s hh A B C D
  unfold matusFirstExpr at hm
  rw [h1, h2] at hm
  have hmul : vecCondMutualInfo h A D C < (s : ℝ) * (-ingletonExpr h C D A B) :=
    (div_lt_iff₀ hpos).mp hs
  linarith

private noncomputable def krClaim5BasePMF (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    PMF (Fin 4) :=
  PMF.ofFintype
    (fun k : Fin 4 =>
      match k.val with
      | 0 => ENNReal.ofReal (1 / 2 - ε)
      | 1 => ENNReal.ofReal (1 / 2 - ε)
      | 2 => ENNReal.ofReal ε
      | _ => ENNReal.ofReal ε)
    (by
      rw [Fin.sum_univ_four]
      change ENNReal.ofReal (1 / 2 - ε) + ENNReal.ofReal (1 / 2 - ε) +
        ENNReal.ofReal ε + ENNReal.ofReal ε = 1
      rw [← ENNReal.ofReal_add (by linarith) (by linarith),
        ← ENNReal.ofReal_add (by linarith) hε0.le,
        ← ENNReal.ofReal_add (by linarith) hε0.le,
        show (1 / 2 - ε) + (1 / 2 - ε) + ε + ε = 1 by ring, ENNReal.ofReal_one])

private def krClaim5Tuple {n : ℕ} (k : Fin 4) (r : Fin n) : Bool :=
  match k.val with
  | 0 => false
  | 1 => r.val = 0 ∨ r.val = 3
  | 2 => r.val = 1 ∨ r.val = 2
  | _ => r.val = 0 ∨ r.val = 1

private noncomputable def krClaim5PMF {n : ℕ} (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    PMF (Fin n → Bool) :=
  (krClaim5BasePMF ε hε0 hε1).map krClaim5Tuple

private lemma krClaim5Base_apply (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    (krClaim5BasePMF ε hε0 hε1 0).toReal = 1 / 2 - ε ∧
    (krClaim5BasePMF ε hε0 hε1 1).toReal = 1 / 2 - ε ∧
    (krClaim5BasePMF ε hε0 hε1 2).toReal = ε ∧
    (krClaim5BasePMF ε hε0 hε1 3).toReal = ε := by
  have h12 : 0 ≤ 1 / 2 - ε := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ENNReal.toReal_ofReal h12
  · exact ENNReal.toReal_ofReal h12
  · exact ENNReal.toReal_ofReal hε0.le
  · exact ENNReal.toReal_ofReal hε0.le

private lemma entropy_krClaim5_base (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    entropy (krClaim5BasePMF ε hε0 hε1) =
      (2 * Real.negMulLog (1 / 2 - ε) + 2 * Real.negMulLog ε) / Real.log 2 := by
  rw [entropy_eq_sum, Fin.sum_univ_four]
  obtain ⟨h0, h1, h2, h3⟩ := krClaim5Base_apply ε hε0 hε1
  rw [h0, h1, h2, h3]
  ring

private lemma krClaim5Base_map_toReal {β : Type*} [DecidableEq β]
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (f : Fin 4 → β) (y : β) :
    (((krClaim5BasePMF ε hε0 hε1).map f) y).toReal =
      ∑ k : Fin 4, (if f k = y then (krClaim5BasePMF ε hε0 hε1 k).toReal else 0) := by
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun k _ => by split_ifs <;> simp [PMF.apply_ne_top]]
  refine Finset.sum_congr rfl fun k _ => by
    by_cases h : f k = y
    · simp only [h, ↓reduceIte]
    · simp only [h, Ne.symm h, ↓reduceIte, ENNReal.toReal_zero]

private lemma entropy_map_fin4_bool (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (f : Fin 4 → Bool) (wF wT : ℝ)
    (hF : ∑ k : Fin 4, (if f k = false then (krClaim5BasePMF ε hε0 hε1 k).toReal else 0) = wF)
    (hT : ∑ k : Fin 4, (if f k = true then (krClaim5BasePMF ε hε0 hε1 k).toReal else 0) = wT) :
    entropy ((krClaim5BasePMF ε hε0 hε1).map f) =
      (Real.negMulLog wF + Real.negMulLog wT) / Real.log 2 := by
  rw [entropy_eq_sum, Fintype.sum_bool,
    krClaim5Base_map_toReal ε hε0 hε1 f true, krClaim5Base_map_toReal ε hε0 hε1 f false,
    hF, hT, add_comm]

private lemma entropy_map_fin4_pair (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (f : Fin 4 → Bool × Bool) (w00 w01 w10 w11 : ℝ)
    (h00 : ∑ k : Fin 4,
      (if f k = (false, false) then (krClaim5BasePMF ε hε0 hε1 k).toReal else 0) = w00)
    (h01 : ∑ k : Fin 4,
      (if f k = (false, true) then (krClaim5BasePMF ε hε0 hε1 k).toReal else 0) = w01)
    (h10 : ∑ k : Fin 4,
      (if f k = (true, false) then (krClaim5BasePMF ε hε0 hε1 k).toReal else 0) = w10)
    (h11 : ∑ k : Fin 4,
      (if f k = (true, true) then (krClaim5BasePMF ε hε0 hε1 k).toReal else 0) = w11) :
    entropy ((krClaim5BasePMF ε hε0 hε1).map f) =
      (Real.negMulLog w00 + Real.negMulLog w01 + Real.negMulLog w10 + Real.negMulLog w11) /
        Real.log 2 := by
  rw [entropy_eq_sum, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool,
    krClaim5Base_map_toReal ε hε0 hε1 f (true, true),
    krClaim5Base_map_toReal ε hε0 hε1 f (true, false),
    krClaim5Base_map_toReal ε hε0 hε1 f (false, true),
    krClaim5Base_map_toReal ε hε0 hε1 f (false, false), h00, h01, h10, h11]
  ring

private lemma krClaim5_singletons {n : ℕ} (hn : 4 ≤ n) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    let h := entVec (krClaim5PMF (n := n) ε hε0 hε1)
    h {⟨0, by omega⟩} = (2 * Real.negMulLog (1 / 2)) / Real.log 2 ∧
    h {⟨1, by omega⟩} = (Real.negMulLog (1 - 2 * ε) + Real.negMulLog (2 * ε)) / Real.log 2 ∧
    h {⟨2, by omega⟩} = (Real.negMulLog (1 - ε) + Real.negMulLog ε) / Real.log 2 ∧
    h {⟨3, by omega⟩} = (Real.negMulLog (1 / 2 + ε) + Real.negMulLog (1 / 2 - ε)) / Real.log 2 := by
  obtain ⟨h0, h1, h2, h3⟩ := krClaim5Base_apply ε hε0 hε1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [entVec_eq_entropy_map_one, krClaim5PMF, PMF.map_comp]
    rw [entropy_map_fin4_bool ε hε0 hε1 _ (1 / 2) (1 / 2)
      (by simp [Fin.sum_univ_four, krClaim5Tuple, h0, h2])
      (by simp [Fin.sum_univ_four, krClaim5Tuple, h1, h3])]
    ring
  · rw [entVec_eq_entropy_map_one, krClaim5PMF, PMF.map_comp]
    exact entropy_map_fin4_bool ε hε0 hε1 _ (1 - 2 * ε) (2 * ε)
      (by
        simp [Fin.sum_univ_four, krClaim5Tuple, h0, h1]
        ring)
      (by
        simp [Fin.sum_univ_four, krClaim5Tuple, h2, h3]
        ring)
  · rw [entVec_eq_entropy_map_one, krClaim5PMF, PMF.map_comp]
    exact entropy_map_fin4_bool ε hε0 hε1 _ (1 - ε) ε
      (by
        simp [Fin.sum_univ_four, krClaim5Tuple, h0, h1, h3]
        ring)
      (by simp [Fin.sum_univ_four, krClaim5Tuple, h2])
  · rw [entVec_eq_entropy_map_one, krClaim5PMF, PMF.map_comp]
    exact entropy_map_fin4_bool ε hε0 hε1 _ (1 / 2 + ε) (1 / 2 - ε)
      (by simp [Fin.sum_univ_four, krClaim5Tuple, h0, h2, h3])
      (by simp [Fin.sum_univ_four, krClaim5Tuple, h1])

private lemma krClaim5_pairs_a {n : ℕ} (hn : 4 ≤ n) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    let h := entVec (krClaim5PMF (n := n) ε hε0 hε1)
    let base := (2 * Real.negMulLog (1 / 2 - ε) + 2 * Real.negMulLog ε) / Real.log 2
    h ({⟨0, by omega⟩} ∪ {⟨1, by omega⟩}) = base ∧
    h ({⟨2, by omega⟩} ∪ {⟨0, by omega⟩}) =
      (Real.negMulLog (1 / 2 - ε) + Real.negMulLog (1 / 2) + Real.negMulLog ε) / Real.log 2 ∧
    h ({⟨3, by omega⟩} ∪ {⟨0, by omega⟩}) =
      (Real.negMulLog (1 / 2) + Real.negMulLog ε + Real.negMulLog (1 / 2 - ε)) / Real.log 2 := by
  obtain ⟨h0, h1, h2, h3⟩ := krClaim5Base_apply ε hε0 hε1
  refine ⟨?_, ?_, ?_⟩
  · rw [entVec_eq_entropy_map_pair, krClaim5PMF, PMF.map_comp,
      entropy_map_of_injective _ (fun a b hab => by
        fin_cases a <;> fin_cases b <;> simp [krClaim5Tuple] at hab ⊢)]
    exact entropy_krClaim5_base ε hε0 hε1
  · rw [entVec_eq_entropy_map_pair, krClaim5PMF, PMF.map_comp,
      entropy_map_fin4_pair ε hε0 hε1 _ (1 / 2 - ε) (1 / 2) ε 0
        (by simp [Fin.sum_univ_four, krClaim5Tuple, h0])
        (by simp [Fin.sum_univ_four, krClaim5Tuple, h1, h3])
        (by simp [Fin.sum_univ_four, krClaim5Tuple, h2])
        (by simp [Fin.sum_univ_four, krClaim5Tuple])]
    simp [Real.negMulLog_zero]
  · rw [entVec_eq_entropy_map_pair, krClaim5PMF, PMF.map_comp,
      entropy_map_fin4_pair ε hε0 hε1 _ (1 / 2) ε 0 (1 / 2 - ε)
        (by simp [Fin.sum_univ_four, krClaim5Tuple, h0, h2])
        (by simp [Fin.sum_univ_four, krClaim5Tuple, h3])
        (by simp [Fin.sum_univ_four, krClaim5Tuple])
        (by simp [Fin.sum_univ_four, krClaim5Tuple, h1])]
    simp [Real.negMulLog_zero]

private lemma krClaim5_pairs_b {n : ℕ} (hn : 4 ≤ n) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    let h := entVec (krClaim5PMF (n := n) ε hε0 hε1)
    h ({⟨2, by omega⟩} ∪ {⟨1, by omega⟩}) =
      (Real.negMulLog (1 - 2 * ε) + Real.negMulLog ε + Real.negMulLog ε) / Real.log 2 ∧
    h ({⟨3, by omega⟩} ∪ {⟨1, by omega⟩}) =
      (Real.negMulLog (1 / 2 - ε) + Real.negMulLog (2 * ε) + Real.negMulLog (1 / 2 - ε)) /
        Real.log 2 ∧
    h ({⟨2, by omega⟩} ∪ {⟨3, by omega⟩}) =
      (Real.negMulLog (1 / 2) + Real.negMulLog (1 / 2 - ε) + Real.negMulLog ε) / Real.log 2 := by
  obtain ⟨h0, h1, h2, h3⟩ := krClaim5Base_apply ε hε0 hε1
  refine ⟨?_, ?_, ?_⟩
  · rw [entVec_eq_entropy_map_pair, krClaim5PMF, PMF.map_comp,
      entropy_map_fin4_pair ε hε0 hε1 _ (1 - 2 * ε) ε 0 ε
        (by
          simp [Fin.sum_univ_four, krClaim5Tuple, h0, h1]
          ring)
        (by simp [Fin.sum_univ_four, krClaim5Tuple, h3])
        (by simp [Fin.sum_univ_four, krClaim5Tuple])
        (by simp [Fin.sum_univ_four, krClaim5Tuple, h2])]
    simp [Real.negMulLog_zero]
  · rw [entVec_eq_entropy_map_pair, krClaim5PMF, PMF.map_comp,
      entropy_map_fin4_pair ε hε0 hε1 _ (1 / 2 - ε) (2 * ε) (1 / 2 - ε) 0
        (by simp [Fin.sum_univ_four, krClaim5Tuple, h0])
        (by
          simp [Fin.sum_univ_four, krClaim5Tuple, h2, h3]
          ring)
        (by simp [Fin.sum_univ_four, krClaim5Tuple, h1])
        (by simp [Fin.sum_univ_four, krClaim5Tuple])]
    simp [Real.negMulLog_zero]
  · rw [entVec_eq_entropy_map_pair, krClaim5PMF, PMF.map_comp,
      entropy_map_fin4_pair ε hε0 hε1 _ (1 / 2) (1 / 2 - ε) ε 0
        (by simp [Fin.sum_univ_four, krClaim5Tuple, h0, h3])
        (by simp [Fin.sum_univ_four, krClaim5Tuple, h1])
        (by simp [Fin.sum_univ_four, krClaim5Tuple, h2])
        (by simp [Fin.sum_univ_four, krClaim5Tuple])]
    simp [Real.negMulLog_zero]

private lemma krClaim5_triples {n : ℕ} (hn : 4 ≤ n) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    let h := entVec (krClaim5PMF (n := n) ε hε0 hε1)
    let base := (2 * Real.negMulLog (1 / 2 - ε) + 2 * Real.negMulLog ε) / Real.log 2
    h ({⟨2, by omega⟩} ∪ {⟨3, by omega⟩} ∪ {⟨0, by omega⟩}) = base ∧
    h ({⟨2, by omega⟩} ∪ {⟨3, by omega⟩} ∪ {⟨1, by omega⟩}) = base ∧
    h ({⟨0, by omega⟩} ∪ {⟨2, by omega⟩} ∪ {⟨3, by omega⟩}) = base := by
  refine ⟨?_, ?_, ?_⟩
  · rw [entVec_eq_entropy_map_triple, krClaim5PMF, PMF.map_comp,
      entropy_map_of_injective _ (fun a b hab => by
        fin_cases a <;> fin_cases b <;> simp [krClaim5Tuple] at hab ⊢)]
    exact entropy_krClaim5_base ε hε0 hε1
  · rw [entVec_eq_entropy_map_triple, krClaim5PMF, PMF.map_comp,
      entropy_map_of_injective _ (fun a b hab => by
        fin_cases a <;> fin_cases b <;> simp [krClaim5Tuple] at hab ⊢)]
    exact entropy_krClaim5_base ε hε0 hε1
  · rw [entVec_eq_entropy_map_triple, krClaim5PMF, PMF.map_comp,
      entropy_map_of_injective _ (fun a b hab => by
        fin_cases a <;> fin_cases b <;> simp [krClaim5Tuple] at hab ⊢)]
    exact entropy_krClaim5_base ε hε0 hε1

private lemma krClaim5_info_identities {n : ℕ} (hn : 4 ≤ n) (ε : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    let h := entVec (krClaim5PMF (n := n) ε hε0 hε1)
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let i2 : Fin n := ⟨2, by omega⟩
    let i3 : Fin n := ⟨3, by omega⟩
    vecCondMutualInfo h {i2} {i3} {i0} = 0 ∧
    ingletonExpr h {i2} {i3} {i0} {i1} =
      -((Real.negMulLog (1 - ε) + Real.negMulLog (1 / 2 + ε) - Real.negMulLog (1 / 2)) /
        Real.log 2) ∧
    vecCondMutualInfo h {i0} {i2} {i3} =
      (2 * Real.negMulLog (1 / 2) - Real.negMulLog (1 / 2 + ε) - Real.negMulLog (1 / 2 - ε)) /
        Real.log 2 := by
  intro h i0 i1 i2 i3
  obtain ⟨hs0, hs1, hs2, hs3⟩ := krClaim5_singletons hn ε hε0 hε1
  obtain ⟨hp01, hp20, hp30⟩ := krClaim5_pairs_a hn ε hε0 hε1
  obtain ⟨hp21, hp31, hp23⟩ := krClaim5_pairs_b hn ε hε0 hε1
  obtain ⟨ht230, ht231, ht023⟩ := krClaim5_triples hn ε hε0 hε1
  have h03 : h ({i0} ∪ {i3}) = h ({i3} ∪ {i0}) := by rw [Finset.union_comm]
  have hnml_half : ∀ u : ℝ, 0 < u →
      2 * Real.negMulLog (u / 2) = Real.negMulLog u + u * Real.log 2 := fun u hu => by
    simp only [Real.negMulLog, Real.log_div hu.ne' (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  have hI01 : vecMutualInfo h {i0} {i1} = 0 := by
    dsimp only [vecMutualInfo, h, i0, i1]
    rw [hs0, hs1, hp01]
    have h1 := hnml_half (1 - 2 * ε) (by linarith)
    have h2 := hnml_half (2 * ε) (by linarith)
    have hsub1 : (1 - 2 * ε) / 2 = 1 / 2 - ε := by ring
    have hsub2 : 2 * ε / 2 = ε := by ring
    have hn12 : 2 * Real.negMulLog (1 / 2) = Real.log 2 := by
      simp only [Real.negMulLog, one_div, Real.log_inv]
      ring
    rw [hsub1] at h1
    rw [hsub2] at h2
    rw [hn12]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hnum : Real.log 2 + (Real.negMulLog (1 - 2 * ε) + Real.negMulLog (2 * ε)) -
        (2 * Real.negMulLog (1 / 2 - ε) + 2 * Real.negMulLog ε) = 0 := by linarith
    rw [← add_div, ← sub_div, hnum, zero_div]
  have hICDA : vecCondMutualInfo h {i2} {i3} {i0} = 0 := by
    dsimp only [vecCondMutualInfo, h, i0, i2, i3]
    rw [hp20, hp30, ht230, hs0]
    ring
  have hICDB : vecCondMutualInfo h {i2} {i3} {i1} = 0 := by
    dsimp only [vecCondMutualInfo, h, i1, i2, i3]
    rw [hp21, hp31, ht231, hs1]
    ring
  refine ⟨hICDA, ?_, ?_⟩
  · unfold ingletonExpr
    rw [hICDA, hICDB, hI01]
    dsimp only [vecMutualInfo, h, i2, i3]
    rw [hs2, hs3, hp23]
    ring
  · unfold vecCondMutualInfo
    rw [h03]
    dsimp only [h, i0, i2, i3]
    rw [hp30, hp23, ht023, hs3]
    ring

private lemma krClaim5_log_bounds (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ε * Real.log 2 - 3 * ε ^ 2 ≤
      Real.negMulLog (1 - ε) + Real.negMulLog (1 / 2 + ε) - Real.negMulLog (1 / 2) ∧
    0 ≤ 2 * Real.negMulLog (1 / 2) - Real.negMulLog (1 / 2 + ε) - Real.negMulLog (1 / 2 - ε) ∧
    2 * Real.negMulLog (1 / 2) - Real.negMulLog (1 / 2 + ε) - Real.negMulLog (1 / 2 - ε) ≤
      4 * ε ^ 2 := by
  have hlog_p : Real.log (1 / 2 + ε) = Real.log (1 + 2 * ε) - Real.log 2 := by
    rw [show 1 / 2 + ε = (1 + 2 * ε) / 2 by ring,
      Real.log_div (by linarith) (by norm_num)]
  have hlog_m : Real.log (1 / 2 - ε) = Real.log (1 - 2 * ε) - Real.log 2 := by
    rw [show 1 / 2 - ε = (1 - 2 * ε) / 2 by ring,
      Real.log_div (by linarith) (by norm_num)]
  have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  have hle1 : Real.log (1 - ε) ≤ -ε := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - ε)
    linarith
  have hle2 : Real.log (1 + 2 * ε) ≤ 2 * ε := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + 2 * ε)
    linarith
  have hle3 : Real.log (1 - 2 * ε) ≤ -(2 * ε) := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - 2 * ε)
    linarith
  refine ⟨?_, ?_, ?_⟩
  · simp only [Real.negMulLog, hlog_p, hlog_half]
    have h1 : (1 - ε) * Real.log (1 - ε) ≤ (1 - ε) * (-ε) :=
      mul_le_mul_of_nonneg_left hle1 (by linarith)
    have h2 : (1 / 2 + ε) * Real.log (1 + 2 * ε) ≤ (1 / 2 + ε) * (2 * ε) :=
      mul_le_mul_of_nonneg_left hle2 (by linarith)
    nlinarith
  · simp only [Real.negMulLog, hlog_p, hlog_m, hlog_half]
    have hge1 : 1 - (1 + 2 * ε)⁻¹ ≤ Real.log (1 + 2 * ε) :=
      Real.one_sub_inv_le_log_of_pos (by linarith)
    have hge2 : 1 - (1 - 2 * ε)⁻¹ ≤ Real.log (1 - 2 * ε) :=
      Real.one_sub_inv_le_log_of_pos (by linarith)
    have h1 : (1 / 2 + ε) * (1 - (1 + 2 * ε)⁻¹) = ε := by
      field_simp [show (1 + 2 * ε : ℝ) ≠ 0 by linarith]
      ring
    have h2 : (1 / 2 - ε) * (1 - (1 - 2 * ε)⁻¹) = -ε := by
      field_simp [show (1 - 2 * ε : ℝ) ≠ 0 by linarith]
      ring
    have hm1 := mul_le_mul_of_nonneg_left hge1 (by linarith : 0 ≤ 1 / 2 + ε)
    have hm2 := mul_le_mul_of_nonneg_left hge2 (by linarith : 0 ≤ 1 / 2 - ε)
    linarith
  · simp only [Real.negMulLog, hlog_p, hlog_m, hlog_half]
    have hm1 := mul_le_mul_of_nonneg_left hle2 (by linarith : 0 ≤ 1 / 2 + ε)
    have hm2 := mul_le_mul_of_nonneg_left hle3 (by linarith : 0 ≤ 1 / 2 - ε)
    nlinarith

/-- **Non-relaxability of conditional Ingleton `(I5')` on `EntropicRegion n`**
([KacedRomashchenko2013], `arXiv:1207.5742v4`, §IV-A, Theorem 3 & Claim 5, eq. (9), pp. 9, 11):
for every `n ≥ 4` and all real multipliers `l₁ l₂ : ℝ`, there exists `h ∈ EntropicRegion n`
violating the linear relaxation `0 ≤ □(C, D; A, B) + l₁ · I(C; D | A) + l₂ · I(A; C | D)`. -/
theorem ingleton_condMutualInfo_not_relaxable {n : ℕ} (hn : 4 ≤ n) (l₁ l₂ : ℝ) :
    ∃ h ∈ EntropicRegion n,
      ingletonExpr h {⟨2, by omega⟩} {⟨3, by omega⟩} {⟨0, by omega⟩} {⟨1, by omega⟩} +
        l₁ * vecCondMutualInfo h {⟨2, by omega⟩} {⟨3, by omega⟩} {⟨0, by omega⟩} +
        l₂ * vecCondMutualInfo h {⟨0, by omega⟩} {⟨2, by omega⟩} {⟨3, by omega⟩} < 0 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c : ℝ := 3 + 4 * |l₂|
  have hc : 0 < c := by positivity
  let ε : ℝ := min (1 / 4) (Real.log 2 / (2 * c))
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hlog2 (by positivity))
  have hε1 : ε < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hε_le : ε ≤ Real.log 2 / (2 * c) := min_le_right _ _
  refine ⟨entVec (krClaim5PMF (n := n) ε hε0 hε1),
    ⟨fun _ => Bool, inferInstance, krClaim5PMF ε hε0 hε1, rfl⟩, ?_⟩
  obtain ⟨hICDA, hIng, hIACD⟩ := krClaim5_info_identities hn ε hε0 hε1
  obtain ⟨hLB, hNN, hUB⟩ := krClaim5_log_bounds ε hε0 hε1
  rw [hICDA, hIng, hIACD, mul_zero, add_zero]
  have hmul_c : c * ε ≤ Real.log 2 / 2 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * c)).mp hε_le
    linarith
  have hl2_le : l₂ * (2 * Real.negMulLog (1 / 2) - Real.negMulLog (1 / 2 + ε) -
      Real.negMulLog (1 / 2 - ε)) ≤ |l₂| * (4 * ε ^ 2) :=
    (mul_le_mul_of_nonneg_right (le_abs_self l₂) hNN).trans
      (mul_le_mul_of_nonneg_left hUB (abs_nonneg l₂))
  have hnum_neg : -(Real.negMulLog (1 - ε) + Real.negMulLog (1 / 2 + ε) - Real.negMulLog (1 / 2)) +
      l₂ * (2 * Real.negMulLog (1 / 2) - Real.negMulLog (1 / 2 + ε) -
        Real.negMulLog (1 / 2 - ε)) < 0 := by
    have hce : c * ε ^ 2 ≤ (Real.log 2 / 2) * ε := by
      calc c * ε ^ 2 = (c * ε) * ε := by ring
        _ ≤ (Real.log 2 / 2) * ε := mul_le_mul_of_nonneg_right hmul_c hε0.le
    have hsplit : c * ε ^ 2 = 3 * ε ^ 2 + |l₂| * (4 * ε ^ 2) := by
      dsimp only [c]
      ring
    nlinarith
  have hdiv : (-(Real.negMulLog (1 - ε) + Real.negMulLog (1 / 2 + ε) - Real.negMulLog (1 / 2)) +
      l₂ * (2 * Real.negMulLog (1 / 2) - Real.negMulLog (1 / 2 + ε) -
        Real.negMulLog (1 / 2 - ε))) / Real.log 2 < 0 :=
    div_neg_of_neg_of_pos hnum_neg hlog2
  linarith [show -((Real.negMulLog (1 - ε) + Real.negMulLog (1 / 2 + ε) - Real.negMulLog (1 / 2)) /
      Real.log 2) +
    l₂ * ((2 * Real.negMulLog (1 / 2) - Real.negMulLog (1 / 2 + ε) -
      Real.negMulLog (1 / 2 - ε)) / Real.log 2) =
    (-(Real.negMulLog (1 - ε) + Real.negMulLog (1 / 2 + ε) - Real.negMulLog (1 / 2)) +
      l₂ * (2 * Real.negMulLog (1 / 2) - Real.negMulLog (1 / 2 + ε) -
        Real.negMulLog (1 / 2 - ε))) / Real.log 2 by ring]

end ConditionalIngleton

/-! ### Section 3: Chan–Yeung (2002) Group Density & Linear-Inequality Equivalence -/

section ChanYeungDensity

private def typeClass {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (N : ℕ) (count : Ω → ℕ) :
    Finset (Fin N → Ω) :=
  Finset.univ.filter fun x : Fin N → Ω =>
    ∀ ω : Ω, (Finset.univ.filter fun t : Fin N => x t = ω).card = count ω

private noncomputable def empiricalPMF {Ω : Type*} [Fintype Ω] (N : ℕ) (hN : 0 < N)
    (count : Ω → ℕ) (hsum : ∑ ω : Ω, count ω = N) : PMF Ω :=
  PMF.ofFintype (fun ω => ENNReal.ofReal ((count ω : ℝ) / (N : ℝ))) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ => by positivity), ← Finset.sum_div]
    have hR : (∑ ω : Ω, (count ω : ℝ)) = (N : ℝ) := by exact_mod_cast hsum
    have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [hR, div_self hNne, ENNReal.ofReal_one])

private lemma empiricalPMF_toReal {Ω : Type*} [Fintype Ω] (N : ℕ) (hN : 0 < N)
    (count : Ω → ℕ) (hsum : ∑ ω : Ω, count ω = N) (ω : Ω) :
    (empiricalPMF N hN count hsum ω).toReal = (count ω : ℝ) / (N : ℝ) := by
  simp only [empiricalPMF, PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (by positivity)

private lemma factorial_mul_pow_le (a b : ℕ) (ha : 0 < a) :
    a.factorial * a ^ b ≤ b.factorial * a ^ a := by
  rcases le_total a b with hab | hba
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [pow_add, mul_comm a.factorial, mul_assoc, mul_comm (a ^ d), mul_comm (a + d).factorial]
    refine Nat.mul_le_mul_left (a ^ a) ?_
    clear hab
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, Nat.factorial_succ, pow_succ, mul_comm (a + d + 1), ← mul_assoc]
      exact Nat.mul_le_mul ih (by omega)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
    rw [pow_add, ← mul_assoc]
    have hstep : ∀ k : ℕ, k ≤ d → (b + k).factorial ≤ b.factorial * (b + d) ^ k := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [← Nat.add_assoc, Nat.factorial_succ, pow_succ, mul_comm (b + k + 1), ← mul_assoc]
        exact Nat.mul_le_mul (ih (by omega)) (by omega)
    have hmul := Nat.mul_le_mul_right ((b + d) ^ b) (hstep d le_rfl)
    simpa [mul_assoc, mul_comm, mul_left_comm] using hmul

private lemma typeClass_succ_fiber_card {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (N : ℕ) (count : Ω → ℕ) (ω₀ : Ω) (hpos : 0 < count ω₀) :
    ((typeClass (N + 1) count).filter fun x => x (Fin.last N) = ω₀).card =
      (typeClass N (Function.update count ω₀ (count ω₀ - 1))).card := by
  refine Finset.card_bij (fun x _ => fun t : Fin N => x t.castSucc) ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxT, hxlast⟩
    simp only [typeClass, Finset.mem_filter] at hxT ⊢
    refine ⟨Finset.mem_univ _, fun ω => ?_⟩
    have hcnt := hxT.2 ω
    have hsplit : (Finset.univ.filter fun t : Fin (N + 1) => x t = ω).card =
        (Finset.univ.filter fun t : Fin N => x t.castSucc = ω).card +
        (if ω₀ = ω then 1 else 0) := by
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc, hxlast]
    by_cases hω : ω = ω₀
    · subst hω
      simp only [Function.update_self, ↓reduceIte] at hsplit ⊢
      omega
    · have hne : ω₀ ≠ ω := fun h => hω h.symm
      simp only [Function.update_of_ne hω, hne, ↓reduceIte, add_zero] at hsplit ⊢
      omega
  · intro x₁ hx₁ x₂ hx₂ heq
    rw [Finset.mem_filter] at hx₁ hx₂
    funext t
    refine Fin.lastCases ?_ (fun i => congrFun heq i) t
    rw [hx₁.2, hx₂.2]
  · intro y hy
    rw [typeClass, Finset.mem_filter] at hy
    let x : Fin (N + 1) → Ω := Fin.snoc y ω₀
    refine ⟨x, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨?_, by dsimp only [x]; exact Fin.snoc_last _ _⟩
      rw [typeClass, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun ω => ?_⟩
      have hsplit : (Finset.univ.filter fun t : Fin (N + 1) => x t = ω).card =
          (Finset.univ.filter fun t : Fin N => y t = ω).card + (if ω₀ = ω then 1 else 0) := by
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun t _ => ?_
          have ht : x t.castSucc = y t := by dsimp only [x]; exact Fin.snoc_castSucc _ _ _
          by_cases h : y t = ω <;> simp [ht, h]
        · have hl : x (Fin.last N) = ω₀ := by dsimp only [x]; exact Fin.snoc_last _ _
          by_cases h : ω₀ = ω <;> simp [hl, h]
      have hyc := hy.2 ω
      by_cases hω : ω = ω₀
      · subst hω
        simp only [Function.update_self, ↓reduceIte] at hyc hsplit
        omega
      · have hne : ω₀ ≠ ω := fun h => hω h.symm
        simp only [Function.update_of_ne hω, hne, ↓reduceIte, add_zero] at hyc hsplit
        omega
    · funext t
      dsimp only [x]
      exact Fin.snoc_castSucc _ _ _

private lemma typeClass_succ_card_eq_sum {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (N : ℕ) (count : Ω → ℕ) :
    (typeClass (N + 1) count).card =
      ∑ ω₀ : Ω, (if 0 < count ω₀ then
        (typeClass N (Function.update count ω₀ (count ω₀ - 1))).card else 0) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x : Fin (N + 1) → Ω => x (Fin.last N))
    (s := typeClass (N + 1) count) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun ω₀ _ => ?_
  by_cases hpos : 0 < count ω₀
  · simp only [hpos, ↓reduceIte]
    exact typeClass_succ_fiber_card N count ω₀ hpos
  · simp only [hpos, ↓reduceIte]
    have h0 : count ω₀ = 0 := Nat.eq_zero_of_not_pos hpos
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx hlast
    have hc := (Finset.mem_filter.mp hx).2 ω₀
    have hpos_c : 0 < (Finset.univ.filter fun t : Fin (N + 1) => x t = ω₀).card :=
      Finset.card_pos.mpr ⟨Fin.last N, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast⟩⟩
    omega

private lemma typeClass_succ_update_prod_factorial {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (count : Ω → ℕ) (ω₀ : Ω) (hpos : 0 < count ω₀) :
    let c' := Function.update count ω₀ (count ω₀ - 1)
    (∑ ω : Ω, c' ω) + 1 = ∑ ω : Ω, count ω ∧
    ∏ ω : Ω, (count ω).factorial = count ω₀ * ∏ ω : Ω, (c' ω).factorial := by
  intro c'
  refine ⟨?_, ?_⟩
  · have h1 := Finset.add_sum_erase Finset.univ count (Finset.mem_univ ω₀)
    have h2 := Finset.add_sum_erase Finset.univ c' (Finset.mem_univ ω₀)
    have her : ∑ ω ∈ Finset.univ.erase ω₀, c' ω = ∑ ω ∈ Finset.univ.erase ω₀, count ω :=
      Finset.sum_congr rfl fun ω hω => Function.update_of_ne (Finset.ne_of_mem_erase hω) _ _
    have hc0 : c' ω₀ = count ω₀ - 1 := Function.update_self _ _ _
    omega
  · rw [← Finset.mul_prod_erase Finset.univ (fun ω => (count ω).factorial) (Finset.mem_univ ω₀),
      ← Finset.mul_prod_erase Finset.univ (fun ω => (c' ω).factorial) (Finset.mem_univ ω₀)]
    have her : ∏ ω ∈ Finset.univ.erase ω₀, (c' ω).factorial =
        ∏ ω ∈ Finset.univ.erase ω₀, (count ω).factorial :=
      Finset.prod_congr rfl fun ω hω => by
        rw [show c' ω = count ω from Function.update_of_ne (Finset.ne_of_mem_erase hω) _ _]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hfac : (count ω₀).factorial = count ω₀ * (c' ω₀).factorial := by
      rw [show c' ω₀ = count ω₀ - 1 from Function.update_self _ _ _, hk,
        Nat.factorial_succ, Nat.succ_sub_one]
    rw [her, hfac, mul_assoc]

private lemma typeClass_card_mul_prod_factorial {Ω : Type*} [Fintype Ω] [DecidableEq Ω] :
    ∀ (N : ℕ) (count : Ω → ℕ), (∑ ω : Ω, count ω = N) →
      (typeClass N count).card * ∏ ω : Ω, (count ω).factorial = N.factorial := by
  intro N
  induction N with
  | zero =>
    intro count hsum
    have h0 : ∀ ω : Ω, count ω = 0 := fun ω =>
      (Finset.sum_eq_zero_iff.mp hsum) ω (Finset.mem_univ ω)
    have h1 : (typeClass 0 count).card = 1 := by
      have heq : typeClass 0 count = Finset.univ := by
        ext x
        simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        intro ω
        rw [h0 ω, Finset.card_eq_zero]
        ext t
        exact Fin.elim0 t
      rw [heq, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
    simp [h1, h0]
  | succ N ih =>
    intro count hsum
    rw [typeClass_succ_card_eq_sum, Finset.sum_mul]
    have hterm : ∀ ω₀ : Ω,
        (if 0 < count ω₀ then (typeClass N (Function.update count ω₀ (count ω₀ - 1))).card else 0) *
          ∏ ω : Ω, (count ω).factorial = count ω₀ * N.factorial := fun ω₀ => by
      by_cases hpos : 0 < count ω₀
      · simp only [hpos, ↓reduceIte]
        obtain ⟨hsum_eq, hprod⟩ := typeClass_succ_update_prod_factorial count ω₀ hpos
        rw [hprod, mul_left_comm, ih _ (by omega)]
      · simp [Nat.eq_zero_of_not_pos hpos]
    simp_rw [hterm, ← Finset.sum_mul, hsum, Nat.factorial_succ]

private lemma typeClass_nonempty {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (N : ℕ) (count : Ω → ℕ) (hsum : ∑ ω : Ω, count ω = N) :
    (typeClass N count).Nonempty := by
  have hm := typeClass_card_mul_prod_factorial N count hsum
  have hpos : 0 < (typeClass N count).card := by
    by_contra h0
    have hz : (typeClass N count).card = 0 := by omega
    rw [hz, zero_mul] at hm
    exact (Nat.factorial_pos N).ne' hm.symm
  exact Finset.card_pos.mp hpos

private lemma prod_empiricalPMF_pow_eq_rpow {Ω : Type*} [Fintype Ω]
    (N : ℕ) (hN : 0 < N) (count : Ω → ℕ) (hsum : ∑ ω : Ω, count ω = N) :
    let P := empiricalPMF N hN count hsum
    ∏ ω : Ω, ((P ω).toReal) ^ (count ω) = (2 : ℝ) ^ (-((N : ℝ) * entropy P)) := by
  intro P
  have hterm : ∀ ω : Ω, ((P ω).toReal) ^ (count ω) =
      (2 : ℝ) ^ ((N : ℝ) * ((P ω).toReal * Real.logb 2 (P ω).toReal)) := fun ω => by
    dsimp only [P]
    by_cases hc : count ω = 0
    · simp [empiricalPMF_toReal, hc]
    · have hcpos : 0 < count ω := Nat.pos_of_ne_zero hc
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have hppos : 0 < (empiricalPMF N hN count hsum ω).toReal := by
        rw [empiricalPMF_toReal]
        exact div_pos (by exact_mod_cast hcpos) hNpos
      have hNmul : (N : ℝ) * (empiricalPMF N hN count hsum ω).toReal = (count ω : ℝ) := by
        rw [empiricalPMF_toReal]
        field_simp [hNpos.ne']
      rw [← Real.rpow_natCast ((empiricalPMF N hN count hsum ω).toReal) (count ω)]
      have hr := Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hppos
      conv_lhs => rw [← hr]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← mul_assoc, hNmul, mul_comm]
  simp_rw [hterm]
  rw [← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1
  rw [entropy_eq_sum_surprisal]
  simp only [surprisal, mul_neg, Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

private lemma typeClass_prob_le_self {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (N : ℕ) (hN : 0 < N) (count cNat : Ω → ℕ)
    (hsum : ∑ ω : Ω, count ω = N) (hsum_c : ∑ ω : Ω, cNat ω = N) :
    let P := empiricalPMF N hN count hsum
    ((typeClass N cNat).card : ℝ) * (∏ ω : Ω, ((P ω).toReal) ^ (cNat ω)) ≤
      ((typeClass N count).card : ℝ) * (∏ ω : Ω, ((P ω).toReal) ^ (count ω)) := by
  intro P
  by_cases hzero : ∃ ω : Ω, count ω = 0 ∧ 0 < cNat ω
  · obtain ⟨ω₀, h0, hpos⟩ := hzero
    have hprod0 : ∏ ω : Ω, ((P ω).toReal) ^ (cNat ω) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ ω₀) ?_
      dsimp only [P]
      rw [empiricalPMF_toReal, h0, Nat.cast_zero, zero_div, zero_pow hpos.ne']
    rw [hprod0, mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _)
      (Finset.prod_nonneg fun ω _ => pow_nonneg ENNReal.toReal_nonneg _)
  · push Not at hzero
    have hfac_nat : (∏ ω : Ω, (count ω).factorial * (count ω) ^ (cNat ω)) ≤
        ∏ ω : Ω, (cNat ω).factorial * (count ω) ^ (count ω) :=
      Finset.prod_le_prod fun ω _ => by
        by_cases ha : count ω = 0
        · simp [ha, Nat.eq_zero_of_le_zero (hzero ω ha)]
        · exact factorial_mul_pow_le (count ω) (cNat ω) (Nat.pos_of_ne_zero ha)
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hfac_nat
    have hm1 := typeClass_card_mul_prod_factorial N count hsum
    have hm2 := typeClass_card_mul_prod_factorial N cNat hsum_c
    have hcard_le : (typeClass N cNat).card * (∏ ω : Ω, (count ω) ^ (cNat ω)) ≤
        (typeClass N count).card * (∏ ω : Ω, (count ω) ^ (count ω)) := by
      have h1 := Nat.mul_le_mul_left N.factorial hfac_nat
      have hp1 : 0 < ∏ ω : Ω, (count ω).factorial :=
        Finset.prod_pos fun ω _ => Nat.factorial_pos _
      have hp2 : 0 < ∏ ω : Ω, (cNat ω).factorial :=
        Finset.prod_pos fun ω _ => Nat.factorial_pos _
      have hlhs : N.factorial * ((∏ ω : Ω, (count ω).factorial) * ∏ ω : Ω, (count ω) ^ (cNat ω)) =
          ((∏ ω : Ω, (count ω).factorial) * ∏ ω : Ω, (cNat ω).factorial) *
            ((typeClass N cNat).card * ∏ ω : Ω, (count ω) ^ (cNat ω)) := by
        rw [← hm2]
        ring
      have hrhs : N.factorial * ((∏ ω : Ω, (cNat ω).factorial) * ∏ ω : Ω, (count ω) ^ (count ω)) =
          ((∏ ω : Ω, (count ω).factorial) * ∏ ω : Ω, (cNat ω).factorial) *
            ((typeClass N count).card * ∏ ω : Ω, (count ω) ^ (count ω)) := by
        rw [← hm1]
        ring
      rw [hlhs, hrhs] at h1
      exact Nat.le_of_mul_le_mul_left h1 (Nat.mul_pos hp1 hp2)
    have hcard_R : ((typeClass N cNat).card : ℝ) * (∏ ω : Ω, ((count ω : ℝ) ^ (cNat ω))) ≤
        ((typeClass N count).card : ℝ) * (∏ ω : Ω, ((count ω : ℝ) ^ (count ω))) := by
      exact_mod_cast hcard_le
    have hNpow_pos : (0 : ℝ) < (N : ℝ) ^ N := pow_pos (by exact_mod_cast hN) N
    have hdiv_eq : ∀ f : Ω → ℕ, (∑ ω : Ω, f ω = N) →
        ∏ ω : Ω, ((P ω).toReal) ^ (f ω) = (∏ ω : Ω, (count ω : ℝ) ^ (f ω)) / (N : ℝ) ^ N :=
      fun f hf => by
        dsimp only [P]
        simp_rw [empiricalPMF_toReal, div_pow, Finset.prod_div_distrib,
          Finset.prod_pow_eq_pow_sum, hf]
    rw [hdiv_eq cNat hsum_c, hdiv_eq count hsum, ← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hcard_R hNpow_pos.le

private lemma pmf_sum_toReal_eq_one {Ω : Type*} [Fintype Ω] (P : PMF Ω) :
    ∑ ω : Ω, (P ω).toReal = 1 := by
  have hts : ∑ ω : Ω, P ω = 1 := by
    rw [← P.tsum_coe, tsum_fintype]
  rw [← ENNReal.toReal_sum fun ω _ => PMF.apply_ne_top P ω, hts, ENNReal.toReal_one]

private lemma prod_empiricalPMF_on_typeClass {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (N : ℕ) (P : PMF Ω) (c : Ω → ℕ) {x : Fin N → Ω} (hx : x ∈ typeClass N c) :
    ∏ t : Fin N, (P (x t)).toReal = ∏ ω : Ω, ((P ω).toReal) ^ (c ω) := by
  simp only [typeClass, Finset.mem_filter] at hx
  rw [← Finset.prod_fiberwise_of_maps_to (g := x) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun ω _ => ?_
  have hconst : ∏ t ∈ Finset.univ.filter (fun t : Fin N => x t = ω), (P (x t)).toReal =
      ∏ _t ∈ Finset.univ.filter (fun t : Fin N => x t = ω), (P ω).toReal :=
    Finset.prod_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
  rw [hconst, Finset.prod_const, hx.2 ω]

private lemma sum_prod_pmf_eq_one {Ω : Type*} [Fintype Ω] (N : ℕ) (P : PMF Ω) :
    ∑ x : Fin N → Ω, ∏ t : Fin N, (P (x t)).toReal = 1 := by
  have hp := Fintype.prod_sum (fun (_ : Fin N) (ω : Ω) => (P ω).toReal)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pmf_sum_toReal_eq_one P, one_pow] at hp
  exact hp.symm

private lemma typeClass_entropy_upper {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (N : ℕ) (hN : 0 < N) (count : Ω → ℕ) (hsum : ∑ ω : Ω, count ω = N) :
    let P := empiricalPMF N hN count hsum
    ((typeClass N count).card : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) * entropy P) := by
  intro P
  let Q : (Fin N → Ω) → ℝ := fun x => ∏ t : Fin N, (P (x t)).toReal
  have hprod_eq := prod_empiricalPMF_pow_eq_rpow N hN count hsum
  have hpow_pos : 0 < (2 : ℝ) ^ ((N : ℝ) * entropy P) := Real.rpow_pos_of_pos (by norm_num) _
  have hsumT : ∑ x ∈ typeClass N count, Q x =
      ((typeClass N count).card : ℝ) * (2 : ℝ) ^ (-((N : ℝ) * entropy P)) := by
    rw [← hprod_eq, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun x hx => prod_empiricalPMF_on_typeClass N P count hx
  have hle1 : ∑ x ∈ typeClass N count, Q x ≤ 1 :=
    (sum_prod_pmf_eq_one N P) ▸ Finset.sum_le_univ_sum_of_nonneg
      fun x => Finset.prod_nonneg fun t _ => ENNReal.toReal_nonneg
  rw [hsumT, Real.rpow_neg (by norm_num)] at hle1
  have hmul := mul_le_mul_of_nonneg_right hle1 hpow_pos.le
  simpa [mul_assoc, inv_mul_cancel₀ hpow_pos.ne'] using hmul

private lemma typeClass_sum_le_self_of_emp {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (N : ℕ) (hN : 0 < N) (count : Ω → ℕ) (hsum : ∑ ω : Ω, count ω = N) (cNat : Ω → ℕ) :
    let P := empiricalPMF N hN count hsum
    (∑ x ∈ typeClass N cNat, ∏ t : Fin N, (P (x t)).toReal) ≤
      ((typeClass N count).card : ℝ) * (2 : ℝ) ^ (-((N : ℝ) * entropy P)) := by
  intro P
  by_cases hempty : (typeClass N cNat).card = 0
  · rw [Finset.card_eq_zero.mp hempty, Finset.sum_empty]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by norm_num) _)
  · obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hempty)
    have hsum_c : ∑ ω : Ω, cNat ω = N := by
      have h := Finset.card_eq_sum_card_fiberwise (f := x₀) (s := Finset.univ)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      rw [Finset.card_univ, Fintype.card_fin] at h
      rw [h]
      exact Finset.sum_congr rfl fun ω _ => ((Finset.mem_filter.mp hx₀).2 ω).symm
    have hsum_Qc : ∑ x ∈ typeClass N cNat, ∏ t : Fin N, (P (x t)).toReal =
        ((typeClass N cNat).card : ℝ) * ∏ ω : Ω, ((P ω).toReal) ^ (cNat ω) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun x hx => prod_empiricalPMF_on_typeClass N P cNat hx
    rw [hsum_Qc, ← prod_empiricalPMF_pow_eq_rpow N hN count hsum]
    exact typeClass_prob_le_self N hN count cNat hsum hsum_c

private lemma typeClass_entropy_sandwich {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (N : ℕ) (hN : 0 < N) (count : Ω → ℕ) (hsum : ∑ ω : Ω, count ω = N) :
    let P := empiricalPMF N hN count hsum
    ((N + 1 : ℝ) ^ (Fintype.card Ω))⁻¹ * (2 : ℝ) ^ ((N : ℝ) * entropy P) ≤
      ((typeClass N count).card : ℝ) ∧
    ((typeClass N count).card : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) * entropy P) := by
  intro P
  refine ⟨?_, typeClass_entropy_upper N hN count hsum⟩
  let Q : (Fin N → Ω) → ℝ := fun x => ∏ t : Fin N, (P (x t)).toReal
  have hpow_pos : 0 < (2 : ℝ) ^ ((N : ℝ) * entropy P) := Real.rpow_pos_of_pos (by norm_num) _
  let empOf : (Fin N → Ω) → (Ω → Fin (N + 1)) := fun x ω =>
    ⟨(Finset.univ.filter fun t : Fin N => x t = ω).card,
      Nat.lt_succ_of_le (by
        simpa [Fintype.card_fin] using
          Finset.card_le_univ (Finset.univ.filter fun t : Fin N => x t = ω))⟩
  have hpart := Finset.sum_fiberwise_of_maps_to (g := empOf) (s := Finset.univ)
    (t := Finset.univ) (f := Q) (fun _ _ => Finset.mem_univ _)
  rw [sum_prod_pmf_eq_one N P] at hpart
  have hsum_le : (1 : ℝ) ≤ ((N + 1 : ℝ) ^ (Fintype.card Ω)) *
      (((typeClass N count).card : ℝ) * ((2 : ℝ) ^ ((N : ℝ) * entropy P))⁻¹) := by
    rw [← Real.rpow_neg (by norm_num)]
    calc (1 : ℝ)
        = ∑ c : Ω → Fin (N + 1), ∑ x ∈ Finset.univ.filter (fun x => empOf x = c), Q x :=
            hpart.symm
      _ ≤ ∑ _c : Ω → Fin (N + 1),
            ((typeClass N count).card : ℝ) * (2 : ℝ) ^ (-((N : ℝ) * entropy P)) := by
          refine Finset.sum_le_sum fun c _ => ?_
          have hflt : Finset.univ.filter (fun x : Fin N → Ω => empOf x = c) =
              typeClass N (fun ω => (c ω).val) := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, typeClass, empOf,
              funext_iff, Fin.ext_iff]
          rw [hflt]
          exact typeClass_sum_le_self_of_emp N hN count hsum (fun ω => (c ω).val)
      _ = ((N + 1 : ℝ) ^ (Fintype.card Ω)) *
            (((typeClass N count).card : ℝ) * (2 : ℝ) ^ (-((N : ℝ) * entropy P))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin]
          push_cast
          rfl
  have hbase_pos : (0 : ℝ) < (N + 1 : ℝ) ^ (Fintype.card Ω) := by positivity
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hbase_pos.le)) hpow_pos.le
  have hsimp_r : ((N + 1 : ℝ) ^ Fintype.card Ω)⁻¹ *
      ((N + 1 : ℝ) ^ Fintype.card Ω * (((typeClass N count).card : ℝ) *
        ((2 : ℝ) ^ ((N : ℝ) * entropy P))⁻¹)) * (2 : ℝ) ^ ((N : ℝ) * entropy P) =
      ((typeClass N count).card : ℝ) := by
    field_simp [hbase_pos.ne', hpow_pos.ne']
  linarith [hsimp_r, mul_one ((N + 1 : ℝ) ^ Fintype.card Ω)⁻¹]

private def permCoordStab {n N : ℕ} {α : Fin n → Type} (x₀ : Fin N → ∀ i, α i) (i : Fin n) :
    Subgroup (Equiv.Perm (Fin N)) where
  carrier := {π | ∀ t, x₀ (π t) i = x₀ t i}
  mul_mem' h1 h2 t := by rw [Equiv.Perm.mul_apply, h1, h2]
  one_mem' _ := rfl
  inv_mem' {π} h t := by simpa using (h (π⁻¹ t)).symm

private def margCount {n : ℕ} {α : Fin n → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (count : (∀ i, α i) → ℕ) (S : Finset (Fin n)) (v : ∀ i : ↥S, α i) : ℕ :=
  ∑ x ∈ Finset.univ.filter (fun x : ∀ i, α i => S.restrict x = v), count x

private lemma margCount_sum {n : ℕ} {α : Fin n → Type} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] {N : ℕ} (count : (∀ i, α i) → ℕ) (hsum : ∑ x, count x = N)
    (S : Finset (Fin n)) : ∑ v : ∀ i : ↥S, α i, margCount count S v = N := by
  unfold margCount
  rw [Finset.sum_fiberwise_of_maps_to (g := S.restrict) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  exact hsum

private lemma fiber_card_restrict_eq_margCount {n N : ℕ} {α : Fin n → Type}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {count : (∀ i, α i) → ℕ} {x₀ : Fin N → ∀ i, α i} (hx₀ : x₀ ∈ typeClass N count)
    (S : Finset (Fin n)) (v : ∀ i : ↥S, α i) :
    (Finset.univ.filter fun t : Fin N => S.restrict (x₀ t) = v).card = margCount count S v := by
  rw [Finset.card_eq_sum_card_fiberwise (f := x₀)
    (s := Finset.univ.filter fun t : Fin N => S.restrict (x₀ t) = v)
    (t := Finset.univ.filter fun x : ∀ i, α i => S.restrict x = v)
    (fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩)]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hflt : (Finset.univ.filter fun t : Fin N => S.restrict (x₀ t) = v).filter
      (fun t => x₀ t = x) = Finset.univ.filter (fun t : Fin N => x₀ t = x) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro htx
    rw [htx]
    exact (Finset.mem_filter.mp hx).2
  rw [hflt]
  exact (Finset.mem_filter.mp hx₀).2 x

private lemma card_quotient_permCoordStab_eq_typeClass {n N : ℕ} {α : Fin n → Type}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {count : (∀ i, α i) → ℕ} {x₀ : Fin N → ∀ i, α i} (hx₀ : x₀ ∈ typeClass N count)
    (S : Finset (Fin n)) :
    let K : Subgroup (Equiv.Perm (Fin N)) := ⨅ i ∈ S, permCoordStab x₀ i
    Nat.card (Equiv.Perm (Fin N) ⧸ K) = (typeClass N (margCount count S)).card := by
  classical
  intro K
  have hmemK : ∀ π : Equiv.Perm (Fin N),
      π ∈ K ↔ ∀ t, S.restrict (x₀ (π t)) = S.restrict (x₀ t) := by
    intro π
    simp only [K, Subgroup.mem_iInf, permCoordStab, Subgroup.mem_mk, funext_iff, Finset.restrict]
    exact ⟨fun h t i => h i.val i.property t, fun h i hi t => h t ⟨i, hi⟩⟩
  let Φ : Equiv.Perm (Fin N) → ↥(typeClass N (margCount count S)) := fun π =>
    ⟨fun t => S.restrict (x₀ (π⁻¹ t)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v => by
      rw [← fiber_card_restrict_eq_margCount hx₀ S v]
      exact Finset.card_bij (fun t _ => π⁻¹ t)
        (fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩)
        (fun _ _ _ _ h => π⁻¹.injective h)
        (fun t ht => ⟨π t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa using (Finset.mem_filter.mp ht).2⟩, π.symm_apply_apply t⟩)⟩⟩
  let f : Equiv.Perm (Fin N) ⧸ K → ↥(typeClass N (margCount count S)) :=
    Quotient.lift Φ fun π₁ π₂ hrel => Subtype.ext <| funext fun t => by
      have hinv : π₁⁻¹ * π₂ ∈ K := (QuotientGroup.leftRel_apply).mp hrel
      have h1 := (hmemK _).mp hinv (π₂⁻¹ t)
      simpa [Φ, Equiv.Perm.mul_apply] using h1
  have hf_inj : Function.Injective f := fun q₁ q₂ h => by
    refine Quotient.inductionOn₂ q₁ q₂ (fun π₁ π₂ h => ?_) h
    apply Quotient.sound
    change (QuotientGroup.leftRel K) π₁ π₂
    rw [QuotientGroup.leftRel_apply, hmemK]
    intro t
    have hval := congrFun (congrArg Subtype.val h) (π₂ t)
    simpa [f, Φ, Equiv.Perm.mul_apply] using hval
  have hf_surj : Function.Surjective f := fun ⟨y, hy⟩ => by
    have hfib : ∀ v : ∀ i : ↥S, α i,
        Nonempty ({t : Fin N // y t = v} ≃ {t : Fin N // S.restrict (x₀ t) = v}) := fun v => by
      apply Fintype.card_eq.mp
      rw [Fintype.card_subtype, Fintype.card_subtype, (Finset.mem_filter.mp hy).2 v,
        fiber_card_restrict_eq_margCount hx₀ S v]
    let e : ∀ v, {t : Fin N // y t = v} ≃ {t : Fin N // S.restrict (x₀ t) = v} :=
      fun v => Classical.choice (hfib v)
    let σ : Equiv.Perm (Fin N) :=
      (Equiv.sigmaFiberEquiv y).symm.trans
        ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv fun t => S.restrict (x₀ t)))
    refine ⟨Quotient.mk _ σ⁻¹, Subtype.ext <| funext fun t => ?_⟩
    change S.restrict (x₀ ((σ⁻¹)⁻¹ t)) = y t
    rw [inv_inv]
    exact (e (y t) ⟨t, rfl⟩).property
  rw [Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩), Nat.card_eq_fintype_card,
    Fintype.card_coe]

private lemma groupEntVec_permCoordStab_eq_logb_typeClass {n N : ℕ} {α : Fin n → Type}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {count : (∀ i, α i) → ℕ} {x₀ : Fin N → ∀ i, α i} (hx₀ : x₀ ∈ typeClass N count)
    (S : Finset (Fin n)) :
    groupEntVec (Equiv.Perm (Fin N)) (permCoordStab x₀) S =
      Real.logb 2 ((typeClass N (margCount count S)).card : ℝ) := by
  classical
  let K : Subgroup (Equiv.Perm (Fin N)) := ⨅ i ∈ S, permCoordStab x₀ i
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup K
  have hKpos : (0 : ℝ) < (Nat.card K : ℝ) := by exact_mod_cast Nat.card_pos (α := K)
  have hdiv : (Fintype.card (Equiv.Perm (Fin N)) : ℝ) / (Nat.card K : ℝ) =
      (Nat.card (Equiv.Perm (Fin N) ⧸ K) : ℝ) := by
    have hR : (Fintype.card (Equiv.Perm (Fin N)) : ℝ) =
        (Nat.card (Equiv.Perm (Fin N) ⧸ K) : ℝ) * (Nat.card K : ℝ) := by
      rw [← Nat.card_eq_fintype_card]
      exact_mod_cast hlag
    rw [hR, mul_div_cancel_right₀ _ hKpos.ne']
  rw [groupEntVec_eq_logb_card_div, hdiv, card_quotient_permCoordStab_eq_typeClass hx₀ S]

private lemma empiricalPMF_map_restrict {n N : ℕ} {α : Fin n → Type}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] (hN : 0 < N)
    (count : (∀ i, α i) → ℕ) (hsum : ∑ x, count x = N) (S : Finset (Fin n)) :
    (empiricalPMF N hN count hsum).map S.restrict =
      empiricalPMF N hN (margCount count S) (margCount_sum count hsum S) := by
  ext v
  rw [PMF.map_apply, tsum_fintype]
  simp only [empiricalPMF, PMF.ofFintype_apply, margCount, eq_comm (a := v)]
  rw [← Finset.sum_filter, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
    ← Finset.sum_div]
  congr 1
  push_cast
  rfl

private lemma abs_groupEntVec_div_sub_entVec_le {n N : ℕ} {α : Fin n → Type}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] (hN : 0 < N)
    (count : (∀ i, α i) → ℕ) (hsum : ∑ x, count x = N)
    {x₀ : Fin N → ∀ i, α i} (hx₀ : x₀ ∈ typeClass N count) (S : Finset (Fin n)) :
    |(N : ℝ)⁻¹ * groupEntVec (Equiv.Perm (Fin N)) (permCoordStab x₀) S -
        entVec (empiricalPMF N hN count hsum) S| ≤
      (Fintype.card (∀ i : ↥S, α i) : ℝ) * Real.logb 2 (N + 1 : ℝ) / (N : ℝ) := by
  rw [groupEntVec_permCoordStab_eq_logb_typeClass hx₀ S]
  have hH : entVec (empiricalPMF N hN count hsum) S =
      entropy (empiricalPMF N hN (margCount count S) (margCount_sum count hsum S)) := by
    unfold entVec
    rw [empiricalPMF_map_restrict]
  rw [hH]
  have hsand := typeClass_entropy_sandwich N hN (margCount count S) (margCount_sum count hsum S)
  dsimp only at hsand
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hpow_pos : 0 < (2 : ℝ) ^ ((N : ℝ) *
      entropy (empiricalPMF N hN (margCount count S) (margCount_sum count hsum S))) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hbase_pos : (0 : ℝ) < (N + 1 : ℝ) ^ Fintype.card (∀ i : ↥S, α i) := by positivity
  have hcard_pos : (0 : ℝ) < ((typeClass N (margCount count S)).card : ℝ) :=
    lt_of_lt_of_le (mul_pos (inv_pos.mpr hbase_pos) hpow_pos) hsand.1
  have hlog_u : Real.logb 2 ((typeClass N (margCount count S)).card : ℝ) ≤
      (N : ℝ) * entropy (empiricalPMF N hN (margCount count S) (margCount_sum count hsum S)) := by
    have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hcard_pos hsand.2
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
  have hlog_l : -((Fintype.card (∀ i : ↥S, α i) : ℝ) * Real.logb 2 (N + 1 : ℝ)) +
      (N : ℝ) * entropy (empiricalPMF N hN (margCount count S) (margCount_sum count hsum S)) ≤
      Real.logb 2 ((typeClass N (margCount count S)).card : ℝ) := by
    have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (mul_pos (inv_pos.mpr hbase_pos) hpow_pos) hsand.1
    rw [Real.logb_mul (inv_ne_zero hbase_pos.ne') hpow_pos.ne', Real.logb_inv,
      Real.logb_pow, Real.logb_rpow (by norm_num) (by norm_num)] at hle
    exact hle
  have hlogN_nn : 0 ≤ Real.logb 2 (N + 1 : ℝ) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  rw [abs_le]
  constructor
  · have h1 := mul_le_mul_of_nonneg_left hlog_l (inv_nonneg.mpr hNpos.le)
    have h2 : (N : ℝ)⁻¹ * (-((Fintype.card (∀ i : ↥S, α i) : ℝ) * Real.logb 2 (N + 1 : ℝ)) +
        (N : ℝ) * entropy (empiricalPMF N hN (margCount count S) (margCount_sum count hsum S))) =
        -((Fintype.card (∀ i : ↥S, α i) : ℝ) * Real.logb 2 (N + 1 : ℝ) / (N : ℝ)) +
        entropy (empiricalPMF N hN (margCount count S) (margCount_sum count hsum S)) := by
      field_simp [hNpos.ne']
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hlog_u (inv_nonneg.mpr hNpos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul] at h1
    have h2 : 0 ≤ (Fintype.card (∀ i : ↥S, α i) : ℝ) * Real.logb 2 (N + 1 : ℝ) / (N : ℝ) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) hlogN_nn) hNpos.le
    linarith

private noncomputable def roundCount {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : PMF Ω) (ω₀ : Ω) (N : ℕ) (ω : Ω) : ℕ :=
  if ω = ω₀ then
    N - ∑ ω' ∈ Finset.univ.erase ω₀, Nat.floor ((N : ℝ) * (P ω').toReal)
  else
    Nat.floor ((N : ℝ) * (P ω).toReal)

private lemma roundCount_sum {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : PMF Ω) (ω₀ : Ω) (N : ℕ) : ∑ ω : Ω, roundCount P ω₀ N ω = N := by
  have hle : ∑ ω' ∈ Finset.univ.erase ω₀, Nat.floor ((N : ℝ) * (P ω').toReal) ≤ N := by
    have hR : (∑ ω' ∈ Finset.univ.erase ω₀, (Nat.floor ((N : ℝ) * (P ω').toReal) : ℝ)) ≤
        (N : ℝ) := by
      calc ∑ ω' ∈ Finset.univ.erase ω₀, (Nat.floor ((N : ℝ) * (P ω').toReal) : ℝ)
          ≤ ∑ ω' ∈ Finset.univ.erase ω₀, (N : ℝ) * (P ω').toReal :=
            Finset.sum_le_sum fun ω' _ => Nat.floor_le (by positivity)
        _ ≤ ∑ ω' : Ω, (N : ℝ) * (P ω').toReal :=
            Finset.sum_le_univ_sum_of_nonneg fun ω' => by positivity
        _ = (N : ℝ) * ∑ ω' : Ω, (P ω').toReal := (Finset.mul_sum ..).symm
        _ = (N : ℝ) := by rw [pmf_sum_toReal_eq_one P, mul_one]
    exact_mod_cast hR
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ω₀)]
  have hrest : ∑ ω' ∈ Finset.univ.erase ω₀, roundCount P ω₀ N ω' =
      ∑ ω' ∈ Finset.univ.erase ω₀, Nat.floor ((N : ℝ) * (P ω').toReal) :=
    Finset.sum_congr rfl fun ω' hω' => by
      simp [roundCount, Finset.ne_of_mem_erase hω']
  rw [hrest]
  simp only [roundCount, ↓reduceIte]
  omega

private lemma roundCount_sub_bounds_of_ne {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : PMF Ω) (ω₀ ω : Ω) (hω : ω ≠ ω₀) (k : ℕ) :
    0 ≤ (P ω).toReal - (roundCount P ω₀ (k + 1) ω : ℝ) / ((k + 1 : ℕ) : ℝ) ∧
    (P ω).toReal - (roundCount P ω₀ (k + 1) ω : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
      1 / ((k + 1 : ℕ) : ℝ) := by
  have hNpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  simp only [roundCount, hω, ↓reduceIte]
  refine ⟨?_, ?_⟩
  · have hfl := Nat.floor_le (by positivity : 0 ≤ ((k + 1 : ℕ) : ℝ) * (P ω).toReal)
    have := (div_le_iff₀ hNpos).mpr (by linarith :
      (Nat.floor (((k + 1 : ℕ) : ℝ) * (P ω).toReal) : ℝ) ≤ (P ω).toReal * ((k + 1 : ℕ) : ℝ))
    linarith
  · have hlt := Nat.lt_floor_add_one (((k + 1 : ℕ) : ℝ) * (P ω).toReal)
    have h1 : ((k + 1 : ℕ) : ℝ) * (P ω).toReal -
        (Nat.floor (((k + 1 : ℕ) : ℝ) * (P ω).toReal) : ℝ) ≤ 1 := by linarith
    have h2 := div_le_div_of_nonneg_right h1 hNpos.le
    rw [sub_div, mul_div_cancel_left₀ _ hNpos.ne'] at h2
    exact h2

private lemma roundCount_abs_sub_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : PMF Ω) (ω₀ ω : Ω) (k : ℕ) :
    |(roundCount P ω₀ (k + 1) ω : ℝ) / ((k + 1 : ℕ) : ℝ) - (P ω).toReal| ≤
      (Fintype.card Ω : ℝ) / ((k + 1 : ℕ) : ℝ) := by
  have hNpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  by_cases hω : ω = ω₀
  · rw [hω]
    have hsum1 : ∑ ω' : Ω, (P ω').toReal = 1 := pmf_sum_toReal_eq_one P
    have hsum2 : ∑ ω' : Ω, (roundCount P ω₀ (k + 1) ω' : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 := by
      rw [← Finset.sum_div]
      have hR : (∑ ω' : Ω, (roundCount P ω₀ (k + 1) ω' : ℝ)) = ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast roundCount_sum P ω₀ (k + 1)
      rw [hR, div_self hNpos.ne']
    have hdiff : (roundCount P ω₀ (k + 1) ω₀ : ℝ) / ((k + 1 : ℕ) : ℝ) - (P ω₀).toReal =
        ∑ ω' ∈ Finset.univ.erase ω₀,
          ((P ω').toReal - (roundCount P ω₀ (k + 1) ω' : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
      have h1 := Finset.add_sum_erase Finset.univ (fun ω' => (P ω').toReal) (Finset.mem_univ ω₀)
      have h2 := Finset.add_sum_erase Finset.univ
        (fun ω' => (roundCount P ω₀ (k + 1) ω' : ℝ) / ((k + 1 : ℕ) : ℝ)) (Finset.mem_univ ω₀)
      rw [Finset.sum_sub_distrib]
      linarith
    rw [hdiff, abs_of_nonneg (Finset.sum_nonneg fun ω' hω' =>
      (roundCount_sub_bounds_of_ne P ω₀ ω' (Finset.ne_of_mem_erase hω') k).1)]
    calc ∑ ω' ∈ Finset.univ.erase ω₀,
          ((P ω').toReal - (roundCount P ω₀ (k + 1) ω' : ℝ) / ((k + 1 : ℕ) : ℝ))
        ≤ ∑ _ω' ∈ Finset.univ.erase ω₀, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) :=
          Finset.sum_le_sum fun ω' hω' =>
            (roundCount_sub_bounds_of_ne P ω₀ ω' (Finset.ne_of_mem_erase hω') k).2
      _ = ((Finset.univ.erase ω₀).card : ℝ) / ((k + 1 : ℕ) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ (Fintype.card Ω : ℝ) / ((k + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _) hNpos.le
  · obtain ⟨hlo, hhi⟩ := roundCount_sub_bounds_of_ne P ω₀ ω hω k
    have hcard1 : (1 : ℝ) ≤ (Fintype.card Ω : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨ω₀⟩
    have hdiv1 : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ (Fintype.card Ω : ℝ) / ((k + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right hcard1 hNpos.le
    rw [abs_le]
    constructor <;> linarith

private lemma tendsto_empiricalPMF_roundCount {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : PMF Ω) (ω₀ : Ω) (ω : Ω) :
    Tendsto (fun k : ℕ =>
      (empiricalPMF (k + 1) (Nat.succ_pos k) (roundCount P ω₀ (k + 1))
        (roundCount_sum P ω₀ (k + 1)) ω).toReal) atTop (nhds ((P ω).toReal)) := by
  simp_rw [empiricalPMF_toReal]
  have hzero : Tendsto (fun k : ℕ => (Fintype.card Ω : ℝ) / ((k + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (Fintype.card Ω : ℝ))).mul
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (roundCount_abs_sub_le P ω₀ ω) hzero

private lemma tendsto_logb_add_one_div (c : ℝ) :
    Tendsto (fun k : ℕ => c * Real.logb 2 (((k + 1 : ℕ) : ℝ) + 1) / ((k + 1 : ℕ) : ℝ))
      atTop (nhds 0) := by
  have hlog : ∀ k : ℕ, 0 ≤ Real.logb 2 (((k + 1 : ℕ) : ℝ) + 1) / ((k + 1 : ℕ) : ℝ) ∧
      Real.logb 2 (((k + 1 : ℕ) : ℝ) + 1) / ((k + 1 : ℕ) : ℝ) ≤
        2 / (Real.log 2 * Real.sqrt ((k + 1 : ℕ) : ℝ)) := fun k => by
    have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hsq : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by linarith)
    refine ⟨div_nonneg (Real.logb_nonneg (by norm_num) (by linarith)) (by linarith), ?_⟩
    have hln : Real.log (((k + 1 : ℕ) : ℝ) + 1) ≤ 2 * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos
        (show 0 < Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) by positivity)
      have h2 : Real.log (((k + 1 : ℕ) : ℝ) + 1) =
          2 * Real.log (Real.sqrt (((k + 1 : ℕ) : ℝ) + 1)) := by
        rw [Real.log_sqrt (by linarith)]
        ring
      have h3 : Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) - 1 ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) := by
        have hsq1 : Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) + 1 := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) + 1)]
          apply Real.sqrt_le_sqrt
          nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))]
        linarith
      linarith
    rw [Real.logb, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) :=
      Real.mul_self_sqrt (by linarith)
    have hstep := mul_le_mul_of_nonneg_right hln
      (by positivity : 0 ≤ Real.log 2 * Real.sqrt ((k + 1 : ℕ) : ℝ))
    calc Real.log (((k + 1 : ℕ) : ℝ) + 1) * (Real.log 2 * Real.sqrt ((k + 1 : ℕ) : ℝ))
        ≤ 2 * Real.sqrt ((k + 1 : ℕ) : ℝ) * (Real.log 2 * Real.sqrt ((k + 1 : ℕ) : ℝ)) := hstep
      _ = 2 * (Real.log 2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ))) := by ring
      _ = 2 * (Real.log 2 * ((k + 1 : ℕ) : ℝ)) := by rw [hmul]
  have hsq_tend : Tendsto (fun k : ℕ => 2 / (Real.log 2 * Real.sqrt ((k + 1 : ℕ) : ℝ)))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun k : ℕ => Real.sqrt ((k + 1 : ℕ) : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have h2 : Tendsto (fun k : ℕ => Real.log 2 * Real.sqrt ((k + 1 : ℕ) : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (Real.log_pos (by norm_num)) h1
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (2 : ℝ))).mul
      (tendsto_inv_atTop_zero.comp h2)
  have h0 := squeeze_zero (fun k => (hlog k).1) (fun k => (hlog k).2) hsq_tend
  simpa [mul_div_assoc] using (tendsto_const_nhds (x := c)).mul h0

/-- **Chan–Yeung Group-Characterizable Approximation Theorem** ([ChanYeung2002], §IV, Theorem 4.1,
pp. 1993–1994): for every `h ∈ EntropicRegion n`, there exists a sequence of group-characterizable
entropy vectors `g : ℕ → (Finset (Fin n) → ℝ)` with `g k ∈ GroupCharacterizableRegion n` such that
`((k + 1 : ℕ) : ℝ)⁻¹ • g k → h` as `k → ∞`. -/
theorem entropicRegion_approx_groupCharacterizable {n : ℕ} {h : Finset (Fin n) → ℝ}
    (hh : h ∈ EntropicRegion n) :
    ∃ g : ℕ → (Finset (Fin n) → ℝ),
      (∀ k, g k ∈ GroupCharacterizableRegion n) ∧
      Tendsto (fun k => (((k + 1 : ℕ) : ℝ)⁻¹) • g k) atTop (nhds h) := by
  classical
  rcases hh with ⟨α, hfin, P, rfl⟩
  let := fun i => Fintype.ofFinite (α i)
  obtain ⟨ω₀, _⟩ := P.support_nonempty
  let count : ℕ → (∀ i, α i) → ℕ := fun k => roundCount P ω₀ (k + 1)
  have hsum : ∀ k, ∑ ω, count k ω = k + 1 := fun k => roundCount_sum P ω₀ (k + 1)
  let x₀ : ∀ k, Fin (k + 1) → ∀ i, α i :=
    fun k => Classical.choose (typeClass_nonempty (k + 1) (count k) (hsum k))
  have hx₀ : ∀ k, x₀ k ∈ typeClass (k + 1) (count k) :=
    fun k => Classical.choose_spec (typeClass_nonempty (k + 1) (count k) (hsum k))
  let g : ℕ → (Finset (Fin n) → ℝ) := fun k =>
    groupEntVec (Equiv.Perm (Fin (k + 1))) (permCoordStab (x₀ k))
  refine ⟨g, fun k => ⟨Equiv.Perm (Fin (k + 1)), inferInstance, inferInstance,
    permCoordStab (x₀ k), rfl⟩, ?_⟩
  rw [tendsto_pi_nhds]
  intro S
  let Q : ℕ → PMF (∀ i, α i) := fun k => empiricalPMF (k + 1) (Nat.succ_pos k) (count k) (hsum k)
  have hQ_tend : Tendsto (fun k => entVec (Q k) S) atTop (nhds (entVec P S)) := by
    have hmarg : ∀ v : ∀ i : ↥S, α i,
        Tendsto (fun k => ((Q k).map S.restrict v).toReal)
          atTop (nhds ((P.map S.restrict v).toReal)) :=
      fun v => by
        have hsum_v : ∀ (μ : PMF (∀ i, α i)),
            (μ.map S.restrict v).toReal =
              ∑ x ∈ Finset.univ.filter (fun x : ∀ i, α i => S.restrict x = v), (μ x).toReal :=
          fun μ => by
            rw [PMF.map_apply, tsum_fintype,
              ENNReal.toReal_sum fun x _ => by split_ifs <;> simp [PMF.apply_ne_top]]
            simp_rw [apply_ite ENNReal.toReal, ENNReal.toReal_zero, eq_comm (a := v)]
            rw [← Finset.sum_filter]
        simp_rw [hsum_v]
        exact tendsto_finsetSum _ fun x _ => tendsto_empiricalPMF_roundCount P ω₀ x
    unfold entVec
    simp_rw [entropy_eq_sum]
    exact (tendsto_finsetSum _ fun v _ =>
      Real.continuous_negMulLog.continuousAt.tendsto.comp (hmarg v)).div_const (Real.log 2)
  have hdiff_tend : Tendsto (fun k => (((k + 1 : ℕ) : ℝ)⁻¹) * g k S - entVec (Q k) S)
      atTop (nhds 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero, Real.norm_eq_abs]
    exact squeeze_zero (fun _ => abs_nonneg _)
      (fun k => abs_groupEntVec_div_sub_entVec_le (Nat.succ_pos k) (count k) (hsum k) (hx₀ k) S)
      (tendsto_logb_add_one_div (Fintype.card (∀ i : ↥S, α i) : ℝ))
  have hadd := hdiff_tend.add hQ_tend
  simpa [Pi.smul_apply, smul_eq_mul] using hadd

/-- **Chan–Yeung Cone Closure Theorem** ([ChanYeung2002], §IV, Corollary 4.1, p. 1994):
the closure of the nonnegative cone generated by `GroupCharacterizableRegion n` equals
`AlmostEntropicCone n`. -/
theorem closure_cone_groupCharacterizable_eq_almostEntropic (n : ℕ) :
    closure {h : Finset (Fin n) → ℝ |
      ∃ c : ℝ, 0 ≤ c ∧ ∃ g ∈ GroupCharacterizableRegion n, h = c • g} =
      AlmostEntropicCone n := by
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ isClosed_closure
    rintro h ⟨c, hc, g, hg, rfl⟩
    exact almostEntropicCone_smul_mem hc (subset_closure (groupCharacterizable_subset_entropic hg))
  · refine closure_minimal ?_ isClosed_closure
    intro h hh
    obtain ⟨g, hg, htend⟩ := entropicRegion_approx_groupCharacterizable hh
    exact mem_closure_of_tendsto htend <| Eventually.of_forall fun k =>
      ⟨((k + 1 : ℕ) : ℝ)⁻¹, by positivity, g k, hg k, rfl⟩

/-- **Chan–Yeung Linear-Inequality Equivalence on `AlmostEntropicCone n`** ([ChanYeung2002], §V,
eqs. (21)–(25), p. 1994): a homogeneous linear inequality `0 ≤ ∑ S, c S * h S` holds for all
group-characterizable vectors `g ∈ GroupCharacterizableRegion n` if and only if it holds for all
almost-entropic vectors `h ∈ AlmostEntropicCone n`. -/
theorem linear_ineq_groupCharacterizable_iff_almostEntropic {n : ℕ}
    (c : Finset (Fin n) → ℝ) :
    (∀ g ∈ GroupCharacterizableRegion n, 0 ≤ ∑ S : Finset (Fin n), c S * g S) ↔
      (∀ h ∈ AlmostEntropicCone n, 0 ≤ ∑ S : Finset (Fin n), c S * h S) := by
  constructor
  · intro hgrp h hh
    rw [← closure_cone_groupCharacterizable_eq_almostEntropic n] at hh
    have hcont : Continuous (fun v : Finset (Fin n) → ℝ => ∑ S : Finset (Fin n), c S * v S) :=
      continuous_finsetSum _ fun S _ => continuous_const.mul (continuous_apply S)
    have hclosed : IsClosed {v : Finset (Fin n) → ℝ | 0 ≤ ∑ S : Finset (Fin n), c S * v S} :=
      isClosed_le continuous_const hcont
    have hsub : {v : Finset (Fin n) → ℝ |
        ∃ t : ℝ, 0 ≤ t ∧ ∃ g ∈ GroupCharacterizableRegion n, v = t • g} ⊆
        {v : Finset (Fin n) → ℝ | 0 ≤ ∑ S : Finset (Fin n), c S * v S} := by
      rintro v ⟨t, ht, g, hg, rfl⟩
      have hpull : ∑ S : Finset (Fin n), c S * (t • g) S =
          t * ∑ S : Finset (Fin n), c S * g S := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => by
          simp only [Pi.smul_apply, smul_eq_mul]
          ring
      change 0 ≤ ∑ S : Finset (Fin n), c S * (t • g) S
      rw [hpull]
      exact mul_nonneg ht (hgrp g hg)
    exact closure_minimal hsub hclosed hh
  · intro halm g hg
    exact halm g (subset_closure (groupCharacterizable_subset_entropic hg))

/-- **Chan–Yeung Linear-Inequality Equivalence on `EntropicRegion n`** ([ChanYeung2002], §V,
eqs. (21)–(25), p. 1994): a homogeneous linear inequality `0 ≤ ∑ S, c S * h S` holds for all
group-characterizable vectors `g ∈ GroupCharacterizableRegion n` if and only if it holds for all
entropic vectors `h ∈ EntropicRegion n`. -/
theorem linear_ineq_groupCharacterizable_iff_entropic {n : ℕ}
    (c : Finset (Fin n) → ℝ) :
    (∀ g ∈ GroupCharacterizableRegion n, 0 ≤ ∑ S : Finset (Fin n), c S * g S) ↔
      (∀ h ∈ EntropicRegion n, 0 ≤ ∑ S : Finset (Fin n), c S * h S) := by
  constructor
  · intro hgrp h hh
    exact (linear_ineq_groupCharacterizable_iff_almostEntropic c).mp hgrp h (subset_closure hh)
  · intro hent g hg
    exact hent g (groupCharacterizable_subset_entropic hg)

end ChanYeungDensity

end Cslib.Probability.PMF
