/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.Noise
public import CslibFrontier.Foundations.Probability.FinDist
public import CslibFrontier.Foundations.Probability.ReverseHypercontractivity.MarkovLogSob
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Simple Semigroups, Correlated Product Spaces, and Doeblin Kernels

Formalizes Sections 3 (Lemma 3.5), 7, and 8 of Mossel, Oleszkiewicz, and Sen
[MosselOleszkiewiczSen2013] (arXiv:1108.1210v5, pp. 4-5, 11, 15-19), plus a read-only bridge to
`Cslib.BitString.noiseOp` and `k`-variate correlated-chain reverse hypercontractivity.

## Main definitions and results

* `simpleSemigroup`, `simpleSemigroup_semigroup`, `simpleSemigroup_satisfiesPLogSob_one`,
  `simpleSemigroup_pi_satisfiesPLogSob`, `simpleSemigroup_pi_reverseHC` (Lemma 3.5, Cors 1.9, 1.11).
* `simplePsi`, `simplePsi_def`, `simplePsi_comp_le`, `simplePsi_scale_le`,
  `simpleSemigroup_reverseHC_nonpos`, `simpleSemigroup_reverseHC_nonneg`,
  `simpleSemigroup_pi_reverseHC_nonpos`, `simpleSemigroup_pi_reverseHC_nonneg`,
  `simpleSemigroup_pi_two_function_reverseHC` (Thm 1.12),
  `simpleSemigroup_pi_uniformBool_semigroup_eq_noiseOp`, `noiseOp_reverseHC_zero`.
* `kernelApply`, `kernelPi`, `doeblinResidual`, `kernelPi_reverseHC_nonpos`,
  `kernelPi_reverseHC_nonneg`, `kernelPi_two_function_reverseHC`,
  `jointPi_reverse_small_set_expansion`, `rhoCorrelatedPair`, `rhoCorrelatedPi`,
  `rhoCorrelatedPi_reverse_small_set_expansion`, `chainApply`, `chainApply_reverseHC`,
  `simpleSemigroup_pi_chain_reverseHC` (Def 7.3, Lemma 7.4, Prop 8.1, Cor 8.2, Lemma 8.3).

## References

* [C. Borell, *Positivity improving operators and hypercontractivity*][Borell1982]
* [E. Mossel, K. Oleszkiewicz, A. Sen, *On Reverse Hypercontractivity*][MosselOleszkiewiczSen2013]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.Probability.ReverseHypercontractivity

open Finset Filter
open scoped BigOperators Topology

local notation "π[" μ "]" => FinDist.pi μ

/-! ### Private combinatorial and support-restriction helpers -/

private def piProdEquiv {ι : Type*} {α β : ι → Type*} :
    (∀ i, α i × β i) ≃ (∀ i, α i) × (∀ i, β i) :=
  ⟨fun z => (fun i => (z i).1, fun i => (z i).2), fun w i => (w.1 i, w.2 i), fun _ => rfl,
    fun _ => rfl⟩

private theorem sum_subtype_pos_eq {α : Type*} [Fintype α] (μ : FinDist ℝ α) (f : α → ℝ)
    (hf : ∀ x, μ.pmf x = 0 → f x = 0) :
    (∑ x : {x : α // 0 < μ.pmf x}, f x.val) = ∑ x : α, f x := by
  classical
  rw [← sum_filter_add_sum_filter_not univ (fun x => 0 < μ.pmf x), sum_eq_zero fun x hx =>
      hf x (le_antisymm (not_lt.mp (mem_filter.mp hx).2) (μ.nonneg x)), add_zero]
  exact sum_bij (fun x _ => x.val) (fun x _ => mem_filter.mpr ⟨mem_univ _, x.property⟩)
    (fun _ _ _ _ => Subtype.ext) (fun x hx => ⟨⟨x, (mem_filter.mp hx).2⟩, mem_univ _, rfl⟩)
    fun _ _ => rfl

private def suppDist {α : Type*} [Fintype α] (μ : FinDist ℝ α) :
    FinDist ℝ {x : α // 0 < μ.pmf x} :=
  ⟨fun x => μ.pmf x.val, fun x => μ.nonneg x.val,
    (sum_subtype_pos_eq μ μ.pmf fun _ h => h).trans μ.sum_eq_one⟩

private theorem suppDist_pos {α : Type*} [Fintype α] (μ : FinDist ℝ α)
    (a : {x : α // 0 < μ.pmf x}) : 0 < (suppDist μ).pmf a := a.property

private theorem suppDist_bind {α β : Type*} [Fintype α] [Fintype β] (μ : FinDist ℝ α)
    (K : α → FinDist ℝ β) : (suppDist μ).bind (fun x => K x.val) = μ.bind K :=
  FinDist.ext <| funext fun y => by
    rw [FinDist.bind_pmf, FinDist.bind_pmf]
    exact sum_subtype_pos_eq μ (fun x => μ.pmf x * (K x).pmf y) fun _ h => by rw [h, zero_mul]

private theorem suppDist_pi_expect {ι : Type*} [Fintype ι] [DecidableEq ι] {γ : ι → Type*}
    [∀ i, Fintype (γ i)] (μ : ∀ i, FinDist ℝ (γ i)) (u : (∀ i, γ i) → ℝ) :
    (π[fun i => suppDist (μ i)]).expect (fun x => u fun i => (x i).val) = π[μ].expect u := by
  classical
  simp only [FinDist.expect, FinDist.pi_pmf, suppDist]
  rw [← sum_filter_add_sum_filter_not (s := univ)
      (p := fun y : ∀ i, γ i => ∀ i, 0 < (μ i).pmf (y i))
      (f := fun y => (∏ i, (μ i).pmf (y i)) * u y),
    sum_eq_zero (s := univ.filter fun y : ∀ i, γ i => ¬∀ i, 0 < (μ i).pmf (y i)) fun y hy => by
      obtain ⟨i, hi⟩ : ∃ i, (μ i).pmf (y i) ≤ 0 := by simpa using (mem_filter.mp hy).2
      rw [prod_eq_zero (mem_univ i) (le_antisymm hi ((μ i).nonneg (y i))), zero_mul], add_zero]
  exact sum_bij (fun x _ i => (x i).val)
    (fun x _ => mem_filter.mpr ⟨mem_univ _, fun i => (x i).property⟩)
    (fun _ _ _ _ h => funext fun i => Subtype.ext (congrFun h i))
    (fun y hy => ⟨fun i => ⟨y i, (mem_filter.mp hy).2 i⟩, mem_univ _, rfl⟩) fun _ _ => rfl

private theorem suppDist_pi_finLpMean {ι : Type*} [Fintype ι] [DecidableEq ι] {γ : ι → Type*}
    [∀ i, Fintype (γ i)] (μ : ∀ i, FinDist ℝ (γ i)) (r : ℝ) (u : (∀ i, γ i) → ℝ) :
    finLpMean (π[fun i => suppDist (μ i)]) r (fun x => u fun i => (x i).val) =
      finLpMean π[μ] r u :=
  if hr : r = 0 then by
    simpa [hr, finLpMean_zero] using
      congrArg Real.exp (suppDist_pi_expect μ fun x => Real.log (u x))
  else by
    simpa [finLpMean_of_ne_zero _ hr] using
      congrArg (· ^ r⁻¹) (suppDist_pi_expect μ fun x => |u x| ^ r)

private theorem two_function_nonneg_of_pos {α β : Type*} [Fintype α] [Fintype β]
    (μ : FinDist ℝ α) (ν : FinDist ℝ β) (T : (β → ℝ) → (α → ℝ))
    (hTadd : ∀ (g : β → ℝ) (ε : ℝ) (x : α), T (fun y => g y + ε) x = T g x + ε)
    {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) {f : α → ℝ} {g : β → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ y, 0 ≤ g y)
    (hpos : ∀ {u : α → ℝ} {v : β → ℝ}, (∀ x, 0 < u x) → (∀ y, 0 < v y) →
      finLpMean μ p u * finLpMean ν q v ≤ μ.expect fun x => u x * T v x) :
    finLpMean μ p f * finLpMean ν q g ≤ μ.expect fun x => f x * T g x := by
  have hL : Continuous fun ε : ℝ =>
      finLpMean μ p (fun x => f x + ε) * finLpMean ν q (fun y => g y + ε) := by
    simp_rw [finLpMean_of_ne_zero μ hp0.ne', finLpMean_of_ne_zero ν hq0.ne']
    exact ((continuous_finsetSum univ fun _ _ => continuous_const.mul ((continuous_const.add
        continuous_id).abs.rpow_const fun _ => Or.inr hp0.le)).rpow_const fun _ =>
        Or.inr (inv_nonneg.mpr hp0.le)).mul ((continuous_finsetSum univ fun _ _ =>
        continuous_const.mul ((continuous_const.add continuous_id).abs.rpow_const fun _ =>
          Or.inr hq0.le)).rpow_const fun _ => Or.inr (inv_nonneg.mpr hq0.le))
  have hR : Continuous fun ε : ℝ => μ.expect fun x => (f x + ε) * T (fun y => g y + ε) x := by
    simp_rw [hTadd, FinDist.expect]
    fun_prop
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact le_of_tendsto_of_tendsto
    (by simpa [Function.comp_def] using (hL.continuousAt (x := (0 : ℝ))).tendsto.comp hinv)
    (by simpa [Function.comp_def] using (hR.continuousAt (x := (0 : ℝ))).tendsto.comp hinv)
    (Eventually.of_forall fun n : ℕ => hpos (fun x => add_pos_of_nonneg_of_pos (hf x)
      (by positivity)) fun y => add_pos_of_nonneg_of_pos (hg y) (by positivity))

/-! ### Simple reversible Markov semigroup `L = Id - E` (MOS13 Lemma 3.5, Cors 1.9, 1.11) -/
section SimpleSemigroup

variable {α : Type*} [Fintype α]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {γ : ι → Type*} [∀ i, Fintype (γ i)]

/-- Simple reversible Markov semigroup (`L f x = f x - E_μ[f]`) [MosselOleszkiewiczSen2013, 3.5]. -/
def simpleSemigroup (μ : FinDist ℝ α) (hpos : ∀ x, 0 < μ.pmf x) : FiniteMarkovSemigroup α where
  dist := μ
  pmf_pos := hpos
  gen := ⟨⟨fun f x => f x - μ.expect f, fun f g => funext fun x =>
      show f x + g x - μ.expect (fun y => f y + g y) = (f x - μ.expect f) + (g x - μ.expect g) by
        linarith [μ.expect_add f g]⟩, fun c f => funext fun x =>
      show c * f x - μ.expect (fun y => c * f y) = c * (f x - μ.expect f) by
        linarith [μ.expect_const_mul c f]⟩
  gen_one := funext fun _ => by simp [μ.expect_const]
  gen_selfAdjoint := fun f g => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, mul_sub, μ.expect_sub, μ.expect_mul_const,
      μ.expect_congr fun _ => mul_comm (g _) (f _)]
    ring
  gen_pos_max := fun f x hx => show 0 ≤ f x - μ.expect f by
    linarith [μ.expect_mono hx, μ.expect_const (f x)]

local notation "Sπ[" μ ", " h "]" =>
  FiniteMarkovSemigroup.pi fun i => simpleSemigroup (μ i) (h i)

/-- Stationary distribution of `simpleSemigroup μ hpos` is `μ`. -/
@[simp, scoped grind =]
theorem simpleSemigroup_dist (μ : FinDist ℝ α) (hpos : ∀ x, 0 < μ.pmf x) :
    (simpleSemigroup μ hpos).dist = μ := by rfl

/-- Generator action of `simpleSemigroup μ hpos` is `f x - μ.expect f`. -/
@[simp, scoped grind =]
theorem simpleSemigroup_gen (μ : FinDist ℝ α) (hpos : ∀ x, 0 < μ.pmf x) (f : α → ℝ) (x : α) :
    (simpleSemigroup μ hpos).gen f x = f x - μ.expect f := by rfl

/-- Closed-form action `T_t f x = e^{-t} f x + (1 - e^{-t}) E_μ[f]` [MosselOleszkiewiczSen2013]. -/
@[scoped grind =]
theorem simpleSemigroup_semigroup (μ : FinDist ℝ α) (hpos : ∀ x, 0 < μ.pmf x) (t : ℝ)
    (f : α → ℝ) (x : α) :
    (simpleSemigroup μ hpos).semigroup t f x =
      Real.exp (-t) * f x + (1 - Real.exp (-t)) * μ.expect f := by
  set S := simpleSemigroup μ hpos
  have hd (s : ℝ) : HasDerivAt (fun u => Real.exp u * (S.semigroup u f x - μ.expect f)) 0 s := by
    have h1 := (S.hasDerivAt_semigroup_apply s f x).sub_const (μ.expect f)
    rw [simpleSemigroup_gen, ← simpleSemigroup_dist μ hpos, S.expect_semigroup s f,
      simpleSemigroup_dist] at h1
    exact ((Real.hasDerivAt_exp s).fun_mul h1).congr_deriv (by ring)
  have hc := congrArg (Real.exp (-t) * ·) <|
    is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  simp only [Real.exp_zero, one_mul, S.semigroup_zero, ← mul_assoc, ← Real.exp_add,
    neg_add_cancel] at hc
  linarith

/-- Bobkov-Tetali `1`-log-Sobolev (`C = 4`) for `simpleSemigroup` [MosselOleszkiewiczSen2013]. -/
theorem simpleSemigroup_satisfiesPLogSob_one (μ : FinDist ℝ α) (hpos : ∀ x, 0 < μ.pmf x) :
    (simpleSemigroup μ hpos).SatisfiesPLogSob 1 4 := by
  rw [FiniteMarkovSemigroup.satisfiesPLogSob_one_iff]
  intro f hf
  rw [FiniteMarkovSemigroup.entropy_def, FiniteMarkovSemigroup.dirichlet_def, simpleSemigroup_dist]
  simp only [simpleSemigroup_gen, mul_sub, μ.expect_sub, μ.expect_mul_const]
  nlinarith [mul_le_mul_of_nonneg_left (by
    simpa only [FinDist.expect, smul_eq_mul] using strictConcaveOn_log_Ioi.concaveOn.le_map_sum
      (fun x _ => μ.nonneg x) μ.sum_eq_one fun x _ => hf x :
    μ.expect (fun x => Real.log (f x)) ≤ Real.log (μ.expect f))
    (μ.expect_nonneg fun x => (hf x).le)]

/-- `r`-log-Sobolev (`C = 4`) for `simpleSemigroup` on `[0, 1]` [MosselOleszkiewiczSen2013]. -/
theorem simpleSemigroup_satisfiesPLogSob (μ : FinDist ℝ α) (hpos : ∀ x, 0 < μ.pmf x) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : (simpleSemigroup μ hpos).SatisfiesPLogSob r 4 :=
  (simpleSemigroup_satisfiesPLogSob_one μ hpos).mono hr0 hr1 (by norm_num)

/-- `r`-log-Sobolev (`C = 4`) for products of simple semigroups [MosselOleszkiewiczSen2013]. -/
theorem simpleSemigroup_pi_satisfiesPLogSob (μ : ∀ i, FinDist ℝ (γ i))
    (hpos : ∀ i x, 0 < (μ i).pmf x) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Sπ[μ, hpos].SatisfiesPLogSob r 4 :=
  FiniteMarkovSemigroup.SatisfiesPLogSob.pi (C_i := fun _ => 4) (fun _ => le_rfl) fun i =>
    simpleSemigroup_satisfiesPLogSob (μ i) (hpos i) hr0 hr1

/-- Reverse hypercontractivity for products of simple semigroups [MosselOleszkiewiczSen2013]. -/
theorem simpleSemigroup_pi_reverseHC (μ : ∀ i, FinDist ℝ (γ i)) (hpos : ∀ i x, 0 < (μ i).pmf x)
    {p q t : ℝ} (hqp : q ≤ p) (hp1 : p < 1) (ht : Real.log ((1 - q) / (1 - p)) ≤ t)
    {f : (∀ i, γ i) → ℝ} (hf : ∀ x, 0 < f x) :
    finLpMean π[μ] p f ≤ finLpMean π[μ] q (Sπ[μ, hpos].semigroup t f) := by
  have h4 : (4 : ℝ) / 4 = 1 := by norm_num
  simpa only [FiniteMarkovSemigroup.pi_dist, simpleSemigroup_dist, h4, one_mul] using
    Sπ[μ, hpos].reverseHC_of_satisfiesPLogSob le_rfl
      (simpleSemigroup_pi_satisfiesPLogSob μ hpos zero_le_one le_rfl) hqp hp1
      (by simpa only [h4, one_mul] using ht) hf

private theorem simpleSemigroup_pi_semigroup_eq_sum [∀ i, DecidableEq (γ i)]
    (μ : ∀ i, FinDist ℝ (γ i)) (hpos : ∀ i x, 0 < (μ i).pmf x) (t : ℝ) (g : (∀ i, γ i) → ℝ)
    (x : ∀ i, γ i) :
    Sπ[μ, hpos].semigroup t g x = ∑ y : ∀ i, γ i, (∏ i, (Real.exp (-t) *
      (if y i = x i then 1 else 0) + (1 - Real.exp (-t)) * (μ i).pmf (y i))) * g y := by
  set S := Sπ[μ, hpos]
  set w : ℝ → (∀ i, γ i) → (∀ i, γ i) → ι → ℝ := fun u z y i =>
    Real.exp (-u) * (if y i = z i then 1 else 0) + (1 - Real.exp (-u)) * (μ i).pmf (y i)
  set M : ℝ → (∀ i, γ i) → ℝ := fun u z => ∑ y, (∏ i, w u z y i) * g y
  have hMd (u : ℝ) : HasDerivAt M (-(S.gen (M u))) u := hasDerivAt_pi.mpr fun z => by
    have he : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-u)) u := by
      simpa only [Function.comp_def, mul_neg_one] using
        (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id' u).neg
    refine (HasDerivAt.fun_sum fun y _ => (HasDerivAt.fun_finsetProd fun i _ =>
      ((he.mul_const _).fun_add (((hasDerivAt_const u 1).fun_sub he).mul_const _) :
        HasDerivAt (fun s => w s z y i) _ u)).mul_const (g y)).congr_deriv ?_
    have havg (i : ι) : (∑ a : γ i, (μ i).pmf a * M u (Function.update z i a)) =
        ∑ y, (∏ j ∈ univ.erase i, w u z y j) * (μ i).pmf (y i) * g y := by
      simp_rw [M, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [sum_congr rfl fun a _ => show (μ i).pmf a * ((∏ j, w u (Function.update z i a) y j) *
            g y) = ((μ i).pmf a * w u (Function.update z i a) y i) *
            ((∏ j ∈ univ.erase i, w u z y j) * g y) by
          rw [← mul_prod_erase univ (fun j => w u (Function.update z i a) y j) (mem_univ i),
            prod_congr rfl (g := fun j => w u z y j) fun j hj => by
              simp only [w, Function.update_of_ne (mem_erase.mp hj).1]]
          ring, ← sum_mul, show ∑ a : γ i, (μ i).pmf a * w u (Function.update z i a) y i =
          (μ i).pmf (y i) by
            simp only [w, Function.update_self, mul_add, sum_add_distrib, ← sum_mul,
              (μ i).sum_eq_one, one_mul, ← mul_assoc, mul_ite, mul_one, mul_zero, sum_ite_eq,
              mem_univ, ↓reduceIte]
            ring]
      ring
    simp only [S, Pi.neg_apply, FiniteMarkovSemigroup.pi_gen, simpleSemigroup_gen, FinDist.expect,
      smul_eq_mul, havg, M, sum_mul, ← sum_sub_distrib, ← sum_neg_distrib]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun y _ => by
      rw [Function.update_eq_self, ← mul_prod_erase univ (fun j => w u z y j) (mem_univ i)]
      ring
  have hφ (u : ℝ) : HasDerivAt (fun s => S.semigroup (t - s) (M s)) 0 u := by
    simp_rw [S.semigroup_def]
    exact ((HasDerivAt.scomp u (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-S.gen.toContinuousLinearMap)
      (t - u)) (by simpa using (hasDerivAt_const u t).fun_sub (hasDerivAt_id' u))).clm_apply
        (hMd u)).congr_deriv (by simp)
  exact congrFun (by
    simpa only [sub_zero, sub_self, S.semigroup_zero, show M 0 = g from funext fun z => by
      simp only [M, w, neg_zero, Real.exp_zero, one_mul, sub_self, zero_mul, add_zero]
      rw [sum_eq_single z (fun y _ hy => let ⟨i, hi⟩ := Function.ne_iff.mp hy
        by rw [prod_eq_zero (mem_univ i) (by simp [hi]), zero_mul]) (by simp)]
      simp] using is_const_of_deriv_eq_zero (fun u => (hφ u).differentiableAt)
        (fun u => (hφ u).deriv) 0 t) x

/-! ### Section 7: Sharp simple-semigroup reverse hypercontractivity (MOS13 Thm 1.12, Cor 7.2) -/

/-- Auxiliary potential `Ψ_s(x) = (1 + s x - (1 + x)^s) / s` [MosselOleszkiewiczSen2013, p. 16]. -/
noncomputable def simplePsi (s x : ℝ) : ℝ := (1 + s * x - (1 + x) ^ s) / s

/-- Defining equation for `simplePsi`. -/
@[scoped grind =]
theorem simplePsi_def (s x : ℝ) : simplePsi s x = (1 + s * x - (1 + x) ^ s) / s := by rfl

/-- At `x = 0`, `simplePsi s 0 = 0`. -/
@[simp, scoped grind =]
theorem simplePsi_zero (s : ℝ) : simplePsi s 0 = 0 := by simp [simplePsi]

private theorem hasDerivAt_simplePsi {s x : ℝ} (hs : s ≠ 0) (hx : -1 < x) :
    HasDerivAt (simplePsi s) (1 - (1 + x) ^ (s - 1)) x :=
  (((by simpa using (hasDerivAt_const x (1 : ℝ)).fun_add ((hasDerivAt_id' x).const_mul s) :
      HasDerivAt (fun y => 1 + s * y) s x).fun_sub (by
        simpa using ((hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id' x)).rpow_const (p := s)
          (Or.inl (by linarith)))).div_const s).congr_deriv (by field_simp [hs])

private theorem hasDerivAt_simplePsi_deriv {s x : ℝ} (hx : -1 < x) :
    HasDerivAt (fun y => 1 - (1 + y) ^ (s - 1)) ((1 - s) * (1 + x) ^ (s - 2)) x :=
  ((hasDerivAt_const x (1 : ℝ)).fun_sub (by
    simpa only [zero_add, one_mul, show s - 1 - 1 = s - 2 by ring] using
      ((hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id' x)).rpow_const (p := s - 1)
        (Or.inl (by linarith)))).congr_deriv (by ring)

/-- Comparison `simplePsi q ((2 - p) / (2 - q) * x) ≤ simplePsi p x` for `q < p < 0`. -/
theorem simplePsi_comp_le {p q x : ℝ} (hqp : q < p) (hp0 : p < 0) (hx : -1 < x) :
    simplePsi q ((2 - p) / (2 - q) * x) ≤ simplePsi p x := by
  set θ := (2 - p) / (2 - q)
  have hθ0 : 0 < θ := div_pos (by linarith) (by linarith)
  have hθ1 : θ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hθx (y : ℝ) (hy : -1 < y) : -1 < θ * y := by rcases le_or_gt 0 y with h | h <;> nlinarith
  set h : ℝ → ℝ := fun y => simplePsi p y - simplePsi q (θ * y)
  set h' : ℝ → ℝ := fun y => (1 - (1 + y) ^ (p - 1)) - θ * (1 - (1 + θ * y) ^ (q - 1))
  have hh (y : ℝ) (hy : -1 < y) : HasDerivAt h (h' y) y := by
    simpa only [Function.comp_def, mul_one, mul_comm _ θ] using
      (hasDerivAt_simplePsi hp0.ne hy).fun_sub ((hasDerivAt_simplePsi (hqp.trans hp0).ne
        (hθx y hy)).comp y ((hasDerivAt_id' y).const_mul θ))
  have hh' (y : ℝ) (hy : -1 < y) : HasDerivAt h'
      ((1 - p) * (1 + y) ^ (p - 2) - θ ^ 2 * ((1 - q) * (1 + θ * y) ^ (q - 2))) y :=
    ((hasDerivAt_simplePsi_deriv (s := p) hy).fun_sub (((hasDerivAt_simplePsi_deriv (s := q)
      (hθx y hy)).comp y ((hasDerivAt_id' y).const_mul θ)).const_mul θ)).congr_deriv (by ring)
  have hcoeff : θ ^ 2 * (1 - q) ≤ 1 - p := by
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < 2 - q))]
    nlinarith [show (1 - p) * (2 - q) ^ 2 - (2 - p) ^ 2 * (1 - q) =
      (p - q) * ((1 - p) * (1 - q) - 1) by ring, show 0 < (1 - p) * (1 - q) - 1 by nlinarith]
  have hh'_mono : MonotoneOn h' (Set.Ioi (-1 : ℝ)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi (-1 : ℝ))
      (fun y hy => (hh' y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hh' y (interior_subset hy)).hasDerivWithinAt) fun y hy => by
        have hy' : -1 < y := interior_subset hy
        have h1y : 0 < 1 + y := by linarith
        have h1θy : 0 < 1 + θ * y := by linarith [hθx y hy']
        have hneg : (1 + θ * y) ^ (q - 2) ≤ (1 + y) ^ (p - 2) := by
          rw [show q - 2 = -(2 - q) by ring, show p - 2 = -(2 - p) by ring,
            Real.rpow_neg h1θy.le, Real.rpow_neg h1y.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos h1y _) <|
            (by rw [← Real.rpow_mul h1y.le, div_mul_cancel₀ _ (by linarith : 2 - q ≠ 0)] :
              (1 + y) ^ (2 - p) = ((1 + y) ^ θ) ^ (2 - q)) ▸ Real.rpow_le_rpow
                (Real.rpow_nonneg h1y.le θ) (by simpa only [mul_comm θ y] using
                  rpow_one_add_le_one_add_mul_self hy'.le hθ0.le hθ1.le) (by linarith)
        linarith [mul_le_mul hcoeff hneg (Real.rpow_nonneg h1θy.le _) (by linarith)]
  suffices 0 ≤ h x from sub_nonneg.mp this
  have hmvt {a b : ℝ} (hab : a < b) (ha : -1 < a) :
      ∃ c ∈ Set.Ioo a b, h' c = (h b - h a) / (b - a) :=
    exists_hasDerivAt_eq_slope h h' hab
      (fun y hy => (hh y (by linarith [hy.1])).continuousAt.continuousWithinAt)
      fun y hy => hh y (by linarith [hy.1])
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · obtain ⟨c, ⟨hxc, hc0⟩, hc⟩ := hmvt hx0 hx
    rw [show h 0 = 0 by simp [h], zero_sub, eq_div_iff (by linarith)] at hc
    nlinarith [(by simp [h'] : h' 0 = 0) ▸
      hh'_mono (show -1 < c by linarith) (show (-1 : ℝ) < 0 by norm_num) hc0.le]
  · simp [h]
  · obtain ⟨c, ⟨h0c, _⟩, hc⟩ := hmvt hx0 (by norm_num)
    rw [show h 0 = 0 by simp [h], sub_zero, sub_zero, eq_div_iff hx0.ne'] at hc
    nlinarith [(by simp [h'] : h' 0 = 0) ▸
      hh'_mono (show (-1 : ℝ) < 0 by norm_num) (show -1 < c by linarith) h0c.le]

/-- Monotonicity of `simplePsi` under contraction `α ∈ [0, 1]` for `s < 0`. -/
theorem simplePsi_scale_le {s α x : ℝ} (hs : s < 0) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hx : -1 < x) : simplePsi s (α * x) ≤ simplePsi s x := by
  have h1x : 0 < 1 + x := by linarith
  have h1s : 1 - s ≠ 0 := by linarith
  have hgm := Real.geom_mean_le_arith_mean2_weighted (div_nonneg (by linarith : 0 ≤ -s)
    (by linarith : 0 ≤ 1 - s)) (div_nonneg zero_le_one (by linarith : 0 ≤ 1 - s)) h1x.le
    (Real.rpow_nonneg h1x.le s) (by rw [← add_div, neg_add_eq_sub, div_self h1s])
  rw [← Real.rpow_mul h1x.le, ← Real.rpow_add h1x,
    show -s / (1 - s) + s * (1 / (1 - s)) = 0 by ring, Real.rpow_zero] at hgm
  have hmul := mul_le_mul_of_nonneg_left hgm (by linarith : 0 ≤ 1 - s)
  rw [show (1 - s) * (-s / (1 - s) * (1 + x) + 1 / (1 - s) * (1 + x) ^ s) =
    -s * (1 + x) + (1 + x) ^ s by field_simp [h1s], mul_one] at hmul
  have hconv : (1 + α * x) ^ s ≤ (1 - α) + α * (1 + x) ^ s :=
    ((Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos h1x α)
      (by simpa only [mul_comm α x] using rpow_one_add_le_one_add_mul_self hx.le hα0 hα1)
      hs.le).trans_eq (by rw [← Real.rpow_mul h1x.le, mul_comm α s, Real.rpow_mul h1x.le])).trans
      (by
        simpa using Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hα1) hα0 zero_le_one
          (Real.rpow_nonneg h1x.le s) (by ring))
  rw [simplePsi, simplePsi, ← sub_nonneg, ← sub_div]
  exact div_nonneg_of_nonpos (by nlinarith) hs.le

private theorem simpleSemigroup_reverseHC_neg_lt (μ : FinDist ℝ α) (hpos : ∀ x, 0 < μ.pmf x)
    {p q t : ℝ} (hqp : q < p) (hp0 : p < 0) (ht : Real.log ((2 - q) / (2 - p)) ≤ t)
    {f : α → ℝ} (hf : ∀ x, 0 < f x) :
    finLpMean μ p f ≤ finLpMean μ q ((simpleSemigroup μ hpos).semigroup t f) := by
  have ht0 : 0 ≤ t := (Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))).trans ht
  have hEf : 0 < μ.expect f := by
    simpa only [finLpMean_one, abs_of_pos (hf _)] using finLpMean_pos μ 1 hf
  set u : α → ℝ := fun x => (μ.expect f)⁻¹ * f x
  have hu (x : α) : 0 < u x := mul_pos (inv_pos.mpr hEf) (hf x)
  have hEu : μ.expect u = 1 := by simp [u, μ.expect_const_mul, inv_mul_cancel₀ hEf.ne']
  set θ := (2 - p) / (2 - q)
  have hθ0 : 0 < θ := div_pos (by linarith) (by linarith)
  have hα1 : Real.exp (-t) / θ ≤ 1 := (div_le_one hθ0).mpr <| (Real.exp_le_exp.mpr <| by
    rw [show θ = ((2 - q) / (2 - p))⁻¹ from (inv_div _ _).symm, Real.log_inv]
    linarith).trans_eq (Real.exp_log hθ0)
  set g : α → ℝ := fun x => u x - 1
  set gt : α → ℝ := fun x => (Real.exp (-t) / θ) * g x
  have hEg : μ.expect g = 0 := by simp [g, μ.expect_sub, μ.expect_const, hEu]
  have hT (x : α) : (simpleSemigroup μ hpos).semigroup t u x = 1 + θ * gt x := by
    rw [simpleSemigroup_semigroup, hEu, show θ * gt x = Real.exp (-t) * g x by
      dsimp only [gt]
      field_simp [hθ0.ne']]
    dsimp only [g]
    ring
  have hpsi_eq (s : ℝ) (hs : s ≠ 0) (v : α → ℝ) (hEv : μ.expect v = 0) :
      μ.expect (fun x => (1 + v x) ^ s) = 1 + (-s) * μ.expect (fun x => simplePsi s (v x)) := by
    rw [μ.expect_congr fun x => show (1 + v x) ^ s = 1 + s * v x - s * simplePsi s (v x) by
        rw [simplePsi, mul_div_cancel₀ _ hs]
        ring,
      μ.expect_sub, μ.expect_add, μ.expect_const, μ.expect_const_mul, μ.expect_const_mul, hEv]
    ring
  have hTu := (simpleSemigroup μ hpos).semigroup_pos ht0 hu
  have hpsi_q := hpsi_eq q (hqp.trans hp0).ne (fun x => θ * gt x)
    (by simp [gt, μ.expect_const_mul, hEg])
  have hpow_le : finLpMean μ q ((simpleSemigroup μ hpos).semigroup t u) ^ p ≤
      finLpMean μ p u ^ p := by
    rw [finLpMean_of_nonneg μ (hqp.trans hp0).ne fun x => (hTu x).le,
      ← Real.rpow_mul (μ.expect_nonneg fun x => Real.rpow_nonneg (hTu x).le q),
      finLpMean_rpow μ hp0.ne u]
    simp_rw [hT, abs_of_pos (hu _), show ∀ x, u x = 1 + g x from fun _ => by ring]
    rw [hpsi_q, hpsi_eq p hp0.ne g hEg,
      show q⁻¹ * p = (-p) / (-q) by field_simp [(hqp.trans hp0).ne]]
    have hbern := rpow_one_add_le_one_add_mul_self
      (s := (-q) * μ.expect fun x => simplePsi q (θ * gt x)) (p := (-p) / (-q))
      (by linarith [hpsi_q ▸ μ.expect_nonneg fun x => Real.rpow_nonneg (hT x ▸ (hTu x).le) q])
      (div_nonneg (by linarith) (by linarith)) ((div_le_one (by linarith)).mpr (by linarith))
    rw [show (-p) / (-q) * ((-q) * μ.expect fun x => simplePsi q (θ * gt x)) =
      (-p) * μ.expect (fun x => simplePsi q (θ * gt x)) by field_simp [(hqp.trans hp0).ne]] at hbern
    linarith [mul_le_mul_of_nonneg_left (μ.expect_mono fun x => (simplePsi_comp_le hqp hp0 (by
      have := div_nonneg (Real.exp_pos (-t)).le hθ0.le
      rcases le_or_gt 0 (g x) with h | h <;> nlinarith [hu x])).trans (simplePsi_scale_le hp0
        (div_nonneg (Real.exp_pos _).le hθ0.le) hα1 (show -1 < u x - 1 by linarith [hu x])))
      (by linarith : 0 ≤ -p)]
  have hnorm : finLpMean μ p u ≤ finLpMean μ q ((simpleSemigroup μ hpos).semigroup t u) := by
    simpa only [Real.rpow_rpow_inv (finLpMean_pos μ p hu).le hp0.ne,
      Real.rpow_rpow_inv (finLpMean_pos μ q hTu).le hp0.ne] using
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (finLpMean_pos μ q hTu) p) hpow_le
        (inv_lt_zero.mpr hp0).le
  rw [finLpMean_const_mul_of_pos μ p (inv_pos.mpr hEf) hf, (simpleSemigroup μ hpos).semigroup_smul,
    finLpMean_const_mul_of_pos μ q (inv_pos.mpr hEf)
      ((simpleSemigroup μ hpos).semigroup_pos ht0 hf)] at hnorm
  exact le_of_mul_le_mul_left hnorm (inv_pos.mpr hEf)

/-- Sharp reverse HC for a simple semigroup (`q ≤ p ≤ 0`) [MosselOleszkiewiczSen2013, Thm 1.12]. -/
theorem simpleSemigroup_reverseHC_nonpos (μ : FinDist ℝ α) (hpos : ∀ x, 0 < μ.pmf x)
    {p q t : ℝ} (hqp : q ≤ p) (hp0 : p ≤ 0) (ht : Real.log ((2 - q) / (2 - p)) ≤ t)
    {f : α → ℝ} (hf : ∀ x, 0 < f x) :
    finLpMean μ p f ≤ finLpMean μ q ((simpleSemigroup μ hpos).semigroup t f) := by
  have ht0 : 0 ≤ t := (Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))).trans ht
  rcases hqp.eq_or_lt with rfl | hlt
  · exact (simpleSemigroup μ hpos).finLpMean_le_finLpMean_semigroup (by linarith) ht0 hf
  rcases hp0.lt_or_eq with hpneg | rfl
  · exact simpleSemigroup_reverseHC_neg_lt μ hpos hlt hpneg ht hf
  exact le_of_tendsto (((continuous_finLpMean μ hf).tendsto 0).comp (tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))))
    (Eventually.of_forall fun n =>
      have hpn : q / ((n : ℝ) + 2) < 0 := div_neg_of_neg_of_pos hlt (by positivity)
      simpleSemigroup_reverseHC_neg_lt μ hpos ((lt_div_iff₀ (by positivity)).mpr (by nlinarith)) hpn
        ((Real.log_le_log (div_pos (by linarith) (by linarith))
          (div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith))).trans ht) hf)

/-- Sharp reverse HC for a simple semigroup (`0 ≤ q ≤ p < 1`) [MosselOleszkiewiczSen2013, 1.12]. -/
theorem simpleSemigroup_reverseHC_nonneg (μ : FinDist ℝ α) (hpos : ∀ x, 0 < μ.pmf x)
    {p q t : ℝ} (hq0 : 0 ≤ q) (hqp : q ≤ p) (hp1 : p < 1)
    (ht : Real.log ((1 - q) * (2 - p) / ((1 - p) * (2 - q))) ≤ t)
    {f : α → ℝ} (hf : ∀ x, 0 < f x) :
    finLpMean μ p f ≤ finLpMean μ q ((simpleSemigroup μ hpos).semigroup t f) := by
  have hq1 : q < 1 := hqp.trans_lt hp1
  have hratio : (2 - Real.conjExponent p) / (2 - Real.conjExponent q) =
      (1 - q) * (2 - p) / ((1 - p) * (2 - q)) := by
    rw [show 2 - Real.conjExponent p = 1 + (1 - Real.conjExponent p) by ring,
      show 2 - Real.conjExponent q = 1 + (1 - Real.conjExponent q) by ring,
      one_sub_conjExponent hp1.ne, one_sub_conjExponent hq1.ne]
    field_simp [(show 1 - p ≠ 0 by linarith), (show 1 - q ≠ 0 by linarith),
      (show 2 - q ≠ 0 by linarith)]
    ring
  have hdual := (simpleSemigroup μ hpos).reverseHC_conjExponent (conjExponent_lt_one_of_lt_one hq1)
    (conjExponent_lt_one_of_lt_one hp1)
    ((Real.log_nonneg ((one_le_div (by nlinarith)).mpr (by nlinarith))).trans ht)
    (fun g hg => simpleSemigroup_reverseHC_nonpos μ hpos
      (conjExponent_le_conjExponent_of_lt_one hqp hp1) (hq0.eq_or_lt.elim (fun h => by simp [← h])
        fun h => (conjExponent_neg_of_pos_of_lt_one h hq1).le) (hratio.symm ▸ ht) hg) hf
  rwa [simpleSemigroup_dist, conjExponent_involutive hp1.ne,
    conjExponent_involutive hq1.ne] at hdual

/-- Sharp reverse HC for products of simple semigroups (`q ≤ p ≤ 0`) [MosselOleszkiewiczSen2013]. -/
theorem simpleSemigroup_pi_reverseHC_nonpos (μ : ∀ i, FinDist ℝ (γ i))
    (hpos : ∀ i x, 0 < (μ i).pmf x) {p q t : ℝ} (hqp : q ≤ p) (hp0 : p ≤ 0)
    (ht : Real.log ((2 - q) / (2 - p)) ≤ t) {f : (∀ i, γ i) → ℝ} (hf : ∀ x, 0 < f x) :
    finLpMean π[μ] p f ≤ finLpMean π[μ] q (Sπ[μ, hpos].semigroup t f) := by
  simpa only [FiniteMarkovSemigroup.pi_dist, simpleSemigroup_dist] using
    FiniteMarkovSemigroup.reverseHC_pi (fun i => simpleSemigroup (μ i) (hpos i)) hqp
      ((Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))).trans ht)
      (fun i _ hg => simpleSemigroup_reverseHC_nonpos (μ i) (hpos i) hqp hp0 ht hg) hf

/-- Sharp reverse HC for products of simple semigroups (`0 ≤ q ≤ p < 1`). -/
theorem simpleSemigroup_pi_reverseHC_nonneg (μ : ∀ i, FinDist ℝ (γ i))
    (hpos : ∀ i x, 0 < (μ i).pmf x) {p q t : ℝ} (hq0 : 0 ≤ q) (hqp : q ≤ p) (hp1 : p < 1)
    (ht : Real.log ((1 - q) * (2 - p) / ((1 - p) * (2 - q))) ≤ t) {f : (∀ i, γ i) → ℝ}
    (hf : ∀ x, 0 < f x) : finLpMean π[μ] p f ≤ finLpMean π[μ] q (Sπ[μ, hpos].semigroup t f) := by
  simpa only [FiniteMarkovSemigroup.pi_dist, simpleSemigroup_dist] using
    FiniteMarkovSemigroup.reverseHC_pi (fun i => simpleSemigroup (μ i) (hpos i)) hqp
      ((Real.log_nonneg ((one_le_div (by nlinarith)).mpr (by nlinarith))).trans ht)
      (fun i _ hg => simpleSemigroup_reverseHC_nonneg (μ i) (hpos i) hq0 hqp hp1 ht hg) hf

/-- Two-function reverse HC for products of simple semigroups [MosselOleszkiewiczSen2013, 7.2]. -/
theorem simpleSemigroup_pi_two_function_reverseHC (μ : ∀ i, FinDist ℝ (γ i))
    (hpos : ∀ i x, 0 < (μ i).pmf x) {p q t : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q)
    (hq1 : q < 1) (ht : Real.log ((2 - p) * (2 - q) / (4 * (1 - p) * (1 - q))) ≤ t)
    {f g : (∀ i, γ i) → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    finLpMean π[μ] p f * finLpMean π[μ] q g ≤ π[μ].expect fun x =>
      f x * Sπ[μ, hpos].semigroup t g x := by
  set S := Sπ[μ, hpos]
  set t₁ := Real.log ((2 - p) / (2 * (1 - p)))
  set t₂ := Real.log ((2 - q) / (2 * (1 - q)))
  have ht₂ : 0 ≤ t₂ := Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))
  have ht₁₂ : t₁ + t₂ = Real.log ((2 - p) * (2 - q) / (4 * (1 - p) * (1 - q))) := by
    rw [← Real.log_mul (div_pos (by linarith) (by linarith)).ne'
      (div_pos (by linarith) (by linarith)).ne']
    exact congrArg Real.log (by
      field_simp [(show 1 - p ≠ 0 by linarith), (show 1 - q ≠ 0 by linarith)]
      ring)
  have ht0 : 0 ≤ t := (add_nonneg (Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith)))
    ht₂).trans (ht₁₂.trans_le ht)
  refine two_function_nonneg_of_pos π[μ] π[μ] (S.semigroup t)
    (fun _ _ _ => by rw [S.semigroup_add_fun, S.semigroup_const]) hp0 hq0 hf hg
    fun {u v} hu hv => ?_
  have hsplit : S.semigroup t v = S.semigroup t₁ (S.semigroup t₂ (S.semigroup (t - (t₁ + t₂)) v)) :=
    by rw [← S.semigroup_add, ← S.semigroup_add, add_sub_cancel]
  exact (mul_le_mul_of_nonneg_left (hsplit ▸ ((show finLpMean π[μ] q v ≤ _ by
      simpa [S] using S.finLpMean_le_finLpMean_semigroup hq1.le (by linarith) hv).trans
      (simpleSemigroup_pi_reverseHC_nonneg μ hpos le_rfl hq0.le hq1 (by
        rw [show (1 - 0) * (2 - q) / ((1 - q) * (2 - 0)) = (2 - q) / (2 * (1 - q)) by ring])
        fun x => S.semigroup_pos (by linarith) hv x)).trans
      (simpleSemigroup_pi_reverseHC_nonpos μ hpos (conjExponent_neg_of_pos_of_lt_one hp0 hp1).le
        le_rfl (by
          rw [show 2 - Real.conjExponent p = 1 + (1 - Real.conjExponent p) by ring,
            one_sub_conjExponent hp1.ne]
          refine le_of_eq (congrArg Real.log ?_)
          field_simp [(show 1 - p ≠ 0 by linarith)]
          ring) fun x => S.semigroup_pos ht₂ (fun y => S.semigroup_pos (by linarith) hv y) x))
    (finLpMean_nonneg _ p u)).trans
    (finLpMean_mul_finLpMean_le_expect_mul π[μ] hp1 hu fun x => S.semigroup_pos ht0 hv x)

end SimpleSemigroup

local notation "Sπ[" μ ", " h "]" =>
  FiniteMarkovSemigroup.pi fun i => simpleSemigroup (μ i) (h i)

/-! ### Read-only specialization bridge onto `Cslib.BitString.noiseOp` -/
section BitStringBridge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Product simple semigroup on `ι → Bool` equals `Cslib.BitString.noiseOp (Real.exp (-t))`. -/
theorem simpleSemigroup_pi_uniformBool_semigroup_eq_noiseOp
    (hpos : ∀ b : Bool, 0 < (FinDist.uniform ℝ Bool).pmf b) (t : ℝ) (f : (ι → Bool) → ℝ) :
    (FiniteMarkovSemigroup.pi fun _ : ι =>
        simpleSemigroup (FinDist.uniform ℝ Bool) hpos).semigroup t f =
      Cslib.BitString.noiseOp (Real.exp (-t)) f := funext fun x => by
  rw [simpleSemigroup_pi_semigroup_eq_sum _ _ t f x, Cslib.BitString.noiseOp,
    Cslib.BitString.bernoulliAverage]
  refine (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun P => ?_).symm
  simp only [Equiv.coe_addLeft, Cslib.BitString.bernoulliWeight, FinDist.uniform_pmf,
    Fintype.card_bool, Nat.cast_ofNat, Pi.add_apply]
  refine congrArg (· * f (x + P)) (prod_congr rfl fun i _ => ?_)
  rcases Bool.eq_false_or_eq_true (x i) with hxi | hxi <;>
    rcases Bool.eq_false_or_eq_true (P i) with hPi | hPi <;>
    simp [hxi, hPi, show (0 : Bool) = false from rfl] <;> ring

/-- Geometric-mean (`p = 0`) reverse HC for `Cslib.BitString.noiseOp` (`0 ≤ ρ ≤ 1`). -/
theorem noiseOp_reverseHC_zero {q ρ : ℝ} (hq : q ≤ 0) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 2 / (2 - q))
    {f : (ι → Bool) → ℝ} (hf : ∀ x, 0 < f x) :
    finLpMean (FinDist.uniform ℝ (ι → Bool)) 0 f ≤
      finLpMean (FinDist.uniform ℝ (ι → Bool)) q (Cslib.BitString.noiseOp ρ f) := by
  rcases hρ0.eq_or_lt with rfl | hρpos
  · have hEq : Cslib.BitString.noiseOp 0 f = fun _ => (FinDist.uniform ℝ (ι → Bool)).expect f :=
      funext fun x => by
        rw [Cslib.BitString.noiseOp_zero, Fintype.expect_eq_sum_div_card, FinDist.expect, sum_div]
        exact sum_congr rfl fun y _ => by simp [FinDist.uniform_pmf, div_eq_inv_mul]
    have hEf : 0 < (FinDist.uniform ℝ (ι → Bool)).expect f := by
      simpa only [finLpMean_one, abs_of_pos (hf _)] using
        finLpMean_pos (FinDist.uniform ℝ (ι → Bool)) 1 hf
    rw [hEq, finLpMean_const _ q hEf]
    simpa only [finLpMean_one, abs_of_pos (hf _)] using
      finLpMean_le_finLpMean_of_le (FinDist.uniform ℝ (ι → Bool)) zero_le_one hf
  have hpos : ∀ b : Bool, 0 < (FinDist.uniform ℝ Bool).pmf b := fun _ => by
    simp [FinDist.uniform_pmf]
  have h := simpleSemigroup_pi_reverseHC_nonpos (fun _ : ι => FinDist.uniform ℝ Bool)
    (fun _ => hpos) (t := -Real.log ρ) hq le_rfl (by
      rw [sub_zero, ← Real.log_inv]
      exact Real.log_le_log (div_pos (by linarith) two_pos) <| by
        rwa [le_inv_comm₀ (div_pos (by linarith) two_pos) hρpos, inv_div]) hf
  rwa [show (π[fun _ : ι => FinDist.uniform ℝ Bool]) = FinDist.uniform ℝ (ι → Bool) from
      FinDist.ext <| funext fun _ => by simp [FinDist.pi_pmf, FinDist.uniform_pmf],
    simpleSemigroup_pi_uniformBool_semigroup_eq_noiseOp hpos, neg_neg, Real.exp_log hρpos] at h

end BitStringBridge

/-! ### Section 8: Non-simple correlated kernels with Doeblin density bound (MOS13 pp. 18-19) -/
section SingleKernel

variable {α β : Type*} [Fintype β]

/-- Expectation operator `(K f) x = E_{K x}[f]` of a finite Markov kernel `K : α → FinDist ℝ β`. -/
def kernelApply (K : α → FinDist ℝ β) (f : β → ℝ) (x : α) : ℝ := (K x).expect f

/-- Defining equation for `kernelApply`. -/
@[scoped grind =]
theorem kernelApply_def (K : α → FinDist ℝ β) (f : β → ℝ) (x : α) :
    kernelApply K f x = (K x).expect f := by rfl

/-- Residual kernel `(K(x, y) - α₀ ν(y)) / (1 - α₀)` [MosselOleszkiewiczSen2013, eq. (8.2)]. -/
noncomputable def doeblinResidual (K : α → FinDist ℝ β) (ν : FinDist ℝ β) {α₀ : ℝ} (hα1 : α₀ < 1)
    (hdoeb : ∀ x y, α₀ * ν.pmf y ≤ (K x).pmf y) (x : α) : FinDist ℝ β :=
  ⟨fun y => ((K x).pmf y - α₀ * ν.pmf y) / (1 - α₀),
    fun y => div_nonneg (sub_nonneg.mpr (hdoeb x y)) (by linarith), by
      rw [← sum_div, sum_sub_distrib, ← mul_sum, (K x).sum_eq_one, ν.sum_eq_one, mul_one,
        div_self (by linarith)]⟩

/-- Point mass of `doeblinResidual`. -/
@[simp, scoped grind =]
theorem doeblinResidual_pmf (K : α → FinDist ℝ β) (ν : FinDist ℝ β) {α₀ : ℝ} (hα1 : α₀ < 1)
    (hdoeb : ∀ x y, α₀ * ν.pmf y ≤ (K x).pmf y) (x : α) (y : β) :
    (doeblinResidual K ν hα1 hdoeb x).pmf y = ((K x).pmf y - α₀ * ν.pmf y) / (1 - α₀) := by rfl

variable [Fintype α]

/-- `doeblinResidual` preserves `μ.bind S = μ.bind K` [MosselOleszkiewiczSen2013, Prop 8.1]. -/
theorem bind_doeblinResidual (μ : FinDist ℝ α) (K : α → FinDist ℝ β) {α₀ : ℝ} (hα1 : α₀ < 1)
    (hdoeb : ∀ x y, α₀ * (μ.bind K).pmf y ≤ (K x).pmf y) :
    μ.bind (doeblinResidual K (μ.bind K) hα1 hdoeb) = μ.bind K :=
  FinDist.ext <| funext fun _ => by
    simp only [FinDist.bind_pmf, doeblinResidual_pmf, mul_div_assoc', ← sum_div, mul_sub,
      sum_sub_distrib, ← sum_mul, μ.sum_eq_one, one_mul]
    field_simp [(show 1 - α₀ ≠ 0 by linarith)]

/-- Doeblin factorization `K = T_{-log (1 - α₀)} ∘ S` [MosselOleszkiewiczSen2013, eq. (8.2)]. -/
theorem kernelApply_eq_simpleSemigroup_doeblinResidual (μ : FinDist ℝ α) (hpos : ∀ x, 0 < μ.pmf x)
    (K : α → FinDist ℝ β) {α₀ : ℝ} (hα1 : α₀ < 1)
    (hdoeb : ∀ x y, α₀ * (μ.bind K).pmf y ≤ (K x).pmf y) (f : β → ℝ) (x : α) :
    kernelApply K f x = (simpleSemigroup μ hpos).semigroup (-Real.log (1 - α₀))
      (kernelApply (doeblinResidual K (μ.bind K) hα1 hdoeb) f) x := by
  rw [simpleSemigroup_semigroup, neg_neg, Real.exp_log (by linarith),
    show μ.expect (kernelApply (doeblinResidual K (μ.bind K) hα1 hdoeb) f) = (μ.bind K).expect f
      from (μ.expect_bind ..).symm.trans (congrArg (·.expect f) (bind_doeblinResidual ..))]
  simp only [kernelApply, FinDist.expect, doeblinResidual_pmf, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun _ _ => ?_
  field_simp [(show 1 - α₀ ≠ 0 by linarith)]
  ring

private theorem finLpMean_bind_le_kernelApply (μ : FinDist ℝ α) (S : α → FinDist ℝ β) {p : ℝ}
    (hp1 : p ≤ 1) {f : β → ℝ} (hf : ∀ y, 0 < f y) :
    finLpMean (μ.bind S) p f ≤ finLpMean μ p (kernelApply S f) := by
  have hSf (x : α) : 0 < kernelApply S f x := by
    simpa only [kernelApply, finLpMean_one, abs_of_pos (hf _)] using finLpMean_pos (S x) 1 hf
  have hmono (x : α) : finLpMean (S x) p f ≤ kernelApply S f x := by
    simpa only [finLpMean_one, kernelApply, abs_of_pos (hf _)] using
      finLpMean_le_finLpMean_of_le (S x) hp1 hf
  rcases lt_trichotomy p 0 with hneg | rfl | hpos
  · rw [finLpMean_of_nonneg _ hneg.ne fun _ => (hf _).le,
      finLpMean_of_nonneg μ hneg.ne fun _ => (hSf _).le]
    exact Real.rpow_le_rpow_of_nonpos (by
      simpa only [finLpMean_one, abs_of_pos (Real.rpow_pos_of_pos (hSf _) p)] using
        finLpMean_pos μ 1 fun x => Real.rpow_pos_of_pos (hSf x) p)
      ((μ.expect_mono fun x => by
        simpa only [finLpMean_rpow (S x) hneg.ne, abs_of_pos (hf _)] using
          Real.rpow_le_rpow_of_nonpos (finLpMean_pos (S x) p hf) (hmono x) hneg.le).trans_eq
        (μ.expect_bind S fun y => f y ^ p).symm) (inv_lt_zero.mpr hneg).le
  · rw [finLpMean_zero, finLpMean_zero, μ.expect_bind]
    exact Real.exp_le_exp.mpr (μ.expect_mono fun x => by
      simpa only [Real.log_exp] using
        Real.log_le_log (Real.exp_pos _) (by simpa only [finLpMean_zero] using hmono x))
  rw [finLpMean_of_nonneg _ hpos.ne' fun _ => (hf _).le,
    finLpMean_of_nonneg μ hpos.ne' fun _ => (hSf _).le]
  exact Real.rpow_le_rpow ((μ.bind S).expect_nonneg fun y => Real.rpow_nonneg (hf y).le p)
    ((μ.expect_bind S fun y => f y ^ p).trans_le (μ.expect_mono fun x => by
      simpa only [finLpMean_rpow (S x) hpos.ne', abs_of_pos (hf _)] using
        Real.rpow_le_rpow (finLpMean_nonneg (S x) p f) (hmono x) hpos.le))
    (inv_nonneg.mpr hpos.le)

private theorem map_fst_pmf_eq_sum [DecidableEq α] (P : FinDist ℝ (α × β)) (a : α) :
    (P.map Prod.fst).pmf a = ∑ b : β, P.pmf (a, b) := by
  simp only [FinDist.map_pmf, sum_filter, Fintype.sum_prod_type]
  rw [sum_eq_single a (fun _ _ h => sum_eq_zero fun _ _ => by simp [h]) (by simp)]
  simp

private theorem map_snd_pmf_eq_sum [DecidableEq β] (P : FinDist ℝ (α × β)) (b : β) :
    (P.map Prod.snd).pmf b = ∑ a : α, P.pmf (a, b) := by
  simp only [FinDist.map_pmf, sum_filter, Fintype.sum_prod_type_right]
  rw [sum_eq_single b (fun _ _ h => sum_eq_zero fun _ _ => by simp [h]) (by simp)]
  simp

private noncomputable def condKernel [DecidableEq α] [DecidableEq β] (P : FinDist ℝ (α × β))
    (a : α) : FinDist ℝ β :=
  ⟨fun b => if (P.map Prod.fst).pmf a = 0 then (P.map Prod.snd).pmf b
      else P.pmf (a, b) / (P.map Prod.fst).pmf a,
    fun b => by split_ifs <;> first | exact (P.map Prod.snd).nonneg b |
      exact div_nonneg (P.nonneg (a, b)) ((P.map Prod.fst).nonneg a),
    by
      split_ifs with h0
      · exact (P.map Prod.snd).sum_eq_one
      · rw [← sum_div, ← map_fst_pmf_eq_sum, div_self h0]⟩

private theorem map_fst_mul_condKernel [DecidableEq α] [DecidableEq β] (P : FinDist ℝ (α × β))
    (a : α) (b : β) : (P.map Prod.fst).pmf a * (condKernel P a).pmf b = P.pmf (a, b) := by
  simp only [condKernel]
  split_ifs with h0
  · exact (mul_eq_zero_of_left h0 _).trans ((sum_eq_zero_iff_of_nonneg fun b' _ =>
      P.nonneg (a, b')).mp (by rw [← map_fst_pmf_eq_sum, h0]) b (mem_univ b)).symm
  · exact mul_div_cancel₀ _ h0

end SingleKernel

section ProductKernel

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α β : ι → Type*} [∀ i, Fintype (β i)]

/-- Indexed product of finite Markov kernels `K_i : α_i → FinDist ℝ (β_i)`. -/
def kernelPi (K : ∀ i, α i → FinDist ℝ (β i)) (x : ∀ i, α i) : FinDist ℝ (∀ i, β i) :=
  π[fun i => K i (x i)]

/-- Point mass of `kernelPi K x`. -/
@[simp, scoped grind =]
theorem kernelPi_pmf (K : ∀ i, α i → FinDist ℝ (β i)) (x : ∀ i, α i) (y : ∀ i, β i) :
    (kernelPi K x).pmf y = ∏ i, (K i (x i)).pmf (y i) := by simp [kernelPi]

variable [∀ i, Fintype (α i)]

/-- Pushforward of a product distribution through a product kernel is the product pushforward. -/
theorem bind_kernelPi (μ : ∀ i, FinDist ℝ (α i)) (K : ∀ i, α i → FinDist ℝ (β i)) :
    π[μ].bind (kernelPi K) = π[fun i => (μ i).bind (K i)] :=
  FinDist.ext <| funext fun y => by
    simp only [FinDist.bind_pmf, FinDist.pi_pmf, kernelPi_pmf, ← prod_mul_distrib]
    exact (Fintype.prod_sum fun i a => (μ i).pmf a * (K i a).pmf (y i)).symm

private noncomputable def suppResidual (μ : ∀ i, FinDist ℝ (α i))
    (K : ∀ i, α i → FinDist ℝ (β i)) {α₀ : ℝ} (hα1 : α₀ < 1)
    (hdoeb : ∀ i x y, α₀ * ((μ i).bind (K i)).pmf y ≤ (K i x).pmf y)
    (i : ι) : {a : α i // 0 < (μ i).pmf a} → FinDist ℝ (β i) :=
  doeblinResidual (fun a => K i a.val) ((suppDist (μ i)).bind fun a => K i a.val) hα1
    fun a y => suppDist_bind (μ i) (K i) ▸ hdoeb i a.val y

private theorem bind_kernelPi_suppResidual (μ : ∀ i, FinDist ℝ (α i))
    (K : ∀ i, α i → FinDist ℝ (β i)) {α₀ : ℝ} (hα1 : α₀ < 1)
    (hdoeb : ∀ i x y, α₀ * ((μ i).bind (K i)).pmf y ≤ (K i x).pmf y) :
    (π[fun i => suppDist (μ i)]).bind (kernelPi (suppResidual μ K hα1 hdoeb)) =
      π[fun i => (μ i).bind (K i)] :=
  (bind_kernelPi ..).trans <| congrArg FinDist.pi <| funext fun i => by
    rw [suppResidual, bind_doeblinResidual, suppDist_bind]

private theorem kernelPi_eq_simpleSemigroup_pi_doeblinResidual (μ : ∀ i, FinDist ℝ (α i))
    (K : ∀ i, α i → FinDist ℝ (β i)) {α₀ : ℝ} (hα1 : α₀ < 1)
    (hdoeb : ∀ i x y, α₀ * ((μ i).bind (K i)).pmf y ≤ (K i x).pmf y)
    (v : (∀ i, β i) → ℝ) (x : ∀ i, {a : α i // 0 < (μ i).pmf a}) :
    kernelApply (kernelPi fun i (a : {a : α i // 0 < (μ i).pmf a}) => K i a.val) v x =
      Sπ[fun i => suppDist (μ i), fun i => suppDist_pos (μ i)].semigroup (-Real.log (1 - α₀))
        (kernelApply (kernelPi (suppResidual μ K hα1 hdoeb)) v) x := by
  classical
  rw [simpleSemigroup_pi_semigroup_eq_sum _ _ (-Real.log (1 - α₀)), neg_neg,
    Real.exp_log (by linarith)]
  simp only [kernelApply, kernelPi, FinDist.expect, FinDist.pi_pmf, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  simp_rw [← mul_assoc, ← sum_mul, ← prod_mul_distrib]
  refine congrArg (· * v b) <| (Fintype.prod_sum fun i yi => ((1 - α₀) *
      (if yi = x i then 1 else 0) + (1 - (1 - α₀)) * (suppDist (μ i)).pmf yi) *
      (suppResidual μ K hα1 hdoeb i yi).pmf (b i)).symm ▸ prod_congr rfl fun i _ => ?_
  rw [show ∑ yi, ((1 - α₀) * (if yi = x i then 1 else 0) + (1 - (1 - α₀)) * (suppDist (μ i)).pmf yi)
        * (suppResidual μ K hα1 hdoeb i yi).pmf (b i) =
      (1 - α₀) * (suppResidual μ K hα1 hdoeb i (x i)).pmf (b i) +
        α₀ * ((suppDist (μ i)).bind (suppResidual μ K hα1 hdoeb i)).pmf (b i) by
    simp only [sub_sub_cancel, add_mul, sum_add_distrib, mul_assoc, ← mul_sum, FinDist.bind_pmf,
      ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte],
    suppResidual, bind_doeblinResidual]
  simp only [doeblinResidual_pmf]
  field_simp [(show 1 - α₀ ≠ 0 by linarith)]
  ring

private theorem kernelPi_reverseHC_of_simple (μ : ∀ i, FinDist ℝ (α i))
    (K : ∀ i, α i → FinDist ℝ (β i)) {α₀ p q : ℝ} (hα1 : α₀ < 1)
    (hdoeb : ∀ i x y, α₀ * ((μ i).bind (K i)).pmf y ≤ (K i x).pmf y) (hp1 : p ≤ 1)
    (hsimple : ∀ g : (∀ i, {a : α i // 0 < (μ i).pmf a}) → ℝ, (∀ x, 0 < g x) →
      finLpMean (π[fun i => suppDist (μ i)]) p g ≤ finLpMean (π[fun i => suppDist (μ i)]) q
        (Sπ[fun i => suppDist (μ i), fun i => suppDist_pos (μ i)].semigroup (-Real.log (1 - α₀)) g))
    {f : (∀ i, β i) → ℝ} (hf : ∀ y, 0 < f y) : finLpMean (π[fun i => (μ i).bind (K i)]) p f ≤
      finLpMean π[μ] q (kernelApply (kernelPi K) f) := by
  have h2 := hsimple (kernelApply (kernelPi (suppResidual μ K hα1 hdoeb)) f) fun x => by
    simpa only [kernelApply, finLpMean_one, abs_of_pos (hf _)] using
      finLpMean_pos (kernelPi (suppResidual μ K hα1 hdoeb) x) 1 hf
  rw [show Sπ[fun i => suppDist (μ i), fun i => suppDist_pos (μ i)].semigroup (-Real.log (1 - α₀))
        (kernelApply (kernelPi (suppResidual μ K hα1 hdoeb)) f) =
      kernelApply (kernelPi fun i (a : {a : α i // 0 < (μ i).pmf a}) => K i a.val) f from
      funext fun x => (kernelPi_eq_simpleSemigroup_pi_doeblinResidual μ K hα1 hdoeb f x).symm] at h2
  exact (bind_kernelPi_suppResidual μ K hα1 hdoeb ▸ finLpMean_bind_le_kernelApply
    (π[fun i => suppDist (μ i)]) (kernelPi (suppResidual μ K hα1 hdoeb)) hp1 hf).trans
    (h2.trans_eq (suppDist_pi_finLpMean μ q (kernelApply (kernelPi K) f)))

/-- Reverse HC for Doeblin product kernels (`q ≤ p ≤ 0`) [MosselOleszkiewiczSen2013, Prop 8.1]. -/
theorem kernelPi_reverseHC_nonpos (μ : ∀ i, FinDist ℝ (α i)) (K : ∀ i, α i → FinDist ℝ (β i))
    {α₀ p q : ℝ} (hα1 : α₀ < 1)
    (hdoeb : ∀ i x y, α₀ * ((μ i).bind (K i)).pmf y ≤ (K i x).pmf y) (hqp : q ≤ p) (hp0 : p ≤ 0)
    (ht : Real.log ((2 - q) / (2 - p)) ≤ -Real.log (1 - α₀)) {f : (∀ i, β i) → ℝ}
    (hf : ∀ y, 0 < f y) : finLpMean (π[fun i => (μ i).bind (K i)]) p f ≤
      finLpMean π[μ] q (kernelApply (kernelPi K) f) :=
  kernelPi_reverseHC_of_simple μ K hα1 hdoeb (by linarith)
    (fun _ hg => simpleSemigroup_pi_reverseHC_nonpos _ _ hqp hp0 ht hg) hf

/-- Reverse HC for Doeblin product kernels (`0 ≤ q ≤ p < 1`) [MosselOleszkiewiczSen2013, 8.1]. -/
theorem kernelPi_reverseHC_nonneg (μ : ∀ i, FinDist ℝ (α i)) (K : ∀ i, α i → FinDist ℝ (β i))
    {α₀ p q : ℝ} (hα1 : α₀ < 1)
    (hdoeb : ∀ i x y, α₀ * ((μ i).bind (K i)).pmf y ≤ (K i x).pmf y) (hq0 : 0 ≤ q) (hqp : q ≤ p)
    (hp1 : p < 1) (ht : Real.log ((1 - q) * (2 - p) / ((1 - p) * (2 - q))) ≤ -Real.log (1 - α₀))
    {f : (∀ i, β i) → ℝ} (hf : ∀ y, 0 < f y) : finLpMean (π[fun i => (μ i).bind (K i)]) p f ≤
      finLpMean π[μ] q (kernelApply (kernelPi K) f) :=
  kernelPi_reverseHC_of_simple μ K hα1 hdoeb hp1.le
    (fun _ hg => simpleSemigroup_pi_reverseHC_nonneg _ _ hq0 hqp hp1 ht hg) hf

/-- Two-function reverse HC for Doeblin product kernels [MosselOleszkiewiczSen2013, Cor 8.2]. -/
theorem kernelPi_two_function_reverseHC (μ : ∀ i, FinDist ℝ (α i)) (K : ∀ i, α i → FinDist ℝ (β i))
    {α₀ p q : ℝ} (hα1 : α₀ < 1)
    (hdoeb : ∀ i x y, α₀ * ((μ i).bind (K i)).pmf y ≤ (K i x).pmf y)
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (ht : Real.log ((2 - p) * (2 - q) / (4 * (1 - p) * (1 - q))) ≤ -Real.log (1 - α₀))
    {f : (∀ i, α i) → ℝ} {g : (∀ i, β i) → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ y, 0 ≤ g y) :
    finLpMean π[μ] p f * finLpMean (π[fun i => (μ i).bind (K i)]) q g ≤
      π[μ].expect fun x => f x * kernelApply (kernelPi K) g x := by
  refine two_function_nonneg_of_pos π[μ] (π[fun i => (μ i).bind (K i)]) (kernelApply (kernelPi K))
    (fun _ _ x => by
      rw [kernelApply, kernelApply, (kernelPi K x).expect_add, (kernelPi K x).expect_const])
    hp0 hq0 hf hg fun {u v} hu hv => ?_
  have hrhc := simpleSemigroup_pi_two_function_reverseHC (fun i => suppDist (μ i))
    (fun i => suppDist_pos (μ i)) hp0 hp1 hq0 hq1 ht (f := fun x => u fun i => (x i).val)
    (g := kernelApply (kernelPi (suppResidual μ K hα1 hdoeb)) v) (fun _ => (hu _).le)
    fun x => (kernelPi (suppResidual μ K hα1 hdoeb) x).expect_nonneg fun y => (hv y).le
  simp_rw [← kernelPi_eq_simpleSemigroup_pi_doeblinResidual μ K hα1 hdoeb v] at hrhc
  rw [suppDist_pi_finLpMean μ p u, show (π[fun i => suppDist (μ i)]).expect (fun x =>
        (u fun i => (x i).val) * kernelApply (kernelPi fun i (a : {a : α i // 0 < (μ i).pmf a}) =>
          K i a.val) v x) = π[μ].expect fun x => u x * kernelApply (kernelPi K) v x from
      suppDist_pi_expect μ fun x => u x * kernelApply (kernelPi K) v x] at hrhc
  exact (mul_le_mul_of_nonneg_left (bind_kernelPi_suppResidual μ K hα1 hdoeb ▸
    finLpMean_bind_le_kernelApply (π[fun i => suppDist (μ i)])
      (kernelPi (suppResidual μ K hα1 hdoeb)) hq1.le hv) (finLpMean_nonneg _ p u)).trans hrhc

private theorem jointPi_prob_eq_expect_cond [∀ i, DecidableEq (α i)] [∀ i, DecidableEq (β i)]
    (P : ∀ i, FinDist ℝ (α i × β i)) (A : Set (∀ i, α i)) (B : Set (∀ i, β i)) :
    ((π[fun i => (P i).map Prod.fst]).expect fun x =>
        A.indicator 1 x * kernelApply (kernelPi fun i => condKernel (P i)) (B.indicator 1) x) =
      π[P].prob fun z => (fun i => (z i).1) ∈ A ∧ (fun i => (z i).2) ∈ B := by
  classical
  rw [π[P].prob_eq_expect_ite]
  simp only [FinDist.expect, kernelApply, mul_sum]
  rw [← Fintype.sum_prod_type (f := fun w : (∀ i, α i) × (∀ i, β i) =>
      (π[fun i => (P i).map Prod.fst]).pmf w.1 * (A.indicator 1 w.1 *
        ((kernelPi (fun i => condKernel (P i)) w.1).pmf w.2 * B.indicator 1 w.2))),
    Fintype.sum_equiv piProdEquiv.symm _ _ fun w => ?_]
  rw [← show (π[fun i => (P i).map Prod.fst]).pmf w.1 *
      (kernelPi (fun i => condKernel (P i)) w.1).pmf w.2 = π[P].pmf (piProdEquiv.symm w) by
      simp only [FinDist.pi_pmf, kernelPi_pmf, ← prod_mul_distrib, piProdEquiv,
        Equiv.coe_fn_symm_mk]
      exact prod_congr rfl fun i _ => map_fst_mul_condKernel (P i) (w.1 i) (w.2 i)]
  by_cases h1 : w.1 ∈ A <;> by_cases h2 : w.2 ∈ B <;> simp [piProdEquiv, h1, h2]

private theorem jointPi_condKernel_indep [∀ i, DecidableEq (α i)] [∀ i, DecidableEq (β i)]
    (P : ∀ i, FinDist ℝ (α i × β i))
    (hge : ∀ i a b, ((P i).map Prod.fst).pmf a * ((P i).map Prod.snd).pmf b ≤ (P i).pmf (a, b))
    (A : Set (∀ i, α i)) (B : Set (∀ i, β i)) :
    (π[P].prob fun z => (fun i => (z i).1) ∈ A ∧ (fun i => (z i).2) ∈ B) =
      (π[fun i => (P i).map Prod.fst]).prob (· ∈ A) *
        (π[fun i => (P i).map Prod.snd]).prob (· ∈ B) := by
  classical
  have hK (i : ι) (a : α i) : condKernel (P i) a = (P i).map Prod.snd := FinDist.ext <| funext
    fun b => ite_eq_left_iff.mpr fun ha => by
      have h0 := (sum_eq_zero_iff_of_nonneg fun q _ => sub_nonneg.mpr (hge i q.1 q.2)).mp (by
        simpa [FinDist.prod_pmf] using (sum_sub_distrib ..).trans (sub_eq_zero.mpr <|
          (P i).sum_eq_one.trans (((P i).map Prod.fst).prod ((P i).map Prod.snd)).sum_eq_one.symm))
        (a, b) (mem_univ _)
      exact (div_eq_iff ha).mpr (by linarith)
  rw [← jointPi_prob_eq_expect_cond P A B]
  simp_rw [show ∀ x, kernelApply (kernelPi fun i => condKernel (P i)) (B.indicator 1) x =
    (π[fun i => (P i).map Prod.snd]).prob (· ∈ B) from fun _ => by
      simp [kernelApply, kernelPi, hK, FinDist.prob_eq_expect_ite, FinDist.expect,
        Set.indicator_apply], FinDist.expect_mul_const]
  simp [FinDist.prob_eq_expect_ite, FinDist.expect, Set.indicator_apply]

/-- Reverse small-set expansion for correlated joint product spaces [MosselOleszkiewiczSen2013]. -/
theorem jointPi_reverse_small_set_expansion [∀ i, DecidableEq (α i)] [∀ i, DecidableEq (β i)]
    (P : ∀ i, FinDist ℝ (α i × β i)) {α₀ ε : ℝ} (hα0 : 0 < α₀) (hα1 : α₀ ≤ 1) (hε0 : 0 ≤ ε)
    (hdoeb : ∀ i a b, α₀ * ((P i).map Prod.fst).pmf a * ((P i).map Prod.snd).pmf b ≤
      (P i).pmf (a, b)) {A : Set (∀ i, α i)} {B : Set (∀ i, β i)}
    (hA : ε ≤ (π[fun i => (P i).map Prod.fst]).prob (· ∈ A))
    (hB : ε ≤ (π[fun i => (P i).map Prod.snd]).prob (· ∈ B)) :
    ε ^ ((2 - √(1 - α₀)) / (1 - √(1 - α₀))) ≤
      π[P].prob fun z => (fun i => (z i).1) ∈ A ∧ (fun i => (z i).2) ∈ B := by
  classical
  have hsqrt1 : √(1 - α₀) < 1 := (Real.sqrt_lt' one_pos).mpr (by linarith)
  rcases hε0.eq_or_lt with rfl | hεpos
  · rw [Real.zero_rpow (div_pos (by linarith) (by linarith)).ne']
    exact π[P].prob_nonneg _
  rcases hα1.eq_or_lt with rfl | hα_lt
  · rw [sub_self, Real.sqrt_zero, sub_zero, sub_zero, div_one, Real.rpow_two,
      jointPi_condKernel_indep P (fun i a b => by simpa only [one_mul] using hdoeb i a b)]
    nlinarith
  have hmarg (i : ι) : ((P i).map Prod.fst).bind (condKernel (P i)) = (P i).map Prod.snd :=
    FinDist.ext <| funext fun b => by
      rw [FinDist.bind_pmf, map_snd_pmf_eq_sum]
      exact sum_congr rfl fun a _ => map_fst_mul_condKernel (P i) a b
  have hdoebK (i : ι) (a : α i) (b : β i) :
      α₀ * (((P i).map Prod.fst).bind (condKernel (P i))).pmf b ≤ (condKernel (P i) a).pmf b := by
    rw [hmarg i]
    simp only [condKernel]
    split_ifs with h0
    · exact mul_le_of_le_one_left (((P i).map Prod.snd).nonneg b) hα1
    · rw [le_div_iff₀ (lt_of_le_of_ne (((P i).map Prod.fst).nonneg a) (Ne.symm h0))]
      simpa only [mul_assoc, mul_comm (((P i).map Prod.snd).pmf b)] using hdoeb i a b
  set ρ := 1 - α₀
  have hρ0 : 0 < ρ := by linarith
  set p := 2 * (1 - √ρ) / (2 - √ρ)
  have hp0 : 0 < p := div_pos (by linarith) (by linarith)
  have hp1 : p < 1 := (div_lt_one (by linarith)).mpr (by linarith [Real.sqrt_pos.mpr hρ0])
  have ht_eq : Real.log ((2 - p) * (2 - p) / (4 * (1 - p) * (1 - p))) = -Real.log (1 - α₀) := by
    rw [← Real.log_inv]
    refine congrArg Real.log ?_
    set s := √ρ
    have h2s : 2 - s ≠ 0 := by linarith
    have h1p : 1 - p ≠ 0 := by linarith
    have hs2 : 1 - α₀ = s ^ 2 := (Real.sq_sqrt hρ0.le).symm
    dsimp only [p] at h1p ⊢
    change (2 - 2 * (1 - s) / (2 - s)) * (2 - 2 * (1 - s) / (2 - s)) /
        (4 * (1 - 2 * (1 - s) / (2 - s)) * (1 - 2 * (1 - s) / (2 - s))) = (1 - α₀)⁻¹
    rw [hs2]
    field_simp [h2s, (Real.sqrt_pos.mpr hρ0).ne', h1p]
    ring
  have hrhc := kernelPi_two_function_reverseHC (fun i => (P i).map Prod.fst)
    (fun i => condKernel (P i)) hα_lt hdoebK hp0 hp1 hp0 hp1 ht_eq.le
    (f := A.indicator 1) (g := B.indicator 1)
    (Set.indicator_nonneg fun _ _ => zero_le_one) (Set.indicator_nonneg fun _ _ => zero_le_one)
  simp_rw [hmarg, finLpMean_indicator_one _ hp0] at hrhc
  rw [jointPi_prob_eq_expect_cond P A B] at hrhc
  rw [show ε ^ ((2 - √(1 - α₀)) / (1 - √(1 - α₀))) = ε ^ p⁻¹ * ε ^ p⁻¹ by
    rw [← Real.rpow_add hεpos]
    refine congrArg (ε ^ ·) ?_
    dsimp only [p, ρ]
    field_simp [(show 1 - √(1 - α₀) ≠ 0 by linarith), (show 2 - √(1 - α₀) ≠ 0 by linarith)]
    ring]
  exact (mul_le_mul (Real.rpow_le_rpow hε0 hA (inv_nonneg.mpr hp0.le))
    (Real.rpow_le_rpow hε0 hB (inv_nonneg.mpr hp0.le))
    (Real.rpow_nonneg hε0 _) (Real.rpow_nonneg (hε0.trans hA) _)).trans hrhc

end ProductKernel

/-! ### Definition 7.3 & Lemma 7.4: `ρ`-correlated product spaces (MOS13 p. 17) -/
section CorrelatedProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {γ : ι → Type*} [∀ i, Fintype (γ i)]
  [∀ i, DecidableEq (γ i)]

/-- Single-coordinate **`ρ`-correlated pair distribution** [MosselOleszkiewiczSen2013, Def. 7.3]. -/
def rhoCorrelatedPair {α : Type*} [Fintype α] [DecidableEq α] (μ : FinDist ℝ α) (ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) : FinDist ℝ (α × α) :=
  ⟨fun p => μ.pmf p.1 * (FinDist.mix (FinDist.point p.1) μ ρ hρ0 hρ1).pmf p.2,
    fun p => mul_nonneg (μ.nonneg p.1) ((FinDist.mix (FinDist.point p.1) μ ρ hρ0 hρ1).nonneg p.2),
    by
      rw [Fintype.sum_prod_type]
      simp_rw [← mul_sum, (FinDist.mix _ _ _ _ _).sum_eq_one, mul_one, μ.sum_eq_one]⟩

/-- Point mass of `rhoCorrelatedPair μ ρ hρ0 hρ1`. -/
@[simp, scoped grind =]
theorem rhoCorrelatedPair_pmf {α : Type*} [Fintype α] [DecidableEq α] (μ : FinDist ℝ α) (ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (p : α × α) : (rhoCorrelatedPair μ ρ hρ0 hρ1).pmf p =
      μ.pmf p.1 * (ρ * (if p.2 = p.1 then 1 else 0) + (1 - ρ) * μ.pmf p.2) := by
  simp [rhoCorrelatedPair, FinDist.mix_pmf, FinDist.point_pmf]

/-- Product-space **`ρ`-correlated pair distribution** [MosselOleszkiewiczSen2013, Def. 7.3]. -/
def rhoCorrelatedPi (μ : ∀ i, FinDist ℝ (γ i)) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    FinDist ℝ ((∀ i, γ i) × (∀ i, γ i)) where
  pmf p := ∏ i, (rhoCorrelatedPair (μ i) ρ hρ0 hρ1).pmf (p.1 i, p.2 i)
  nonneg p := prod_nonneg fun i _ => (rhoCorrelatedPair (μ i) ρ hρ0 hρ1).nonneg _
  sum_eq_one := by
    rw [Fintype.sum_equiv piProdEquiv.symm
      (fun p => ∏ i, (rhoCorrelatedPair (μ i) ρ hρ0 hρ1).pmf (p.1 i, p.2 i))
      (fun q => ∏ i, (rhoCorrelatedPair (μ i) ρ hρ0 hρ1).pmf (q i)) fun _ => rfl]
    simpa only [FinDist.pi_pmf] using (π[fun i => rhoCorrelatedPair (μ i) ρ hρ0 hρ1]).sum_eq_one

/-- Point mass of `rhoCorrelatedPi μ ρ hρ0 hρ1`. -/
@[simp, scoped grind =]
theorem rhoCorrelatedPi_pmf (μ : ∀ i, FinDist ℝ (γ i)) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (p : (∀ i, γ i) × (∀ i, γ i)) : (rhoCorrelatedPi μ ρ hρ0 hρ1).pmf p =
      ∏ i, (rhoCorrelatedPair (μ i) ρ hρ0 hρ1).pmf (p.1 i, p.2 i) := by rfl

/-- At `ρ = 0`, `rhoCorrelatedPi` is `(FinDist.pi μ).prod (FinDist.pi μ)`. -/
@[simp, scoped grind =]
theorem rhoCorrelatedPi_zero (μ : ∀ i, FinDist ℝ (γ i)) :
    rhoCorrelatedPi μ 0 le_rfl zero_le_one = π[μ].prod π[μ] :=
  FinDist.ext <| funext fun _ => by simp [FinDist.prod_pmf, FinDist.pi_pmf, prod_mul_distrib]

/-- Reverse small-set expansion for `ρ`-correlated product spaces [MosselOleszkiewiczSen2013]. -/
theorem rhoCorrelatedPi_reverse_small_set_expansion (μ : ∀ i, FinDist ℝ (γ i)) {ρ ε : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hε0 : 0 ≤ ε) {A B : Set (∀ i, γ i)}
    (hA : ε ≤ π[μ].prob (· ∈ A)) (hB : ε ≤ π[μ].prob (· ∈ B)) :
    ε ^ ((2 - √ρ) / (1 - √ρ)) ≤
      (rhoCorrelatedPi μ ρ hρ0 hρ1.le).prob fun p => p.1 ∈ A ∧ p.2 ∈ B := by
  classical
  let P := fun i => rhoCorrelatedPair (μ i) ρ hρ0 hρ1.le
  have hfst (i : ι) : (P i).map Prod.fst = μ i := FinDist.ext <| funext fun a => by
    rw [map_fst_pmf_eq_sum]
    simp [P, ← mul_sum, sum_add_distrib, (μ i).sum_eq_one]
  have hsnd (i : ι) : (P i).map Prod.snd = μ i := FinDist.ext <| funext fun b => by
    simp only [map_snd_pmf_eq_sum, P, rhoCorrelatedPair_pmf, mul_add, sum_add_distrib, ← sum_mul,
      (μ i).sum_eq_one, one_mul, ← mul_assoc, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ,
      ↓reduceIte]
    ring
  have h := jointPi_reverse_small_set_expansion P (by linarith : 0 < 1 - ρ) (by linarith) hε0
    (fun i a b => by
      rw [hfst i, hsnd i]
      simp only [P, rhoCorrelatedPair_pmf]
      linarith [mul_nonneg ((μ i).nonneg a) (mul_nonneg hρ0
        (show 0 ≤ if b = a then (1 : ℝ) else 0 by split_ifs <;> norm_num))])
    (by simpa only [hfst] using hA) (by simpa only [hsnd] using hB)
  rw [show 1 - (1 - ρ) = ρ by ring] at h
  exact h.trans_eq (by
    simp only [FinDist.prob, FinDist.pi_pmf, rhoCorrelatedPi_pmf, P]
    exact Fintype.sum_equiv piProdEquiv _ _ fun _ => rfl)

end CorrelatedProduct

/-! ### `k`-variate correlated-chain reverse hypercontractivity -/

/-- Iterated expectation functional along a `k`-step Markov chain. -/
def chainApply : ∀ {k : ℕ} {γ : Fin (k + 1) → Type*} [∀ j, Fintype (γ j)],
    (∀ j : Fin k, γ j.castSucc → FinDist ℝ (γ j.succ)) →
    (∀ j : Fin (k + 1), γ j → ℝ) → γ 0 → ℝ
  | 0, _, _, _, f => f 0
  | _ + 1, _, _, K, f => fun x =>
      f 0 x * kernelApply (K 0) (chainApply (fun j => K j.succ) (fun j => f j.succ)) x

/-- Base equation (`k = 0`) for `chainApply`. -/
@[simp, scoped grind =]
theorem chainApply_zero {γ : Fin 1 → Type*} [∀ j, Fintype (γ j)]
    (K : ∀ j : Fin 0, γ j.castSucc → FinDist ℝ (γ j.succ)) (f : ∀ j : Fin 1, γ j → ℝ) :
    chainApply K f = f 0 := by rfl

/-- Step equation (`k + 1`) for `chainApply`. -/
@[simp, scoped grind =]
theorem chainApply_succ {k : ℕ} {γ : Fin (k + 2) → Type*} [∀ j, Fintype (γ j)]
    (K : ∀ j : Fin (k + 1), γ j.castSucc → FinDist ℝ (γ j.succ))
    (f : ∀ j : Fin (k + 2), γ j → ℝ) (x : γ 0) :
    chainApply K f x =
      f 0 x * kernelApply (K 0) (chainApply (fun j => K j.succ) (fun j => f j.succ)) x := by rfl

private theorem chainApply_pos : ∀ {k : ℕ} {γ : Fin (k + 1) → Type*} [∀ j, Fintype (γ j)]
    (K : ∀ j : Fin k, γ j.castSucc → FinDist ℝ (γ j.succ))
    {f : ∀ j : Fin (k + 1), γ j → ℝ}, (∀ j x, 0 < f j x) → ∀ x, 0 < chainApply K f x
  | 0, _, _, _, _, hf, x => hf 0 x
  | _ + 1, _, _, K, f, hf, x =>
    have hnext := chainApply_pos (fun j => K j.succ) (fun j => hf j.succ)
    mul_pos (hf 0 x) (by
      simpa only [kernelApply, finLpMean_one, abs_of_pos (hnext _)] using
        finLpMean_pos (K 0 x) 1 hnext)

private theorem chainApply_finLpMean_le :
    ∀ {k : ℕ} {γ : Fin (k + 1) → Type*} [∀ j, Fintype (γ j)] (μ : ∀ j, FinDist ℝ (γ j))
      (K : ∀ j : Fin k, γ j.castSucc → FinDist ℝ (γ j.succ)) {r p : Fin (k + 1) → ℝ},
      (∀ j : Fin k, 0 < r j.castSucc) → (∀ j : Fin k, p j.castSucc < r j.castSucc) →
      p (Fin.last k) ≤ r (Fin.last k) →
      (∀ (j : Fin k) (g : γ j.succ → ℝ), (∀ y, 0 < g y) → finLpMean (μ j.succ) (r j.succ) g ≤
        finLpMean (μ j.castSucc) (r j.castSucc * Real.conjExponent (p j.castSucc / r j.castSucc))
          (kernelApply (K j) g)) → ∀ {f : ∀ j : Fin (k + 1), γ j → ℝ}, (∀ j x, 0 < f j x) →
        (∏ j : Fin (k + 1), finLpMean (μ j) (p j) (f j)) ≤ finLpMean (μ 0) (r 0) (chainApply K f)
  | 0, _, _, μ, _, _, _, _, _, hlast, _, _, hf => by
    rw [Fin.prod_univ_one, chainApply_zero]
    exact finLpMean_le_finLpMean_of_le (μ 0) hlast (hf 0)
  | k + 1, γ, _, μ, K, r, p, hr, hpr, hlast, hstep, f, hf => by
    rw [Fin.prod_univ_succ]
    set g := chainApply (fun j => K j.succ) (fun j => f j.succ)
    have hg := chainApply_pos (fun j => K j.succ) (fun j => hf j.succ)
    let K0 : γ 0 → FinDist ℝ (γ (Fin.succ 0)) := K 0
    have hKg (x : γ 0) : 0 < kernelApply K0 g x := by
      simpa only [kernelApply, finLpMean_one, abs_of_pos (hg _)] using finLpMean_pos (K0 x) 1 hg
    have hr0 : 0 < r 0 := by simpa using hr 0
    have hhold := finLpMean_mul_finLpMean_le_expect_mul (μ 0)
      ((div_lt_one hr0).mpr (by simpa using hpr 0))
      (fun x => Real.rpow_pos_of_pos (hf 0 x) (r 0)) (fun x => Real.rpow_pos_of_pos (hKg x) (r 0))
    rw [finLpMean_rpow_apply (μ 0) (r 0) (p 0 / r 0) (hf 0),
      finLpMean_rpow_apply (μ 0) (r 0) (Real.conjExponent (p 0 / r 0)) hKg,
      mul_div_cancel₀ _ hr0.ne',
      show ((μ 0).expect fun x => f 0 x ^ r 0 * kernelApply K0 g x ^ r 0) =
          finLpMean (μ 0) (r 0) (chainApply K f) ^ r 0 by
        rw [finLpMean_rpow (μ 0) hr0.ne']
        exact (μ 0).expect_congr fun x => by
          change f 0 x ^ r 0 * kernelApply K0 g x ^ r 0 = |f 0 x * kernelApply K0 g x| ^ r 0
          rw [abs_of_pos (mul_pos (hf 0 x) (hKg x)), Real.mul_rpow (hf 0 x).le (hKg x).le],
      ← Real.mul_rpow (finLpMean_nonneg _ _ _) (finLpMean_nonneg _ _ _)] at hhold
    exact (mul_le_mul_of_nonneg_left ((chainApply_finLpMean_le (fun j => μ j.succ)
        (fun j => K j.succ) (r := fun j => r j.succ) (p := fun j => p j.succ)
        (fun j => hr j.succ) (fun j => hpr j.succ) hlast (fun j => hstep j.succ)
        (fun j => hf j.succ)).trans (hstep 0 g hg))
      (finLpMean_nonneg _ _ _)).trans (by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (mul_nonneg (finLpMean_nonneg _ _ _)
        (finLpMean_nonneg _ _ _)) (r 0)) hhold (inv_nonneg.mpr hr0.le)
      rw [Real.rpow_rpow_inv (mul_nonneg (finLpMean_nonneg _ _ _) (finLpMean_nonneg _ _ _))
        hr0.ne', Real.rpow_rpow_inv (finLpMean_nonneg _ _ _) hr0.ne'] at h1
      exact h1)

/-- `k`-variate correlated-chain reverse HC: `∏_j ‖f_j‖_{L^{p_j}(μ_j)} ≤ E[∏_j f_j(X_j)]`. -/
theorem chainApply_reverseHC {k : ℕ} {γ : Fin (k + 1) → Type*} [∀ j, Fintype (γ j)]
    (μ : ∀ j, FinDist ℝ (γ j)) (K : ∀ j : Fin k, γ j.castSucc → FinDist ℝ (γ j.succ))
    {r p : Fin (k + 1) → ℝ} (hr0 : r 0 = 1) (hr : ∀ j : Fin k, 0 < r j.castSucc)
    (hpr : ∀ j : Fin k, p j.castSucc < r j.castSucc) (hlast : p (Fin.last k) ≤ r (Fin.last k))
    (hstep : ∀ (j : Fin k) (g : γ j.succ → ℝ), (∀ y, 0 < g y) → finLpMean (μ j.succ) (r j.succ) g ≤
      finLpMean (μ j.castSucc) (r j.castSucc * Real.conjExponent (p j.castSucc / r j.castSucc))
        (kernelApply (K j) g)) {f : ∀ j : Fin (k + 1), γ j → ℝ} (hf : ∀ j x, 0 < f j x) :
    (∏ j : Fin (k + 1), finLpMean (μ j) (p j) (f j)) ≤ (μ 0).expect (chainApply K f) := by
  simpa only [hr0, finLpMean_one, (μ 0).expect_congr fun x => abs_of_pos (chainApply_pos K hf x)]
    using chainApply_finLpMean_le μ K hr hpr hlast hstep hf

/-- `k`-variate correlated-chain reverse HC for product simple semigroups. -/
theorem simpleSemigroup_pi_chain_reverseHC {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {γ : ι → Type*} [∀ i, Fintype (γ i)] [∀ i, DecidableEq (γ i)]
    (μ : ∀ i, FinDist ℝ (γ i)) (hpos : ∀ i x, 0 < (μ i).pmf x)
    (ρ : Fin k → ℝ) (hρ0 : ∀ j, 0 < ρ j) (hρ1 : ∀ j, ρ j ≤ 1)
    {r p : Fin (k + 1) → ℝ} (hr0 : r 0 = 1) (hr : ∀ j : Fin k, 0 < r j.castSucc)
    (hr1 : ∀ j : Fin k, r j.succ < 1) (hpr : ∀ j : Fin k, p j.castSucc < r j.castSucc)
    (hlast : p (Fin.last k) ≤ r (Fin.last k))
    (hcorr : ∀ j : Fin k,
      Real.log ((1 - r j.castSucc * Real.conjExponent (p j.castSucc / r j.castSucc)) /
        (1 - r j.succ)) ≤ -Real.log (ρ j))
    {f : Fin (k + 1) → (∀ i, γ i) → ℝ} (hf : ∀ j x, 0 < f j x) :
    (∏ j : Fin (k + 1), finLpMean π[μ] (p j) (f j)) ≤ π[μ].expect (chainApply
      (fun j x => π[fun i => FinDist.mix (FinDist.point (x i)) (μ i) (ρ j)
        (hρ0 j).le (hρ1 j)]) f) :=
  chainApply_reverseHC (fun _ => π[μ]) _ hr0 hr hpr hlast (fun j g hg => by
    rw [show kernelApply (fun x => π[fun i => FinDist.mix (FinDist.point (x i)) (μ i) (ρ j)
        (hρ0 j).le (hρ1 j)]) g = Sπ[μ, hpos].semigroup (-Real.log (ρ j)) g from funext fun x => by
      rw [simpleSemigroup_pi_semigroup_eq_sum μ hpos (-Real.log (ρ j)), neg_neg,
        Real.exp_log (hρ0 j)]
      simp [kernelApply, FinDist.expect, FinDist.pi_pmf, FinDist.mix_pmf, FinDist.point_pmf]]
    rcases le_or_gt (r j.castSucc * Real.conjExponent (p j.castSucc / r j.castSucc))
        (r j.succ) with hle | hlt
    · exact simpleSemigroup_pi_reverseHC μ hpos hle (hr1 j) (hcorr j) hg
    · have hrj : r j.castSucc ≤ 1 := by
        cases h : j.val with
        | zero => exact (congrArg r (Fin.ext h)).trans_le hr0.le
        | succ m =>
          have hm : m < k := by omega
          exact (congrArg r (Fin.ext h)).trans_le (hr1 ⟨m, hm⟩).le
      have hq'1 : r j.castSucc * Real.conjExponent (p j.castSucc / r j.castSucc) ≤ 1 :=
        (mul_le_of_le_one_right (hr j).le
          (conjExponent_lt_one_of_lt_one ((div_lt_one (hr j)).mpr (hpr j))).le).trans hrj
      exact (finLpMean_le_finLpMean_of_le π[μ] hlt.le hg).trans (by
        simpa only [FiniteMarkovSemigroup.pi_dist, simpleSemigroup_dist] using
          Sπ[μ, hpos].finLpMean_le_finLpMean_semigroup hq'1
            (neg_nonneg.mpr (Real.log_nonpos (hρ0 j).le (hρ1 j))) hg))
    hf

/-! ### Boundary and non-vacuity examples -/

private noncomputable def twoBitDist : FinDist ℝ Bool :=
  ⟨fun b => if b then 1 / 4 else 3 / 4, fun b => by cases b <;> norm_num,
    by norm_num [Fintype.sum_bool]⟩

private example : (simpleSemigroup twoBitDist fun b => by
    cases b <;> norm_num [twoBitDist]).SatisfiesPLogSob (1 / 2) 4 :=
  simpleSemigroup_satisfiesPLogSob twoBitDist _ (by norm_num) (by norm_num)

private example (A B : Set (Fin 2 → Bool)) {ε : ℝ} (hε : 0 ≤ ε)
    (hA : ε ≤ (π[fun _ : Fin 2 => twoBitDist]).prob (· ∈ A))
    (hB : ε ≤ (π[fun _ : Fin 2 => twoBitDist]).prob (· ∈ B)) :
    ε ^ (2 : ℝ) ≤ (rhoCorrelatedPi (fun _ : Fin 2 => twoBitDist) 0 le_rfl zero_le_one).prob
      fun p => p.1 ∈ A ∧ p.2 ∈ B := by
  simpa only [Real.sqrt_zero, sub_zero, div_one] using
    rhoCorrelatedPi_reverse_small_set_expansion (fun _ : Fin 2 => twoBitDist) le_rfl zero_lt_one
      hε hA hB

private example :
    let P : FinDist ℝ (Bool × Bool) :=
      ⟨fun | (false, false) => 0 | (false, true) => 1 / 2 | (true, _) => 1 / 4,
       fun ⟨a, b⟩ => by cases a <;> cases b <;> norm_num,
       by norm_num [Fintype.sum_prod_type, Fintype.sum_bool]⟩
    (P.map Prod.fst).prob (· = false) = 1 / 2 ∧ (P.map Prod.snd).prob (· = false) = 1 / 4 ∧
      P.prob (fun p => p.1 = false ∧ p.2 = false) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [FinDist.prob, FinDist.map_pmf, sum_filter,
    Fintype.sum_prod_type, Fintype.sum_bool] <;> norm_num

end Cslib.Probability.ReverseHypercontractivity
