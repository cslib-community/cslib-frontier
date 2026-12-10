/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF
import CslibFrontier.Tactic.SuppCases

/-!
# Discrete PMF fiber-product pullback

Constructs the conditional-product coupling `Cslib.Probability.PMF.pmfPullback μ₁ μ₂ f g` of two
discrete probability mass functions `μ₁ : PMF α` and `μ₂ : PMF γ` along maps `f : α → β` and
`g : γ → β`. Whenever the pushforwards `μ₂.map g` and `μ₁.map f` agree, the coupling recovers `μ₁`
and `μ₂` as its marginals and is supported exclusively on matching fibers `f p.1 = g p.2`.

## Main definitions

* `Cslib.Probability.PMF.pmfPullback`: discrete fiber-product coupling obtained by sampling `c`
  from `μ₂` and drawing `a` from `μ₁` conditioned on `f a = g c`.

## Main results

* `Cslib.Probability.PMF.pmfPullback_map_fst`: first marginal equals `μ₁` when
  `μ₂.map g = μ₁.map f`.
* `Cslib.Probability.PMF.pmfPullback_map_snd`: second marginal equals `μ₂`.
* `Cslib.Probability.PMF.pmfPullback_support`: every supported pair lies in
  `μ₁.support × μ₂.support` with `f p.1 = g p.2`.
-/

public section

namespace Cslib.Probability.PMF

open scoped ENNReal

universe u v z

open scoped Classical in
private noncomputable def fiberKernel {α : Type u} {β : Type v} (μ₁ : PMF α) (f : α → β)
    (b : β) : PMF α :=
  if hb : (μ₁.map f) b = 0 then μ₁
  else ⟨fun a => if f a = b then μ₁ a / (μ₁.map f) b else 0,
    CompleteLattice.summable.hasSum_iff.mpr <| by
      have htop : (μ₁.map f) b ≠ ⊤ := PMF.apply_ne_top _ b
      have hdiv : ∀ a, (if f a = b then μ₁ a / (μ₁.map f) b else 0) =
          (if f a = b then μ₁ a else 0) * ((μ₁.map f) b)⁻¹ := fun a => by
        split_ifs
        · exact div_eq_mul_inv _ _
        · simp
      rw [tsum_congr hdiv, ENNReal.tsum_mul_right, ← div_eq_mul_inv]
      have hnum : (∑' a, if f a = b then μ₁ a else 0) = (μ₁.map f) b := by
        simp only [PMF.map_apply, eq_comm]
      rw [hnum, ENNReal.div_self hb htop]⟩

/-- Couple discrete distributions `μ₁ : PMF α` and `μ₂ : PMF γ` by sampling `c ← μ₂` and then
drawing `a` from `μ₁` conditioned on the fiber `f a = g c` (falling back to `μ₁` on zero-mass
fibers). -/
noncomputable def pmfPullback {α : Type u} {β : Type v} {γ : Type z} (μ₁ : PMF α) (μ₂ : PMF γ)
    (f : α → β) (g : γ → β) : PMF (α × γ) :=
  μ₂.bind fun c => (fiberKernel μ₁ f (g c)).map fun a => (a, c)

/-- The first marginal of `pmfPullback` is `μ₁` whenever `μ₂.map g = μ₁.map f`. -/
theorem pmfPullback_map_fst {α : Type u} {β : Type v} {γ : Type z} (μ₁ : PMF α) (μ₂ : PMF γ)
    (f : α → β) (g : γ → β) (h : μ₂.map g = μ₁.map f) :
    (pmfPullback μ₁ μ₂ f g).map Prod.fst = μ₁ := by
  classical
  ext a
  simp only [pmfPullback, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_apply,
    show (fun x : α => x) = id from rfl, PMF.map_id]
  have hterm : ∀ c, μ₂ c * fiberKernel μ₁ f (g c) a =
      (μ₁ a / (μ₁.map f) (f a)) * if f a = g c then μ₂ c else 0 := fun c => by
    by_cases hμ : (μ₁.map f) (g c) = 0
    · have h2 : μ₂ c = 0 := by
        have h0 := h ▸ hμ
        rw [PMF.map_apply] at h0
        simpa using tsum_eq_zero_iff.mp h0 c
      simp [h2]
    · simp only [fiberKernel, hμ, ↓reduceDIte]
      change μ₂ c * (if f a = g c then μ₁ a / (μ₁.map f) (g c) else 0) = _
      split_ifs with hfg
      · rw [hfg]
        ring
      · simp
  calc (∑' c, μ₂ c * fiberKernel μ₁ f (g c) a)
      = ∑' c, (μ₁ a / (μ₁.map f) (f a)) * if f a = g c then μ₂ c else 0 := tsum_congr hterm
    _ = (μ₁ a / (μ₁.map f) (f a)) * ∑' c, if f a = g c then μ₂ c else 0 := ENNReal.tsum_mul_left
    _ = (μ₁ a / (μ₁.map f) (f a)) * (μ₁.map f) (f a) := by rw [← h, PMF.map_apply]
    _ = μ₁ a := by
      by_cases ha : μ₁ a = 0
      · simp [ha]
      · have hpos : (μ₁.map f) (f a) ≠ 0 := by
          rw [← PMF.mem_support_iff, PMF.mem_support_map_iff]
          exact ⟨a, (PMF.mem_support_iff _ _).mpr ha, rfl⟩
        exact ENNReal.div_mul_cancel hpos (PMF.apply_ne_top _ _)

/-- The second marginal of `pmfPullback` is `μ₂`. -/
theorem pmfPullback_map_snd {α : Type u} {β : Type v} {γ : Type z} (μ₁ : PMF α) (μ₂ : PMF γ)
    (f : α → β) (g : γ → β) :
    (pmfPullback μ₁ μ₂ f g).map Prod.snd = μ₂ := by
  simp only [pmfPullback, PMF.map_bind, PMF.map_comp, Function.comp_def]
  change μ₂.bind (fun c => (fiberKernel μ₁ f (g c)).map (Function.const α c)) = μ₂
  simp only [PMF.map_const, PMF.bind_pure]

/-- Every pair in the support of `pmfPullback` lies in `μ₁.support × μ₂.support` with
`f p.1 = g p.2` whenever `μ₂.map g = μ₁.map f`. -/
theorem pmfPullback_support {α : Type u} {β : Type v} {γ : Type z} {μ₁ : PMF α} {μ₂ : PMF γ}
    {f : α → β} {g : γ → β} (h : μ₂.map g = μ₁.map f) {p : α × γ}
    (hp : p ∈ (pmfPullback μ₁ μ₂ f g).support) :
    p.1 ∈ μ₁.support ∧ p.2 ∈ μ₂.support ∧ f p.1 = g p.2 := by
  classical
  supp_cases hp [pmfPullback] with ⟨c, hc, ha⟩
  rcases ha with ⟨a, ha, rfl⟩
  have hgb : (μ₁.map f) (g c) ≠ 0 := by
    rw [← h, ← PMF.mem_support_iff, PMF.mem_support_map_iff]
    exact ⟨c, hc, rfl⟩
  rw [PMF.mem_support_iff] at ha
  simp only [fiberKernel, hgb, ↓reduceDIte] at ha
  change (if f a = g c then μ₁ a / (μ₁.map f) (g c) else 0) ≠ 0 at ha
  split_ifs at ha with hfg
  · exact ⟨(PMF.mem_support_iff _ _).mpr fun h0 => ha (by simp [h0]), hc, hfg⟩
  · exact absurd rfl ha

end Cslib.Probability.PMF
