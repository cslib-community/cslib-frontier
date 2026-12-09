/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted pure simplicial complexes, links, and top-down marginals

Foundational infrastructure for finite pure `d`-uniform abstract simplicial complexes equipped with
full-support top-level probability distributions, induced uniform-subset top-down marginals, links
with conditional probability measures, iterated link heredity, and finite weighted `L²` inner
products.

## Main definitions

* `Cslib.HighDimExpander.PureComplex`: a nonempty finite pure `d`-uniform abstract simplicial
  complex (`faces : Finset (Finset α)`, downward closed, all inclusion-maximal faces have
  cardinality `d`).
* `Cslib.HighDimExpander.PureComplex.link`: the link pure `(d - r)`-uniform complex `X_τ` at a
  face `τ ∈ X.level r`.
* `Cslib.HighDimExpander.WeightedPureComplex`: a `PureComplex` with a full-support probability
  measure `topWeight` on its top-level `d`-faces.
* `Cslib.HighDimExpander.WeightedPureComplex.weight`: induced top-down marginal probability
  measure `μ_r(τ) = C(d, r)⁻¹ ∑_{F ⊇ τ} μ_d(F)`.
* `Cslib.HighDimExpander.WeightedPureComplex.condWeight`: conditional link probability weight
  `μ_{τ, t}(σ) = μ_{r+t}(σ ∪ τ) / (C(r + t, t) * μ_r(τ))`.
* `Cslib.HighDimExpander.WeightedPureComplex.link`: the link `WeightedPureComplex α (d - r)`.
* `Cslib.HighDimExpander.wmean`, `wdot`, `wnormSq`: expectation, inner product, and squared `L²`
  norm on finite weighted sets.

## Main results

* `Cslib.HighDimExpander.WeightedPureComplex.sum_weight_eq_one`: `μ_r` is a full-support
  probability distribution on `X.level r`.
* `Cslib.HighDimExpander.WeightedPureComplex.sum_weight_superset`: for `r ≤ m ≤ d` and
  `τ ∈ X.level r`, `∑_{s ∈ X(m), τ ⊆ s} μ_m(s) = C(m, r) * μ_r(τ)`.
* `Cslib.HighDimExpander.WeightedPureComplex.link_weight_eq`: exact consistency between the
  top-down marginals of `W.link r τ hτ` and `W.condWeight r τ`.
* `Cslib.HighDimExpander.WeightedPureComplex.condWeight_symm`: symmetry of disjoint face pairs
  `μ_r(τ) * μ_{τ, t}(σ) = μ_t(σ) * μ_{σ, r}(τ)`.
* `Cslib.HighDimExpander.WeightedPureComplex.sum_chain_rule`: general chain rule integrating over
  `(τ, σ)` with `|τ| = r`, `|σ| = t` against `μ_{r+t}(τ ∪ σ)`.
* `Cslib.HighDimExpander.WeightedPureComplex.link_condWeight_eq`: iterated link measure heredity.
* `Cslib.HighDimExpander.sq_wdot_le`, `abs_wdot_le_sqrt`: Cauchy–Schwarz on weighted `Finset`s.
-/

@[expose] public section

namespace Cslib.HighDimExpander

open Finset
open scoped BigOperators

section BinomialHelpers

/-- Number of `m`-subsets of a `d`-element set `F` containing a fixed `r`-subset `τ`. -/
theorem card_powersetCard_filter_subset {α : Type*} [DecidableEq α] {F τ : Finset α}
    {m : ℕ} (hτF : τ ⊆ F) (hτm : τ.card ≤ m) :
    ((F.powersetCard m).filter (fun s => τ ⊆ s)).card = (F.card - τ.card).choose (m - τ.card) := by
  have hbij : ((F.powersetCard m).filter (fun s => τ ⊆ s)).card =
      ((F \ τ).powersetCard (m - τ.card)).card := by
    refine Finset.card_bij (fun s _ => s \ τ) ?_ ?_ ?_
    · intro s hs
      simp only [mem_filter, mem_powersetCard] at hs ⊢
      refine ⟨sdiff_subset_sdiff hs.1.1 Subset.rfl, ?_⟩
      rw [card_sdiff_of_subset hs.2, hs.1.2]
    · intro s₁ hs₁ s₂ hs₂ heq
      simp only [mem_filter] at hs₁ hs₂
      have h1 := union_sdiff_of_subset hs₁.2
      have h2 := union_sdiff_of_subset hs₂.2
      rw [← h1, ← h2, heq]
    · intro ρ hρ
      simp only [mem_powersetCard] at hρ
      have hdisj : Disjoint τ ρ := (subset_sdiff.mp hρ.1).2.symm
      refine ⟨τ ∪ ρ, ?_, ?_⟩
      · simp only [mem_filter, mem_powersetCard]
        refine ⟨⟨union_subset hτF (hρ.1.trans sdiff_subset), ?_⟩, subset_union_left⟩
        rw [card_union_of_disjoint hdisj, hρ.2, Nat.add_sub_cancel' hτm]
      · exact union_sdiff_cancel_left hdisj
  rw [hbij, card_powersetCard, card_sdiff_of_subset hτF]

/-- Binomial identity `C(d, m) * C(m, r) = C(d, r) * C(d - r, m - r)` in `ℝ`. -/
theorem choose_mul_choose_real {d m r : ℕ} (hrm : r ≤ m) (hmd : m ≤ d) :
    (d.choose m : ℝ) * (m.choose r : ℝ) = (d.choose r : ℝ) * ((d - r).choose (m - r) : ℝ) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial hmd
  have h2 := Nat.choose_mul_factorial_mul_factorial hrm
  have h3 := Nat.choose_mul_factorial_mul_factorial (hrm.trans hmd)
  have h4 := Nat.choose_mul_factorial_mul_factorial (by omega : m - r ≤ d - r)
  have hsub : d - r - (m - r) = d - m := by omega
  rw [hsub] at h4
  have hl : d.choose m * m.choose r *
      (r.factorial * (m - r).factorial * (d - m).factorial) = d.factorial := by
    calc d.choose m * m.choose r * (r.factorial * (m - r).factorial * (d - m).factorial)
        = d.choose m * (m.choose r * r.factorial * (m - r).factorial) * (d - m).factorial := by
          ring
      _ = d.choose m * m.factorial * (d - m).factorial := by rw [h2]
      _ = d.factorial := h1
  have hr : d.choose r * (d - r).choose (m - r) *
      (r.factorial * (m - r).factorial * (d - m).factorial) = d.factorial := by
    calc d.choose r * (d - r).choose (m - r) *
          (r.factorial * (m - r).factorial * (d - m).factorial)
        = d.choose r * r.factorial *
          ((d - r).choose (m - r) * (m - r).factorial * (d - m).factorial) := by ring
      _ = d.choose r * r.factorial * (d - r).factorial := by rw [h4]
      _ = d.factorial := h3
  have hpos : 0 < r.factorial * (m - r).factorial * (d - m).factorial :=
    Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos r) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  exact_mod_cast Nat.eq_of_mul_eq_mul_right hpos (hl.trans hr.symm)

/-- Split binomial identity `C(d, r) * C(d - r, t) = C(d, r + t) * C(r + t, t)` in `ℝ`. -/
theorem choose_split_real {d r t : ℕ} (hrt : r + t ≤ d) :
    (d.choose r : ℝ) * ((d - r).choose t : ℝ) =
      (d.choose (r + t) : ℝ) * ((r + t).choose t : ℝ) := by
  have h1 := choose_mul_choose_real (Nat.le_add_right r t) hrt
  rw [Nat.add_sub_cancel_left] at h1
  have hsym : (r + t).choose r = (r + t).choose t := by
    rw [← Nat.choose_symm (Nat.le_add_left t r), Nat.add_sub_cancel_right]
  rw [hsym] at h1
  exact h1.symm

/-- Triple binomial identity `C(r+t+u, t+u) * C(t+u, u) = C(r+t+u, u) * C(r+t, t)`. -/
theorem choose_triple_real (r t u : ℕ) :
    ((r + t + u).choose (t + u) : ℝ) * ((t + u).choose u : ℝ) =
      ((r + t + u).choose u : ℝ) * ((r + t).choose t : ℝ) := by
  have h1 := choose_mul_choose_real (by omega : u ≤ t + u) (by omega : t + u ≤ r + t + u)
  rw [show r + t + u - u = r + t by omega, show t + u - u = t by omega] at h1
  exact h1

end BinomialHelpers

section WeightedL2

variable {β : Type*}

/-- Weighted expectation (or sum against `μ`) of `f` over a finite set `S`. -/
def wmean (S : Finset β) (μ f : β → ℝ) : ℝ :=
  ∑ x ∈ S, μ x * f x

/-- Weighted inner product of `f` and `g` over `(S, μ)`. -/
def wdot (S : Finset β) (μ f g : β → ℝ) : ℝ :=
  ∑ x ∈ S, μ x * (f x * g x)

/-- Weighted squared `L²` norm of `f` over `(S, μ)`. -/
def wnormSq (S : Finset β) (μ f : β → ℝ) : ℝ :=
  ∑ x ∈ S, μ x * f x ^ 2

/-- Symmetry of the weighted inner product. -/
theorem wdot_comm (S : Finset β) (μ f g : β → ℝ) : wdot S μ f g = wdot S μ g f := by
  refine sum_congr rfl fun x _ => by ring

/-- Weighted squared norm equals self inner product. -/
theorem wdot_self (S : Finset β) (μ f : β → ℝ) : wdot S μ f f = wnormSq S μ f := by
  refine sum_congr rfl fun x _ => by ring

/-- Weighted inner product with constant `1` is the mean. -/
theorem wdot_one_left (S : Finset β) (μ f : β → ℝ) : wdot S μ (fun _ => 1) f = wmean S μ f := by
  refine sum_congr rfl fun x _ => by ring

/-- Linearity of `wmean` in the constant scaling. -/
theorem wmean_const (S : Finset β) (μ : β → ℝ) (hsum : ∑ x ∈ S, μ x = 1) (c : ℝ) :
    wmean S μ (fun _ => c) = c := by
  unfold wmean
  rw [← sum_mul, hsum, one_mul]

/-- Nonnegativity of `wnormSq` when weights are nonnegative. -/
theorem wnormSq_nonneg {S : Finset β} {μ : β → ℝ} (hμ : ∀ x ∈ S, 0 ≤ μ x) (f : β → ℝ) :
    0 ≤ wnormSq S μ f :=
  sum_nonneg fun x hx => mul_nonneg (hμ x hx) (sq_nonneg _)

/-- Cauchy–Schwarz for weighted inner product in squared form. -/
theorem sq_wdot_le {S : Finset β} {μ : β → ℝ} (hμ : ∀ x ∈ S, 0 ≤ μ x) (f g : β → ℝ) :
    wdot S μ f g ^ 2 ≤ wnormSq S μ f * wnormSq S μ g := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun x => Real.sqrt (μ x) * f x) (fun x => Real.sqrt (μ x) * g x)
  have h1 : ∑ x ∈ S, (Real.sqrt (μ x) * f x) * (Real.sqrt (μ x) * g x) = wdot S μ f g := by
    refine sum_congr rfl fun x hx => ?_
    have hsq : Real.sqrt (μ x) * Real.sqrt (μ x) = μ x := Real.mul_self_sqrt (hμ x hx)
    calc (Real.sqrt (μ x) * f x) * (Real.sqrt (μ x) * g x)
        = (Real.sqrt (μ x) * Real.sqrt (μ x)) * (f x * g x) := by ring
      _ = μ x * (f x * g x) := by rw [hsq]
  have h2 : ∑ x ∈ S, (Real.sqrt (μ x) * f x) ^ 2 = wnormSq S μ f := by
    refine sum_congr rfl fun x hx => ?_
    rw [mul_pow, Real.sq_sqrt (hμ x hx)]
  have h3 : ∑ x ∈ S, (Real.sqrt (μ x) * g x) ^ 2 = wnormSq S μ g := by
    refine sum_congr rfl fun x hx => ?_
    rw [mul_pow, Real.sq_sqrt (hμ x hx)]
  rw [h1, h2, h3] at hcs
  exact hcs

/-- Cauchy–Schwarz inequality in square-root form: `|⟨f, g⟩| ≤ √‖f‖² * √‖g‖²`. -/
theorem abs_wdot_le_sqrt {S : Finset β} {μ : β → ℝ} (hμ : ∀ x ∈ S, 0 ≤ μ x) (f g : β → ℝ) :
    |wdot S μ f g| ≤ Real.sqrt (wnormSq S μ f) * Real.sqrt (wnormSq S μ g) := by
  have h := sq_wdot_le hμ f g
  have hf := wnormSq_nonneg hμ f
  have hg := wnormSq_nonneg hμ g
  rw [← Real.sqrt_mul hf]
  exact Real.abs_le_sqrt h

/-- Orthogonal decomposition of a real function against the constant function `1`. -/
theorem wnormSq_sub_wmean {S : Finset β} {μ : β → ℝ} (hsum : ∑ x ∈ S, μ x = 1) (f : β → ℝ) :
    wnormSq S μ (fun x => f x - wmean S μ f) = wnormSq S μ f - wmean S μ f ^ 2 := by
  set c := wmean S μ f
  unfold wnormSq
  calc ∑ x ∈ S, μ x * (f x - c) ^ 2
      = ∑ x ∈ S, (μ x * f x ^ 2 - 2 * c * (μ x * f x) + c ^ 2 * μ x) := by
          refine sum_congr rfl fun x _ => by ring
    _ = (∑ x ∈ S, μ x * f x ^ 2) - 2 * c * (∑ x ∈ S, μ x * f x) + c ^ 2 * (∑ x ∈ S, μ x) := by
          simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
    _ = (∑ x ∈ S, μ x * f x ^ 2) - 2 * c * c + c ^ 2 * 1 := by rw [hsum]; rfl
    _ = (∑ x ∈ S, μ x * f x ^ 2) - c ^ 2 := by ring

/-- Centered mean vanishes under a probability measure. -/
theorem wmean_sub_wmean {S : Finset β} {μ : β → ℝ} (hsum : ∑ x ∈ S, μ x = 1) (f : β → ℝ) :
    wmean S μ (fun x => f x - wmean S μ f) = 0 := by
  unfold wmean
  calc ∑ x ∈ S, μ x * (f x - ∑ y ∈ S, μ y * f y)
      = (∑ x ∈ S, μ x * f x) - (∑ x ∈ S, μ x) * (∑ y ∈ S, μ y * f y) := by
          simp only [mul_sub, sum_sub_distrib, sum_mul]
    _ = 0 := by rw [hsum, one_mul, sub_self]

/-- Jensen's inequality: `(𝔼 f)² ≤ 𝔼[f²]` for a probability weight `μ`. -/
theorem sq_wmean_le_wnormSq {S : Finset β} {μ : β → ℝ} (hμ : ∀ x ∈ S, 0 ≤ μ x)
    (hsum : ∑ x ∈ S, μ x = 1) (f : β → ℝ) :
    wmean S μ f ^ 2 ≤ wnormSq S μ f := by
  have h := wnormSq_nonneg hμ (fun x => f x - wmean S μ f)
  rw [wnormSq_sub_wmean hsum f] at h
  linarith

/-- Pythagorean identity for `c • 1 + f⊥` when `𝔼[f⊥] = 0`. -/
theorem wnormSq_add_const {S : Finset β} {μ : β → ℝ} (hsum : ∑ x ∈ S, μ x = 1)
    {f : β → ℝ} (hf : wmean S μ f = 0) (c : ℝ) :
    wnormSq S μ (fun x => c + f x) = c ^ 2 + wnormSq S μ f := by
  unfold wnormSq
  calc ∑ x ∈ S, μ x * (c + f x) ^ 2
      = ∑ x ∈ S, (c ^ 2 * μ x + 2 * c * (μ x * f x) + μ x * f x ^ 2) := by
          refine sum_congr rfl fun x _ => by ring
    _ = c ^ 2 * (∑ x ∈ S, μ x) + 2 * c * (∑ x ∈ S, μ x * f x) + ∑ x ∈ S, μ x * f x ^ 2 := by
          simp only [sum_add_distrib, ← mul_sum]
    _ = c ^ 2 + ∑ x ∈ S, μ x * f x ^ 2 := by rw [hsum, show ∑ x ∈ S, μ x * f x = 0 from hf]; ring

/-- Indicator squared norm equals probability of the event `A ⊆ S`. -/
theorem wnormSq_indicator_sub_mean {S A : Finset β} [DecidableEq β] {μ : β → ℝ}
    (hAS : A ⊆ S) (hsum : ∑ x ∈ S, μ x = 1) :
    wnormSq S μ (fun x => (if x ∈ A then (1 : ℝ) else 0) - ∑ y ∈ A, μ y) =
      (∑ y ∈ A, μ y) * (1 - ∑ y ∈ A, μ y) := by
  have hm : wmean S μ (fun x => if x ∈ A then (1 : ℝ) else 0) = ∑ y ∈ A, μ y := by
    unfold wmean
    simp only [mul_ite, mul_one, mul_zero, sum_ite_mem, inter_eq_right.mpr hAS]
  have hns : wnormSq S μ (fun x => if x ∈ A then (1 : ℝ) else 0) = ∑ y ∈ A, μ y := by
    unfold wnormSq
    have : ∀ x ∈ S, μ x * (if x ∈ A then (1 : ℝ) else 0) ^ 2 = if x ∈ A then μ x else 0 := by
      intro x _; split_ifs <;> simp
    rw [sum_congr rfl this, sum_ite_mem, inter_eq_right.mpr hAS]
  rw [← hm, wnormSq_sub_wmean hsum, hns, hm]
  ring

/-- Abstract two-space expander mixing lemma for any bilinear Markov operator preserving `1`
and `1` on the adjoint. -/
theorem expander_mixing_abstract {α₁ α₂ : Type*} [DecidableEq α₁] [DecidableEq α₂]
    {S₁ : Finset α₁} {S₂ : Finset α₂} {μ₁ : α₁ → ℝ} {μ₂ : α₂ → ℝ}
    (hs₁ : ∑ x ∈ S₁, μ₁ x = 1) (hs₂ : ∑ y ∈ S₂, μ₂ y = 1)
    (T : (α₂ → ℝ) → (α₁ → ℝ))
    (hT_sub : ∀ f g x, x ∈ S₁ → T (fun y => f y - g y) x = T f x - T g x)
    (hT_const : ∀ c x, x ∈ S₁ → T (fun _ => c) x = c)
    (hT_mean : ∀ f, wmean S₁ μ₁ (T f) = wmean S₂ μ₂ f)
    {σ : ℝ} (hσ : ∀ g f, wmean S₁ μ₁ g = 0 → wmean S₂ μ₂ f = 0 →
      |wdot S₁ μ₁ g (T f)| ≤ σ * Real.sqrt (wnormSq S₁ μ₁ g) * Real.sqrt (wnormSq S₂ μ₂ f))
    {A : Finset α₁} {B : Finset α₂} (hA : A ⊆ S₁) (hB : B ⊆ S₂) :
    |wdot S₁ μ₁ (fun x => if x ∈ A then 1 else 0) (T (fun y => if y ∈ B then 1 else 0)) -
      (∑ x ∈ A, μ₁ x) * (∑ y ∈ B, μ₂ y)| ≤
      σ * Real.sqrt ((∑ x ∈ A, μ₁ x) * (1 - ∑ x ∈ A, μ₁ x)) *
        Real.sqrt ((∑ y ∈ B, μ₂ y) * (1 - ∑ y ∈ B, μ₂ y)) := by
  set p := ∑ x ∈ A, μ₁ x
  set q := ∑ y ∈ B, μ₂ y
  set fA : α₁ → ℝ := fun x => if x ∈ A then 1 else 0
  set fB : α₂ → ℝ := fun y => if y ∈ B then 1 else 0
  set g : α₁ → ℝ := fun x => fA x - p
  set h : α₂ → ℝ := fun y => fB y - q
  have hmA : wmean S₁ μ₁ fA = p := by
    unfold wmean
    have : ∀ x ∈ S₁, μ₁ x * fA x = if x ∈ A then μ₁ x else 0 := fun x _ => by
      dsimp only [fA]; split_ifs <;> simp
    rw [sum_congr rfl this, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hA]
  have hmB : wmean S₂ μ₂ fB = q := by
    unfold wmean
    have : ∀ y ∈ S₂, μ₂ y * fB y = if y ∈ B then μ₂ y else 0 := fun y _ => by
      dsimp only [fB]; split_ifs <;> simp
    rw [sum_congr rfl this, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hB]
  have hmg : wmean S₁ μ₁ g = 0 := by
    have := wmean_sub_wmean hs₁ fA
    rwa [hmA] at this
  have hmh : wmean S₂ μ₂ h = 0 := by
    have := wmean_sub_wmean hs₂ fB
    rwa [hmB] at this
  have hdiff : wdot S₁ μ₁ fA (T fB) - p * q = wdot S₁ μ₁ g (T h) := by
    have hTh : ∀ x ∈ S₁, T h x = T fB x - q := fun x hx => by
      rw [show h = fun y => fB y - q from rfl, hT_sub fB (fun _ => q) x hx, hT_const q x hx]
    have hdot1 : wdot S₁ μ₁ g (T h) = ∑ x ∈ S₁, μ₁ x * ((fA x - p) * (T fB x - q)) :=
      sum_congr rfl fun x hx => by rw [hTh x hx]
    rw [hdot1]
    have hsumT : ∑ x ∈ S₁, μ₁ x * T fB x = q := by
      have := hT_mean fB; rw [hmB] at this; exact this
    have hsumA : ∑ x ∈ S₁, μ₁ x * fA x = p := hmA
    calc wdot S₁ μ₁ fA (T fB) - p * q
        = (∑ x ∈ S₁, μ₁ x * (fA x * T fB x)) - q * p - p * q + p * q * 1 := by unfold wdot; ring
      _ = (∑ x ∈ S₁, μ₁ x * (fA x * T fB x)) - q * (∑ x ∈ S₁, μ₁ x * fA x) -
            p * (∑ x ∈ S₁, μ₁ x * T fB x) + p * q * (∑ x ∈ S₁, μ₁ x) := by
          rw [hsumA, hsumT, hs₁]
      _ = ∑ x ∈ S₁, μ₁ x * ((fA x - p) * (T fB x - q)) := by
          simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
          refine sum_congr rfl fun x _ => by ring
  rw [hdiff]
  have hb := hσ g h hmg hmh
  rwa [show wnormSq S₁ μ₁ g = p * (1 - p) from wnormSq_indicator_sub_mean hA hs₁,
    show wnormSq S₂ μ₂ h = q * (1 - q) from wnormSq_indicator_sub_mean hB hs₂] at hb

end WeightedL2

/-- A nonempty finite pure `d`-uniform abstract simplicial complex on finite vertex type `α`
(represented by its `Finset` of faces of all cardinalities `0 ≤ |s| ≤ d`). -/
structure PureComplex (α : Type*) [DecidableEq α] (d : ℕ) where
  /-- The finite family of all faces of the complex. -/
  faces : Finset (Finset α)
  /-- Downward closure under set inclusion. -/
  down_closed : ∀ {s t : Finset α}, s ∈ faces → t ⊆ s → t ∈ faces
  /-- There is at least one top-level `d`-element face. -/
  nonempty_top : (faces.filter (fun s => s.card = d)).Nonempty
  /-- Purity: every face is contained in some top-level `d`-element face. -/
  pure : ∀ {s : Finset α}, s ∈ faces → ∃ F ∈ faces, F.card = d ∧ s ⊆ F

namespace PureComplex

variable {α : Type*} [DecidableEq α] {d : ℕ}

/-- The `r`-element faces `X(r)` of a pure simplicial complex `X`. -/
def level (X : PureComplex α d) (r : ℕ) : Finset (Finset α) :=
  X.faces.filter (fun s => s.card = r)

/-- Membership criterion for `X.level r`. -/
theorem mem_level {X : PureComplex α d} {r : ℕ} {s : Finset α} :
    s ∈ X.level r ↔ s ∈ X.faces ∧ s.card = r :=
  mem_filter

/-- Every face of a pure `d`-uniform complex has cardinality at most `d`. -/
theorem card_le_dim (X : PureComplex α d) {s : Finset α} (hs : s ∈ X.faces) : s.card ≤ d := by
  obtain ⟨F, _, hFd, hsF⟩ := X.pure hs
  exact (card_le_card hsF).trans_eq hFd

/-- The empty set belongs to `X.faces`. -/
theorem empty_mem (X : PureComplex α d) : ∅ ∈ X.faces := by
  obtain ⟨F, hF⟩ := X.nonempty_top
  exact X.down_closed (mem_filter.mp hF).1 (empty_subset F)

/-- Every level `0 ≤ r ≤ d` of a pure `d`-uniform complex is nonempty. -/
theorem level_nonempty (X : PureComplex α d) {r : ℕ} (hr : r ≤ d) : (X.level r).Nonempty := by
  obtain ⟨F, hF⟩ := X.nonempty_top
  obtain ⟨hFf, hFc⟩ := mem_filter.mp hF
  obtain ⟨s, hsF, hsc⟩ := exists_subset_card_eq (hFc.symm ▸ hr)
  exact ⟨s, mem_filter.mpr ⟨X.down_closed hFf hsF, hsc⟩⟩

/-- Every `r`-subset of a face `s ∈ X.faces` lies in `X.level r`. -/
theorem subset_mem_level (X : PureComplex α d) {s t : Finset α} (hs : s ∈ X.faces) (hts : t ⊆ s) :
    t ∈ X.level t.card :=
  mem_filter.mpr ⟨X.down_closed hs hts, rfl⟩

/-- The set of vertices of `X` (all `v` with `{v} ∈ X.faces`). -/
def verts (X : PureComplex α d) : Finset α :=
  (X.level 1).biUnion id

/-- A vertex `v` belongs to `X.verts` iff `{v} ∈ X.faces`. -/
theorem mem_verts_iff (X : PureComplex α d) {v : α} : v ∈ X.verts ↔ ({v} : Finset α) ∈ X.faces := by
  simp only [verts, mem_biUnion, id_eq, level, mem_filter]
  constructor
  · rintro ⟨s, ⟨hs, hsc⟩, hvs⟩
    obtain ⟨w, rfl⟩ := card_eq_one.mp hsc
    rw [mem_singleton.mp hvs]
    exact hs
  · intro hv
    exact ⟨{v}, ⟨hv, card_singleton v⟩, mem_singleton_self v⟩

/-- Vertices of `X` are nonempty whenever `1 ≤ d`. -/
theorem verts_nonempty (X : PureComplex α d) (hd : 1 ≤ d) : X.verts.Nonempty := by
  obtain ⟨s, hs⟩ := X.level_nonempty hd
  obtain ⟨v, rfl⟩ := card_eq_one.mp (mem_level.mp hs).2
  exact ⟨v, (X.mem_verts_iff).mpr (mem_level.mp hs).1⟩

/-- The finite family of faces of the link `X_τ` at an arbitrary `τ : Finset α`. -/
def linkFaces (X : PureComplex α d) (τ : Finset α) : Finset (Finset α) :=
  X.faces.filter (fun σ => Disjoint σ τ ∧ σ ∪ τ ∈ X.faces)

/-- The `t`-element faces `X_τ(t)` of the link at `τ`. -/
def linkLevel (X : PureComplex α d) (τ : Finset α) (t : ℕ) : Finset (Finset α) :=
  (X.linkFaces τ).filter (fun σ => σ.card = t)

/-- Membership characterization for `X.linkLevel τ t`. -/
theorem mem_linkLevel {X : PureComplex α d} {τ σ : Finset α} {t : ℕ} :
    σ ∈ X.linkLevel τ t ↔ σ ∈ X.faces ∧ Disjoint σ τ ∧ σ ∪ τ ∈ X.faces ∧ σ.card = t := by
  simp only [linkLevel, linkFaces, mem_filter]
  tauto

/-- Symmetry of link membership: `σ ∈ X_τ(t) ↔ τ ∈ X_σ(r)` when `|τ| = r` and `|σ| = t`. -/
theorem mem_linkLevel_comm {X : PureComplex α d} {r t : ℕ} {τ σ : Finset α}
    (hτ : τ ∈ X.level r) (hσ : σ ∈ X.level t) :
    σ ∈ X.linkLevel τ t ↔ τ ∈ X.linkLevel σ r := by
  rw [mem_linkLevel, mem_linkLevel]
  simp only [mem_level] at hτ hσ
  rw [disjoint_comm, union_comm σ τ]
  tauto

/-- Every face in `X.linkLevel τ t` lies in `X.level t`. -/
theorem linkLevel_subset_level (X : PureComplex α d) (τ : Finset α) (t : ℕ) :
    X.linkLevel τ t ⊆ X.level t := by
  intro σ hσ
  rw [mem_linkLevel] at hσ
  exact mem_level.mpr ⟨hσ.1, hσ.2.2.2⟩

/-- The link at `∅` coincides with `X`. -/
theorem linkFaces_empty (X : PureComplex α d) : X.linkFaces ∅ = X.faces := by
  ext σ
  simp only [linkFaces, mem_filter, disjoint_empty_right, union_empty, true_and, and_self]

/-- The level `t` of the link at `∅` equals `X.level t`. -/
theorem linkLevel_empty (X : PureComplex α d) (t : ℕ) : X.linkLevel ∅ t = X.level t := by
  simp only [linkLevel, linkFaces_empty, level]

/-- The link `PureComplex` at a face `τ ∈ X.level r`. -/
def link (X : PureComplex α d) (r : ℕ) (τ : Finset α) (hτ : τ ∈ X.level r) :
    PureComplex α (d - r) where
  faces := X.linkFaces τ
  down_closed := by
    intro σ σ' hσ hσ'
    simp only [linkFaces, mem_filter] at hσ ⊢
    exact ⟨X.down_closed hσ.1 hσ', hσ.2.1.mono_left hσ',
      X.down_closed hσ.2.2 (union_subset_union_left hσ')⟩
  nonempty_top := by
    obtain ⟨F, hFf, hFc, hτF⟩ := X.pure (mem_level.mp hτ).1
    refine ⟨F \ τ, mem_filter.mpr ⟨mem_filter.mpr ⟨X.down_closed hFf sdiff_subset, ?_, ?_⟩, ?_⟩⟩
    · exact disjoint_sdiff_self_left
    · rwa [sdiff_union_of_subset hτF]
    · rw [card_sdiff_of_subset hτF, hFc, (mem_level.mp hτ).2]
  pure := by
    intro σ hσ
    simp only [linkFaces, mem_filter] at hσ
    obtain ⟨F, hFf, hFc, hστF⟩ := X.pure hσ.2.2
    have hτF : τ ⊆ F := subset_union_right.trans hστF
    have hσF : σ ⊆ F := subset_union_left.trans hστF
    refine ⟨F \ τ, mem_filter.mpr ⟨X.down_closed hFf sdiff_subset, disjoint_sdiff_self_left, ?_⟩,
      ?_, ?_⟩
    · rwa [sdiff_union_of_subset hτF]
    · rw [card_sdiff_of_subset hτF, hFc, (mem_level.mp hτ).2]
    · exact subset_sdiff.mpr ⟨hσF, hσ.2.1⟩

/-- The `t`-level of `X.link r τ hτ` is `X.linkLevel τ t`. -/
theorem link_level_eq (X : PureComplex α d) {r : ℕ} {τ : Finset α} (hτ : τ ∈ X.level r) (t : ℕ) :
    (X.link r τ hτ).level t = X.linkLevel τ t := rfl

/-- Iterated link faces coincide with the link at `τ ∪ η`. -/
theorem link_linkFaces_eq (X : PureComplex α d) {r : ℕ} {τ η : Finset α}
    (hτ : τ ∈ X.level r) (hη : η ∈ X.linkFaces τ) :
    (X.link r τ hτ).linkFaces η = X.linkFaces (τ ∪ η) := by
  simp only [linkFaces, mem_filter] at hη
  ext σ
  simp only [link, linkFaces, mem_filter]
  constructor
  · rintro ⟨⟨hσX, hστ, _⟩, hση, hσυη⟩
    refine ⟨hσX, Finset.disjoint_union_right.mpr ⟨hστ, hση⟩, ?_⟩
    simpa only [union_assoc, union_comm τ η] using hσυη.2.2
  · rintro ⟨hσX, hστυ, hσυτυ⟩
    have hστ : Disjoint σ τ := hστυ.mono_right subset_union_left
    have hση : Disjoint σ η := hστυ.mono_right subset_union_right
    have hre : (σ ∪ η) ∪ τ = σ ∪ (τ ∪ η) := by
      ext x; simp only [mem_union]; tauto
    refine ⟨⟨hσX, hστ, X.down_closed hσυτυ (by
      rw [← hre]
      exact union_subset_union_left subset_union_left)⟩, hση, ?_⟩
    refine ⟨X.down_closed hσυτυ (by rw [← hre]; exact subset_union_left), ?_, ?_⟩
    · exact Finset.disjoint_union_left.mpr ⟨hστ, hη.2.1⟩
    · rwa [hre]

/-- Iterated link level equals single-step link level at `τ ∪ η`. -/
theorem link_linkLevel_eq (X : PureComplex α d) {r : ℕ} {τ η : Finset α}
    (hτ : τ ∈ X.level r) (hη : η ∈ X.linkFaces τ) (u : ℕ) :
    (X.link r τ hτ).linkLevel η u = X.linkLevel (τ ∪ η) u := by
  simp only [linkLevel, link_linkFaces_eq X hτ hη]

/-- Joining a face `τ ∈ X.level r` with `η ∈ X.linkLevel τ t` lies in `X.level (r + t)`. -/
theorem union_mem_level_of_mem_linkLevel (X : PureComplex α d) {r t : ℕ} {τ η : Finset α}
    (hτ : τ ∈ X.level r) (hη : η ∈ X.linkLevel τ t) :
    τ ∪ η ∈ X.level (r + t) := by
  have hηm := PureComplex.mem_linkLevel.mp hη
  exact PureComplex.mem_level.mpr
    ⟨by rw [union_comm]; exact hηm.2.2.1,
      by rw [card_union_of_disjoint hηm.2.1.symm, (PureComplex.mem_level.mp hτ).2, hηm.2.2.2]⟩

/-- Filtering `X.level r` by subsets of a face `s ∈ X.level m` yields `s.powersetCard r`. -/
theorem level_filter_subset_eq_powersetCard (X : PureComplex α d) {r m : ℕ} {s : Finset α}
    (hs : s ∈ X.level m) :
    (X.level r).filter (fun τ => τ ⊆ s) = s.powersetCard r := by
  ext τ; simp only [mem_filter, PureComplex.mem_level, mem_powersetCard]
  exact ⟨fun ⟨⟨_, hc⟩, hτs⟩ => ⟨hτs, hc⟩,
    fun ⟨hτs, hc⟩ => ⟨⟨X.down_closed (PureComplex.mem_level.mp hs).1 hτs, hc⟩, hτs⟩⟩

/-- The complete `d`-skeleton on a finite set `s` with `d ≤ s.card`. -/
def complete (s : Finset α) (d : ℕ) (hd : d ≤ s.card) : PureComplex α d where
  faces := s.powerset.filter (fun t => t.card ≤ d)
  down_closed := by
    intro a b ha hba
    simp only [mem_filter, mem_powerset] at ha ⊢
    exact ⟨hba.trans ha.1, (card_le_card hba).trans ha.2⟩
  nonempty_top := by
    obtain ⟨F, hFs, hFc⟩ := exists_subset_card_eq hd
    exact ⟨F, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr hFs, hFc.le⟩, hFc⟩⟩
  pure := by
    intro t ht
    simp only [mem_filter, mem_powerset] at ht
    have hrem : d - t.card ≤ (s \ t).card := by
      rw [card_sdiff_of_subset ht.1]; omega
    obtain ⟨ρ, hρs, hρc⟩ := exists_subset_card_eq hrem
    have hdisj : Disjoint t ρ := (subset_sdiff.mp hρs).2.symm
    refine ⟨t ∪ ρ, mem_filter.mpr ⟨mem_powerset.mpr
      (union_subset ht.1 (hρs.trans sdiff_subset)), ?_⟩, ?_, subset_union_left⟩
    · rw [card_union_of_disjoint hdisj, hρc]; omega
    · rw [card_union_of_disjoint hdisj, hρc]; omega

/-- Level faces of `PureComplex.complete s d hd` are precisely `s.powersetCard r`. -/
theorem complete_level (s : Finset α) {d r : ℕ} (hd : d ≤ s.card) (hr : r ≤ d) :
    (PureComplex.complete s d hd).level r = s.powersetCard r := by
  ext t
  simp only [level, complete, mem_filter, mem_powerset, mem_powersetCard]
  constructor
  · rintro ⟨⟨ht, _⟩, hc⟩; exact ⟨ht, hc⟩
  · rintro ⟨ht, hc⟩; exact ⟨⟨ht, hc.symm ▸ hr⟩, hc⟩

end PureComplex

/-- A finite pure `d`-uniform simplicial complex equipped with a full-support probability measure
on its top-level `d`-faces. -/
structure WeightedPureComplex (α : Type*) [DecidableEq α] (d : ℕ) where
  /-- Underlying pure `d`-uniform simplicial complex. -/
  complex : PureComplex α d
  /-- Full-support probability measure `μ_d` on `complex.level d`. -/
  topWeight : Finset α → ℝ
  /-- Strict positivity on top-level `d`-faces. -/
  topWeight_pos : ∀ {F}, F ∈ complex.level d → 0 < topWeight F
  /-- Zero outside `complex.level d`. -/
  topWeight_zero : ∀ {F}, F ∉ complex.level d → topWeight F = 0
  /-- Normalization to a probability distribution on `complex.level d`. -/
  sum_topWeight : ∑ F ∈ complex.level d, topWeight F = 1

namespace WeightedPureComplex

variable {α : Type*} [DecidableEq α] {d : ℕ}

/-- Uniform distribution on the top-level `d`-faces of a pure complex `X`. -/
noncomputable def uniform (X : PureComplex α d) : WeightedPureComplex α d where
  complex := X
  topWeight F := if F ∈ X.level d then ((X.level d).card : ℝ)⁻¹ else 0
  topWeight_pos hF := by
    simp only [hF, ↓reduceIte]
    exact inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr X.nonempty_top))
  topWeight_zero hF := by simp only [hF, ↓reduceIte]
  sum_topWeight := by
    have hpos : ((X.level d).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr X.nonempty_top).ne'
    calc ∑ F ∈ X.level d, (if F ∈ X.level d then ((X.level d).card : ℝ)⁻¹ else 0)
        = ∑ _F ∈ X.level d, ((X.level d).card : ℝ)⁻¹ :=
          sum_congr rfl fun F hF => by simp only [hF, ↓reduceIte]
      _ = ((X.level d).card : ℝ) * ((X.level d).card : ℝ)⁻¹ := by
          rw [sum_const, nsmul_eq_mul]
      _ = 1 := mul_inv_cancel₀ hpos

/-- Nonnegativity of `topWeight` everywhere. -/
theorem topWeight_nonneg (W : WeightedPureComplex α d) (F : Finset α) : 0 ≤ W.topWeight F := by
  by_cases hF : F ∈ W.complex.level d
  · exact (W.topWeight_pos hF).le
  · rw [W.topWeight_zero hF]

/-- Induced top-down marginal probability measure `μ_r` on `X.level r`. -/
noncomputable def weight (W : WeightedPureComplex α d) (r : ℕ) (τ : Finset α) : ℝ :=
  if τ ∈ W.complex.level r then
    (d.choose r : ℝ)⁻¹ * ∑ F ∈ (W.complex.level d).filter (fun F => τ ⊆ F), W.topWeight F
  else 0

/-- Simplification of `W.weight r τ` for `τ ∈ X.level r`. -/
theorem weight_of_mem (W : WeightedPureComplex α d) {r : ℕ} {τ : Finset α}
    (hτ : τ ∈ W.complex.level r) :
    W.weight r τ = (d.choose r : ℝ)⁻¹ *
      ∑ F ∈ (W.complex.level d).filter (fun F => τ ⊆ F), W.topWeight F := by
  simp only [weight, hτ, ↓reduceIte]

/-- `W.weight r τ` vanishes outside `X.level r`. -/
theorem weight_of_not_mem (W : WeightedPureComplex α d) {r : ℕ} {τ : Finset α}
    (hτ : τ ∉ W.complex.level r) : W.weight r τ = 0 := by
  simp only [weight, hτ, ↓reduceIte]

/-- Strict positivity of `W.weight r τ` for every `τ ∈ X.level r`. -/
theorem weight_pos (W : WeightedPureComplex α d) {r : ℕ} {τ : Finset α}
    (hτ : τ ∈ W.complex.level r) : 0 < W.weight r τ := by
  rw [W.weight_of_mem hτ]
  have hr : r ≤ d := (PureComplex.mem_level.mp hτ).2 ▸
    W.complex.card_le_dim (PureComplex.mem_level.mp hτ).1
  have hch : (0 : ℝ) < d.choose r := Nat.cast_pos.mpr (Nat.choose_pos hr)
  obtain ⟨F, hFf, hFc, hτF⟩ := W.complex.pure (PureComplex.mem_level.mp hτ).1
  have hFmem : F ∈ (W.complex.level d).filter (fun F => τ ⊆ F) :=
    mem_filter.mpr ⟨PureComplex.mem_level.mpr ⟨hFf, hFc⟩, hτF⟩
  have hsum : 0 < ∑ F' ∈ (W.complex.level d).filter (fun F' => τ ⊆ F'), W.topWeight F' :=
    sum_pos' (fun F' _ => W.topWeight_nonneg F')
      ⟨F, hFmem, W.topWeight_pos (PureComplex.mem_level.mpr ⟨hFf, hFc⟩)⟩
  exact mul_pos (inv_pos.mpr hch) hsum

/-- Nonnegativity of `W.weight r τ` everywhere. -/
theorem weight_nonneg (W : WeightedPureComplex α d) (r : ℕ) (τ : Finset α) :
    0 ≤ W.weight r τ := by
  by_cases hτ : τ ∈ W.complex.level r
  · exact (W.weight_pos hτ).le
  · rw [W.weight_of_not_mem hτ]

/-- Marginal `W.weight d` agrees with `W.topWeight`. -/
theorem weight_top (W : WeightedPureComplex α d) (F : Finset α) :
    W.weight d F = W.topWeight F := by
  by_cases hF : F ∈ W.complex.level d
  · rw [W.weight_of_mem hF, Nat.choose_self, Nat.cast_one, inv_one, one_mul]
    have hfilt : (W.complex.level d).filter (fun F' => F ⊆ F') = {F} := by
      ext F'; simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hF', hFF'⟩
        exact (eq_of_subset_of_card_le hFF'
          (by rw [(PureComplex.mem_level.mp hF').2, (PureComplex.mem_level.mp hF).2])).symm
      · rintro rfl; exact ⟨hF, Subset.rfl⟩
    rw [hfilt, sum_singleton]
  · rw [W.weight_of_not_mem hF, W.topWeight_zero hF]

/-- Helper double-sum identity counting top-level `d`-faces over `r`-faces. -/
theorem sum_weight_superset (W : WeightedPureComplex α d) {r m : ℕ} (hrm : r ≤ m) (hmd : m ≤ d)
    {τ : Finset α} (hτ : τ ∈ W.complex.level r) :
    ∑ s ∈ (W.complex.level m).filter (fun s => τ ⊆ s), W.weight m s =
      (m.choose r : ℝ) * W.weight r τ := by
  have h1 : ∀ s ∈ (W.complex.level m).filter (fun s => τ ⊆ s),
      W.weight m s = (d.choose m : ℝ)⁻¹ *
        ∑ F ∈ W.complex.level d, if s ⊆ F then W.topWeight F else 0 := fun s hs => by
    rw [W.weight_of_mem (mem_filter.mp hs).1, sum_filter]
  rw [sum_congr rfl h1, ← mul_sum, sum_comm]
  have hinner : ∀ F ∈ W.complex.level d,
      (∑ s ∈ (W.complex.level m).filter (fun s => τ ⊆ s), if s ⊆ F then W.topWeight F else 0) =
        if τ ⊆ F then ((d - r).choose (m - r) : ℝ) * W.topWeight F else 0 := by
    intro F hF
    split_ifs with hτF
    · have hsub : ((W.complex.level m).filter (fun s => τ ⊆ s)).filter (fun s => s ⊆ F) =
          (F.powersetCard m).filter (fun s => τ ⊆ s) := by
        ext s; simp only [mem_filter, PureComplex.mem_level, mem_powersetCard]
        exact ⟨fun ⟨⟨⟨_, hsc⟩, hτs⟩, hsF⟩ => ⟨⟨hsF, hsc⟩, hτs⟩,
          fun ⟨⟨hsF, hsc⟩, hτs⟩ => ⟨⟨⟨W.complex.down_closed (PureComplex.mem_level.mp hF).1 hsF,
            hsc⟩, hτs⟩, hsF⟩⟩
      rw [← sum_filter, hsub, sum_const, card_powersetCard_filter_subset hτF
        (by rw [(PureComplex.mem_level.mp hτ).2]; exact hrm),
        (PureComplex.mem_level.mp hF).2, (PureComplex.mem_level.mp hτ).2, nsmul_eq_mul]
    · exact sum_eq_zero fun s hs => by
        have hne : ¬ (s ⊆ F) := fun hsF => hτF ((mem_filter.mp hs).2.trans hsF)
        simp only [hne, ↓reduceIte]
  rw [sum_congr rfl hinner, ← sum_filter, ← mul_sum, W.weight_of_mem hτ]
  have hdm : (d.choose m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hmd).ne'
  have hdr : (d.choose r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (hrm.trans hmd)).ne'
  have hbin := choose_mul_choose_real hrm hmd
  field_simp
  calc ((d - r).choose (m - r) : ℝ) * (∑ F ∈ W.complex.level d with τ ⊆ F, W.topWeight F) *
        (d.choose r : ℝ)
      = ((d.choose r : ℝ) * ((d - r).choose (m - r) : ℝ)) *
          ∑ F ∈ W.complex.level d with τ ⊆ F, W.topWeight F := by ring
    _ = ((d.choose m : ℝ) * (m.choose r : ℝ)) *
          ∑ F ∈ W.complex.level d with τ ⊆ F, W.topWeight F := by rw [hbin]
    _ = _ := by ring

/-- Every induced marginal `W.weight r` (`r ≤ d`) sums to `1` over `X.level r`. -/
theorem sum_weight_eq_one (W : WeightedPureComplex α d) {r : ℕ} (hr : r ≤ d) :
    ∑ τ ∈ W.complex.level r, W.weight r τ = 1 := by
  have h0 : (∅ : Finset α) ∈ W.complex.level 0 :=
    PureComplex.mem_level.mpr ⟨W.complex.empty_mem, card_empty⟩
  have h := W.sum_weight_superset (Nat.zero_le r) hr h0
  simp only [empty_subset, filter_true, Nat.choose_zero_right, Nat.cast_one, one_mul] at h
  rw [h, W.weight_of_mem h0, Nat.choose_zero_right, Nat.cast_one, inv_one, one_mul]
  simp only [empty_subset, filter_true, W.sum_topWeight]

/-- Total weight of all `m`-faces containing `τ` in `d`-face sums. -/
theorem sum_topWeight_superset (W : WeightedPureComplex α d) {r : ℕ} {τ : Finset α}
    (hτ : τ ∈ W.complex.level r) :
    ∑ F ∈ (W.complex.level d).filter (fun F => τ ⊆ F), W.topWeight F =
      (d.choose r : ℝ) * W.weight r τ := by
  have hr : r ≤ d := (PureComplex.mem_level.mp hτ).2 ▸
    W.complex.card_le_dim (PureComplex.mem_level.mp hτ).1
  rw [W.weight_of_mem hτ, ← mul_assoc, mul_inv_cancel₀
    (Nat.cast_ne_zero.mpr (Nat.choose_pos hr).ne'), one_mul]

/-- Conditional link weight `μ_{τ, t}(σ) = μ_{r+t}(σ ∪ τ) / (C(r + t, t) * μ_r(τ))`.
Returns `0` when `τ ∉ X.level r` or `σ ∉ X.linkLevel τ t`. -/
noncomputable def condWeight (W : WeightedPureComplex α d) (r : ℕ) (τ : Finset α)
    (t : ℕ) (σ : Finset α) : ℝ :=
  if τ ∈ W.complex.level r ∧ σ ∈ W.complex.linkLevel τ t then
    W.weight (r + t) (σ ∪ τ) / (((r + t).choose t : ℝ) * W.weight r τ)
  else 0

/-- Expansion of `condWeight` when `τ ∈ X.level r` and `σ ∈ X.linkLevel τ t`. -/
theorem condWeight_of_mem (W : WeightedPureComplex α d) {r t : ℕ} {τ σ : Finset α}
    (hτ : τ ∈ W.complex.level r) (hσ : σ ∈ W.complex.linkLevel τ t) :
    W.condWeight r τ t σ = W.weight (r + t) (σ ∪ τ) / (((r + t).choose t : ℝ) * W.weight r τ) := by
  simp only [condWeight, hτ, hσ, and_self, ↓reduceIte]

/-- Joint symmetry formula: `μ_r(τ) * μ_{τ, t}(σ) = μ_{r+t}(σ ∪ τ) / C(r + t, t)`. -/
theorem weight_mul_condWeight (W : WeightedPureComplex α d) {r t : ℕ} {τ σ : Finset α}
    (hτ : τ ∈ W.complex.level r) (hσ : σ ∈ W.complex.linkLevel τ t) :
    W.weight r τ * W.condWeight r τ t σ =
      W.weight (r + t) (σ ∪ τ) / ((r + t).choose t : ℝ) := by
  rw [W.condWeight_of_mem hτ hσ]
  have hpos : W.weight r τ ≠ 0 := (W.weight_pos hτ).ne'
  field_simp

/-- Disjointness symmetry: `μ_r(τ) * μ_{τ, t}(σ) = μ_t(σ) * μ_{σ, r}(τ)`. -/
theorem condWeight_symm (W : WeightedPureComplex α d) {r t : ℕ} {τ σ : Finset α}
    (hτ : τ ∈ W.complex.level r) (hσ : σ ∈ W.complex.linkLevel τ t) :
    W.weight r τ * W.condWeight r τ t σ = W.weight t σ * W.condWeight t σ r τ := by
  have hσX : σ ∈ W.complex.level t := W.complex.linkLevel_subset_level τ t hσ
  have hτ_link : τ ∈ W.complex.linkLevel σ r :=
    (PureComplex.mem_linkLevel_comm hτ hσX).mp hσ
  rw [W.weight_mul_condWeight hτ hσ, W.weight_mul_condWeight hσX hτ_link,
    add_comm t r, union_comm τ σ]
  have hch : (r + t).choose t = (r + t).choose r := by
    rw [← Nat.choose_symm (Nat.le_add_left t r), Nat.add_sub_cancel_right]
  rw [hch]

/-- Strict positivity of `condWeight` on link faces. -/
theorem condWeight_pos (W : WeightedPureComplex α d) {r t : ℕ} {τ σ : Finset α}
    (hτ : τ ∈ W.complex.level r) (hσ : σ ∈ W.complex.linkLevel τ t) :
    0 < W.condWeight r τ t σ := by
  rw [W.condWeight_of_mem hτ hσ]
  have hm := PureComplex.mem_linkLevel.mp hσ
  have hστ : σ ∪ τ ∈ W.complex.level (r + t) := by
    refine PureComplex.mem_level.mpr ⟨hm.2.2.1, ?_⟩
    rw [card_union_of_disjoint hm.2.1, hm.2.2.2, (PureComplex.mem_level.mp hτ).2, add_comm]
  have hch : (0 : ℝ) < (r + t).choose t :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_left t r))
  exact div_pos (W.weight_pos hστ) (mul_pos hch (W.weight_pos hτ))

/-- Nonnegativity of `condWeight` everywhere. -/
theorem condWeight_nonneg (W : WeightedPureComplex α d) (r : ℕ) (τ : Finset α)
    (t : ℕ) (σ : Finset α) : 0 ≤ W.condWeight r τ t σ := by
  by_cases h : τ ∈ W.complex.level r ∧ σ ∈ W.complex.linkLevel τ t
  · exact (W.condWeight_pos h.1 h.2).le
  · simp only [condWeight, h, ↓reduceIte, le_refl]

/-- Bijection between `X.linkLevel τ t` and `(X.level (r + t)).filter (τ ⊆ ·)`. -/
theorem sum_linkLevel_eq_superset {M : Type*} [AddCommMonoid M] (X : PureComplex α d)
    {r t : ℕ} {τ : Finset α} (hτ : τ ∈ X.level r) (f : Finset α → M) :
    ∑ σ ∈ X.linkLevel τ t, f (σ ∪ τ) =
      ∑ s ∈ (X.level (r + t)).filter (fun s => τ ⊆ s), f s := by
  refine Finset.sum_bij (fun σ _ => σ ∪ τ) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro σ hσ
    rw [PureComplex.mem_linkLevel] at hσ
    refine mem_filter.mpr ⟨PureComplex.mem_level.mpr ⟨hσ.2.2.1, ?_⟩, subset_union_right⟩
    rw [card_union_of_disjoint hσ.2.1, hσ.2.2.2, (PureComplex.mem_level.mp hτ).2, add_comm]
  · intro σ₁ hσ₁ σ₂ hσ₂ heq
    have hd₁ := (PureComplex.mem_linkLevel.mp hσ₁).2.1
    have hd₂ := (PureComplex.mem_linkLevel.mp hσ₂).2.1
    rw [← union_sdiff_cancel_right hd₁, ← union_sdiff_cancel_right hd₂, heq]
  · intro s hs
    obtain ⟨hsL, hτs⟩ := mem_filter.mp hs
    obtain ⟨hsX, hsc⟩ := PureComplex.mem_level.mp hsL
    refine ⟨s \ τ, PureComplex.mem_linkLevel.mpr ⟨X.down_closed hsX sdiff_subset,
      disjoint_sdiff_self_left, ?_, ?_⟩, sdiff_union_of_subset hτs⟩
    · rwa [sdiff_union_of_subset hτs]
    · rw [card_sdiff_of_subset hτs, hsc, (PureComplex.mem_level.mp hτ).2, Nat.add_sub_cancel_left]

/-- Conditional link weight `μ_{τ, t}` sums to `1` over `X.linkLevel τ t`. -/
theorem sum_condWeight_eq_one (W : WeightedPureComplex α d) {r t : ℕ} (hrt : r + t ≤ d)
    {τ : Finset α} (hτ : τ ∈ W.complex.level r) :
    ∑ σ ∈ W.complex.linkLevel τ t, W.condWeight r τ t σ = 1 := by
  have hstep : ∑ σ ∈ W.complex.linkLevel τ t, W.condWeight r τ t σ =
      (((r + t).choose t : ℝ) * W.weight r τ)⁻¹ *
        ∑ σ ∈ W.complex.linkLevel τ t, W.weight (r + t) (σ ∪ τ) := by
    rw [mul_sum]
    refine sum_congr rfl fun σ hσ => ?_
    rw [W.condWeight_of_mem hτ hσ, div_eq_inv_mul]
  rw [hstep, sum_linkLevel_eq_superset W.complex hτ (W.weight (r + t)),
    W.sum_weight_superset (Nat.le_add_right r t) hrt hτ,
    show (r + t).choose r = (r + t).choose t from by
      rw [← Nat.choose_symm (Nat.le_add_right r t), Nat.add_sub_cancel_left]]
  exact inv_mul_cancel₀ (mul_ne_zero
    (Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left t r)).ne') (W.weight_pos hτ).ne')

/-- The conditional link `WeightedPureComplex` at a face `τ ∈ X.level r`. -/
noncomputable def link (W : WeightedPureComplex α d) (r : ℕ) (τ : Finset α)
    (hτ : τ ∈ W.complex.level r) : WeightedPureComplex α (d - r) where
  complex := W.complex.link r τ hτ
  topWeight G := W.condWeight r τ (d - r) G
  topWeight_pos hG := W.condWeight_pos hτ hG
  topWeight_zero {G} hG := by
    have hG' : G ∉ W.complex.linkLevel τ (d - r) := hG
    simp only [condWeight, hG', and_false, ↓reduceIte]
  sum_topWeight := by
    have hr : r ≤ d := (PureComplex.mem_level.mp hτ).2 ▸
      W.complex.card_le_dim (PureComplex.mem_level.mp hτ).1
    exact W.sum_condWeight_eq_one (by omega) hτ

/-- Top-down consistency: the marginal weight of `W.link r τ hτ` equals `W.condWeight r τ`. -/
theorem link_weight_eq (W : WeightedPureComplex α d) {r t : ℕ} {τ σ : Finset α}
    (hτ : τ ∈ W.complex.level r) (ht : r + t ≤ d) :
    (W.link r τ hτ).weight t σ = W.condWeight r τ t σ := by
  by_cases hσ : σ ∈ W.complex.linkLevel τ t
  · have hσ' : σ ∈ (W.link r τ hτ).complex.level t := hσ
    rw [(W.link r τ hτ).weight_of_mem hσ', W.condWeight_of_mem hτ hσ]
    have hr : r ≤ d := by omega
    have hσm := PureComplex.mem_linkLevel.mp hσ
    have hστ : σ ∪ τ ∈ W.complex.level (r + t) := PureComplex.mem_level.mpr
      ⟨hσm.2.2.1, by rw [card_union_of_disjoint hσm.2.1, hσm.2.2.2,
        (PureComplex.mem_level.mp hτ).2, add_comm]⟩
    have hsum : ∑ G ∈ ((W.link r τ hτ).complex.level (d - r)).filter (fun G => σ ⊆ G),
          (W.link r τ hτ).topWeight G =
        ((d.choose (d - r) : ℝ) * W.weight r τ)⁻¹ *
          ∑ F ∈ (W.complex.level d).filter (fun F => σ ∪ τ ⊆ F), W.topWeight F := by
      have h1 : ∀ G ∈ ((W.link r τ hτ).complex.level (d - r)).filter (fun G => σ ⊆ G),
          (W.link r τ hτ).topWeight G =
            ((d.choose (d - r) : ℝ) * W.weight r τ)⁻¹ * W.topWeight (G ∪ τ) := by
        intro G hG
        have hGm : G ∈ W.complex.linkLevel τ (d - r) := (mem_filter.mp hG).1
        change W.condWeight r τ (d - r) G = _
        rw [W.condWeight_of_mem hτ hGm, show r + (d - r) = d by omega,
          W.weight_top, div_eq_inv_mul]
      rw [sum_congr rfl h1, ← mul_sum]
      congr 1
      refine Finset.sum_bij (fun G _ => G ∪ τ) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro G hG
        obtain ⟨hGL, hσG⟩ := mem_filter.mp hG
        have hGm := PureComplex.mem_linkLevel.mp hGL
        refine mem_filter.mpr ⟨PureComplex.mem_level.mpr ⟨hGm.2.2.1, ?_⟩,
          union_subset_union_left hσG⟩
        rw [card_union_of_disjoint hGm.2.1, hGm.2.2.2, (PureComplex.mem_level.mp hτ).2]
        omega
      · intro G₁ hG₁ G₂ hG₂ heq
        have hd₁ := (PureComplex.mem_linkLevel.mp (mem_filter.mp hG₁).1).2.1
        have hd₂ := (PureComplex.mem_linkLevel.mp (mem_filter.mp hG₂).1).2.1
        rw [← union_sdiff_cancel_right hd₁, ← union_sdiff_cancel_right hd₂, heq]
      · intro F hF
        obtain ⟨hFL, hστF⟩ := mem_filter.mp hF
        have hτF : τ ⊆ F := subset_union_right.trans hστF
        have hσF : σ ⊆ F := subset_union_left.trans hστF
        refine ⟨F \ τ, mem_filter.mpr ⟨PureComplex.mem_linkLevel.mpr
          ⟨W.complex.down_closed (PureComplex.mem_level.mp hFL).1 sdiff_subset,
            disjoint_sdiff_self_left, ?_, ?_⟩, subset_sdiff.mpr ⟨hσF, hσm.2.1⟩⟩,
          sdiff_union_of_subset hτF⟩
        · rw [sdiff_union_of_subset hτF]; exact (PureComplex.mem_level.mp hFL).1
        · rw [card_sdiff_of_subset hτF, (PureComplex.mem_level.mp hFL).2,
            (PureComplex.mem_level.mp hτ).2]
    rw [hsum, W.sum_topWeight_superset hστ, Nat.choose_symm hr]
    have hbin := choose_split_real ht
    have h1 : ((d - r).choose t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have h2 : (d.choose r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hr).ne'
    have h3 : ((r + t).choose t : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left t r)).ne'
    have h4 : W.weight r τ ≠ 0 := (W.weight_pos hτ).ne'
    field_simp
    have hmul : (d.choose (r + t) : ℝ) * ((r + t).choose t : ℝ) =
        (d.choose r : ℝ) * ((d - r).choose t : ℝ) := hbin.symm
    calc _ = W.weight (r + t) (σ ∪ τ) * ((d.choose (r + t) : ℝ) * ((r + t).choose t : ℝ)) := by ring
      _ = _ := by rw [hmul]; ring
  · have hσ' : σ ∉ (W.link r τ hτ).complex.level t := hσ
    rw [(W.link r τ hτ).weight_of_not_mem hσ']
    simp only [condWeight, hσ, and_false, ↓reduceIte]

/-- Weighted link at `∅` reproduces `W.weight`. -/
theorem condWeight_empty (W : WeightedPureComplex α d) (t : ℕ) (σ : Finset α) :
    W.condWeight 0 ∅ t σ = W.weight t σ := by
  have h0 : (∅ : Finset α) ∈ W.complex.level 0 :=
    PureComplex.mem_level.mpr ⟨W.complex.empty_mem, card_empty⟩
  have hwt0 : W.weight 0 ∅ = 1 := by
    have h := W.sum_weight_eq_one (Nat.zero_le d)
    have hL : W.complex.level 0 = {∅} := by
      ext s; simp only [PureComplex.mem_level, mem_singleton, card_eq_zero]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ W.complex.empty_mem, h⟩⟩
    rwa [hL, sum_singleton] at h
  by_cases hσ : σ ∈ W.complex.level t
  · have hσ' : σ ∈ W.complex.linkLevel ∅ t := by rwa [W.complex.linkLevel_empty]
    rw [W.condWeight_of_mem h0 hσ', zero_add, union_empty, Nat.choose_self, Nat.cast_one,
      hwt0, mul_one, div_one]
  · have hσ' : σ ∉ W.complex.linkLevel ∅ t := by rwa [W.complex.linkLevel_empty]
    rw [W.weight_of_not_mem hσ]
    simp only [condWeight, hσ', and_false, ↓reduceIte]

/-- Iterated conditional weight identity: `((W_τ)_η) = W_{τ ∪ η}`. -/
theorem link_condWeight_eq (W : WeightedPureComplex α d) {r t u : ℕ}
    {τ η σ : Finset α} (hτ : τ ∈ W.complex.level r) (hη : η ∈ W.complex.linkLevel τ t)
    (hrtu : r + t + u ≤ d) :
    (W.link r τ hτ).condWeight t η u σ = W.condWeight (r + t) (τ ∪ η) u σ := by
  have hηm := PureComplex.mem_linkLevel.mp hη
  have hηf : η ∈ W.complex.linkFaces τ := (mem_filter.mp hη).1
  have hτυ : τ ∪ η ∈ W.complex.level (r + t) :=
    W.complex.union_mem_level_of_mem_linkLevel hτ hη
  have heq : (W.complex.link r τ hτ).linkLevel η u = W.complex.linkLevel (τ ∪ η) u :=
    W.complex.link_linkLevel_eq hτ hηf u
  by_cases hσ : σ ∈ W.complex.linkLevel (τ ∪ η) u
  · have hσ' : σ ∈ (W.link r τ hτ).complex.linkLevel η u := heq ▸ hσ
    have hη' : η ∈ (W.link r τ hτ).complex.level t := hη
    rw [(W.link r τ hτ).condWeight_of_mem hη' hσ', W.condWeight_of_mem hτυ hσ,
      W.link_weight_eq hτ (by omega : r + (t + u) ≤ d),
      W.link_weight_eq hτ (by omega : r + t ≤ d),
      W.condWeight_of_mem hτ hη]
    have hση : σ ∪ η ∈ W.complex.linkLevel τ (t + u) := by
      have hm := PureComplex.mem_linkLevel.mp hσ'
      have hmf := mem_filter.mp hm.2.2.1
      refine PureComplex.mem_linkLevel.mpr ⟨hmf.1, hmf.2.1, hmf.2.2, ?_⟩
      rw [card_union_of_disjoint hm.2.1, hm.2.2.2, hηm.2.2.2, add_comm]
    rw [W.condWeight_of_mem hτ hση, show (σ ∪ η) ∪ τ = σ ∪ (τ ∪ η) by
      ext x; simp only [mem_union]; tauto, union_comm η τ]
    have hmul := choose_triple_real r t u
    have h1 : ((t + u).choose u : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left u t)).ne'
    have h2 : ((r + t + u).choose (t + u) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : t + u ≤ r + t + u)).ne'
    have h3 : ((r + t).choose t : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left t r)).ne'
    have h4 : ((r + t + u).choose u : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : u ≤ r + t + u)).ne'
    have h5 : W.weight r τ ≠ 0 := (W.weight_pos hτ).ne'
    have h6 : W.weight (r + t) (τ ∪ η) ≠ 0 := (W.weight_pos hτυ).ne'
    rw [show r + (t + u) = r + t + u by omega]
    field_simp
    calc W.weight (r + t + u) (σ ∪ (τ ∪ η)) * ((r + t).choose t : ℝ) *
          ((r + t + u).choose u : ℝ)
        = W.weight (r + t + u) (σ ∪ (τ ∪ η)) *
          (((r + t + u).choose u : ℝ) * ((r + t).choose t : ℝ)) := by ring
      _ = W.weight (r + t + u) (σ ∪ (τ ∪ η)) *
          (((r + t + u).choose (t + u) : ℝ) * ((t + u).choose u : ℝ)) := by rw [← hmul]
      _ = _ := by ring
  · have hσ' : σ ∉ (W.link r τ hτ).complex.linkLevel η u := fun h => hσ (heq ▸ h)
    simp only [condWeight, hσ', hσ, and_false, ↓reduceIte]

/-- Exact double-sum marginalization:
`∑_{τ ∈ X(r)} μ_r(τ) ∑_{σ ∈ X_τ(t)} μ_{τ, t}(σ) * h(σ) = ∑_{σ ∈ X(t)} μ_t(σ) * h(σ)`. -/
theorem sum_marginal_link (W : WeightedPureComplex α d) {r t : ℕ} (hrt : r + t ≤ d)
    (h : Finset α → ℝ) :
    ∑ τ ∈ W.complex.level r, W.weight r τ *
      ∑ σ ∈ W.complex.linkLevel τ t, W.condWeight r τ t σ * h σ =
      ∑ σ ∈ W.complex.level t, W.weight t σ * h σ := by
  have expand : ∀ τ ∈ W.complex.level r,
      W.weight r τ * ∑ σ ∈ W.complex.linkLevel τ t, W.condWeight r τ t σ * h σ =
        ∑ σ ∈ W.complex.level t,
          if σ ∈ W.complex.linkLevel τ t then W.weight r τ * W.condWeight r τ t σ * h σ else 0 := by
    intro τ _
    rw [mul_sum, ← sum_filter, filter_mem_eq_inter,
      inter_eq_right.mpr (W.complex.linkLevel_subset_level τ t)]
    exact sum_congr rfl fun σ _ => by ring
  rw [sum_congr rfl expand, sum_comm]
  refine sum_congr rfl fun σ hσ => ?_
  have hrow : ∑ τ ∈ W.complex.level r,
        (if σ ∈ W.complex.linkLevel τ t then W.weight r τ * W.condWeight r τ t σ * h σ else 0) =
      W.weight t σ * h σ * ∑ τ ∈ W.complex.linkLevel σ r, W.condWeight t σ r τ := by
    have hconv : ∀ τ ∈ W.complex.level r,
        (if σ ∈ W.complex.linkLevel τ t then W.weight r τ * W.condWeight r τ t σ * h σ else 0) =
          if τ ∈ W.complex.linkLevel σ r then
            W.weight t σ * h σ * W.condWeight t σ r τ else 0 := fun τ hτ => by
      by_cases hmem : σ ∈ W.complex.linkLevel τ t
      · have hmem' : τ ∈ W.complex.linkLevel σ r :=
          (PureComplex.mem_linkLevel_comm hτ hσ).mp hmem
        simp only [hmem, hmem', ↓reduceIte]
        rw [W.condWeight_symm hτ hmem]; ring
      · have hmem' : τ ∉ W.complex.linkLevel σ r := fun hh =>
          hmem ((PureComplex.mem_linkLevel_comm hτ hσ).mpr hh)
        simp only [hmem, hmem', ↓reduceIte]
    rw [sum_congr rfl hconv, ← sum_filter, filter_mem_eq_inter,
      inter_eq_right.mpr (W.complex.linkLevel_subset_level σ r), mul_sum]
  rw [hrow, W.sum_condWeight_eq_one (by omega) hσ, mul_one]

/-- General chain rule integrating `F : Finset α → ℝ` over `X(r + t)` via splitting into
`(τ, σ)` with `τ ∈ X(r)` and `σ ∈ X_τ(t)`. -/
theorem sum_chain_rule (W : WeightedPureComplex α d) {r t : ℕ} (F : Finset α → ℝ) :
    ∑ τ ∈ W.complex.level r, W.weight r τ *
      ∑ σ ∈ W.complex.linkLevel τ t, W.condWeight r τ t σ * F (σ ∪ τ) =
      ∑ s ∈ W.complex.level (r + t), W.weight (r + t) s * F s := by
  have h1 : ∀ τ ∈ W.complex.level r,
      W.weight r τ * ∑ σ ∈ W.complex.linkLevel τ t, W.condWeight r τ t σ * F (σ ∪ τ) =
        ((r + t).choose t : ℝ)⁻¹ *
          ∑ s ∈ (W.complex.level (r + t)).filter (fun s => τ ⊆ s),
            W.weight (r + t) s * F s := by
    intro τ hτ
    rw [mul_sum, ← sum_linkLevel_eq_superset W.complex hτ (fun s => W.weight (r + t) s * F s),
      mul_sum]
    refine sum_congr rfl fun σ hσ => ?_
    rw [← mul_assoc, W.weight_mul_condWeight hτ hσ, div_eq_inv_mul, mul_assoc]
  rw [sum_congr rfl h1, ← mul_sum]
  have hfilt : ∑ τ ∈ W.complex.level r,
        ∑ s ∈ (W.complex.level (r + t)).filter (fun s => τ ⊆ s), W.weight (r + t) s * F s =
      ∑ τ ∈ W.complex.level r,
        ∑ s ∈ W.complex.level (r + t), if τ ⊆ s then W.weight (r + t) s * F s else 0 :=
    sum_congr rfl fun _ _ => sum_filter _ _
  rw [hfilt, sum_comm, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  rw [← sum_filter, W.complex.level_filter_subset_eq_powersetCard hs, sum_const,
    card_powersetCard, (PureComplex.mem_level.mp hs).2, nsmul_eq_mul,
    show (r + t).choose r = (r + t).choose t from by
      rw [← Nat.choose_symm (Nat.le_add_right r t), Nat.add_sub_cancel_left]]
  have hnz : ((r + t).choose t : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left t r)).ne'
  rw [← mul_assoc, inv_mul_cancel₀ hnz, one_mul]

/-- Commuted union variant of `sum_chain_rule`. -/
theorem sum_chain_rule_union (W : WeightedPureComplex α d) {r t : ℕ}
    (F : Finset α → ℝ) :
    ∑ τ ∈ W.complex.level r, W.weight r τ *
      ∑ σ ∈ W.complex.linkLevel τ t, W.condWeight r τ t σ * F (τ ∪ σ) =
      ∑ s ∈ W.complex.level (r + t), W.weight (r + t) s * F s := by
  simpa only [union_comm] using W.sum_chain_rule F

end WeightedPureComplex

end Cslib.HighDimExpander
