/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.PMF

/-!
# Pointwise evaluation of mapped and bound discrete distributions

Evaluating `PMF.map` and `PMF.bind` at a single outcome avoids unfolding infinite sums whenever the
contributing fiber is empty, a singleton on the support, or indexed by `Bool`:

* **Unique-fiber and empty-fiber evaluation:** `map_apply_eq_of_unique` and
  `map_apply_eq_zero_of_forall_ne` evaluate `p.map f b` when at most one supported input maps to
  `b`; `bind_apply_eq_of_unique` and `bind_apply_eq_zero_of_forall_eq_zero` evaluate `p.bind q b`
  when at most one supported first-stage outcome assigns mass to `b`; and
  `bind_map_apply_eq_of_unique` evaluates `(p.bind fun a => (q a).map (f a)) c` directly as
  `p a₀ * q a₀ b₀` whenever `(a₀, b₀)` is the unique supported pair mapping to `c` (generalizing
  `bind_map_prodMk_apply` to arbitrary injective pairings such as `Fin.snoc`, `List.cons`, swapped
  pairs and nested tuples).
* **Two-branch splits:** `bind_bool_apply`, `uniformOfFintype_bool_bind_apply` and
  `map_bool_apply` expand `PMF.bind` and `PMF.map` over `Bool` without repeated `tsum_fintype` /
  `Fintype.sum_bool` / `tsum_bool` plumbing.

## Main results

* `Cslib.Probability.PMF.map_apply_eq_of_unique`,
  `Cslib.Probability.PMF.map_apply_eq_zero_of_forall_ne`: single-preimage and empty-fiber point
  masses of `PMF.map`.
* `Cslib.Probability.PMF.bind_apply_eq_of_unique`,
  `Cslib.Probability.PMF.bind_apply_eq_zero_of_forall_eq_zero`,
  `Cslib.Probability.PMF.bind_map_apply_eq_of_unique`: single-witness and empty-fiber point masses
  of `PMF.bind` and `PMF.bind`/`PMF.map` compositions.
* `Cslib.Probability.PMF.bind_bool_apply`,
  `Cslib.Probability.PMF.uniformOfFintype_bool_bind_apply`,
  `Cslib.Probability.PMF.map_bool_apply`: pointwise expansion of `Bool`-indexed `PMF.bind` and
  `PMF.map`.
-/

public section

namespace Cslib.Probability.PMF

open scoped ENNReal

variable {α β γ : Type*}

/-- If `f a₀ = b` and `a₀` is the unique supported outcome of `p` mapping to `b`, then
`p.map f b = p a₀`. -/
theorem map_apply_eq_of_unique (p : PMF α) {f : α → β} {a₀ : α} {b : β}
    (h₀ : f a₀ = b) (huniq : ∀ a ∈ p.support, f a = b → a = a₀) :
    p.map f b = p a₀ := by
  classical
  rw [PMF.map_apply, tsum_eq_single a₀]
  · simp [h₀]
  · intro a ha
    refine ite_eq_right_iff.mpr fun h => ?_
    by_contra hp
    exact ha (huniq a ((p.mem_support_iff a).mpr hp) h.symm)

/-- If no supported outcome of `p` maps to `b`, then `p.map f b = 0`. -/
theorem map_apply_eq_zero_of_forall_ne (p : PMF α) {f : α → β} {b : β}
    (h : ∀ a ∈ p.support, f a ≠ b) : p.map f b = 0 := by
  rw [PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]
  rintro ⟨a, ha, rfl⟩
  exact h a ha rfl

/-- If `a₀` is the unique supported first-stage outcome whose continuation can produce `b`, then
`p.bind q b = p a₀ * q a₀ b`. -/
theorem bind_apply_eq_of_unique (p : PMF α) {q : α → PMF β} {a₀ : α} {b : β}
    (huniq : ∀ a ∈ p.support, a ≠ a₀ → q a b = 0) :
    p.bind q b = p a₀ * q a₀ b := by
  rw [PMF.bind_apply, tsum_eq_single a₀]
  intro a ha
  by_cases hp : p a = 0
  · simp [hp]
  · simp [huniq a ((p.mem_support_iff a).mpr hp) ha]

/-- If every supported first-stage outcome assigns mass `0` to `b`, then `p.bind q b = 0`. -/
theorem bind_apply_eq_zero_of_forall_eq_zero (p : PMF α) {q : α → PMF β} {b : β}
    (h : ∀ a ∈ p.support, q a b = 0) : p.bind q b = 0 := by
  rw [PMF.apply_eq_zero_iff, PMF.mem_support_bind_iff]
  rintro ⟨a, ha, hb⟩
  exact ((q a).mem_support_iff b).mp hb (h a ha)

/-- If `f a₀ b₀ = c` and `(a₀, b₀)` is the unique supported pair mapping to `c`, then
`(p.bind fun a => (q a).map (f a)) c = p a₀ * q a₀ b₀`. -/
theorem bind_map_apply_eq_of_unique (p : PMF α) {q : α → PMF β} {f : α → β → γ}
    {a₀ : α} {b₀ : β} {c : γ} (h₀ : f a₀ b₀ = c)
    (huniq : ∀ a ∈ p.support, ∀ b ∈ (q a).support, f a b = c → a = a₀ ∧ b = b₀) :
    (p.bind fun a => (q a).map (f a)) c = p a₀ * q a₀ b₀ := by
  by_cases ha₀ : a₀ ∈ p.support
  · rw [bind_apply_eq_of_unique p (a₀ := a₀) fun a ha hne =>
      map_apply_eq_zero_of_forall_ne (q a) fun b hb hfab => hne (huniq a ha b hb hfab).1]
    rw [map_apply_eq_of_unique (q a₀) h₀ fun b hb hfab => (huniq a₀ ha₀ b hb hfab).2]
  · have hp0 : p a₀ = 0 := (p.apply_eq_zero_iff a₀).mpr ha₀
    rw [hp0, zero_mul]
    exact bind_apply_eq_zero_of_forall_eq_zero p fun a ha =>
      map_apply_eq_zero_of_forall_ne (q a) fun b hb hfab =>
        ha₀ ((huniq a ha b hb hfab).1 ▸ ha)

/-- Pointwise expansion of a two-stage experiment whose first stage is a Boolean draw. -/
theorem bind_bool_apply (p : PMF Bool) (f : Bool → PMF α) (a : α) :
    p.bind f a = p true * f true a + p false * f false a := by
  rw [PMF.bind_apply, tsum_bool, add_comm]

/-- Pointwise expansion of a fair-coin mixture over `Bool`. -/
theorem uniformOfFintype_bool_bind_apply (f : Bool → PMF α) (a : α) :
    (PMF.uniformOfFintype Bool).bind f a = 2⁻¹ * f true a + 2⁻¹ * f false a := by
  simp only [bind_bool_apply, uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]

open Classical in
/-- Pointwise expansion of a deterministic map out of `Bool`. -/
theorem map_bool_apply (p : PMF Bool) (f : Bool → α) (a : α) :
    p.map f a = (if a = f true then p true else 0) + (if a = f false then p false else 0) := by
  rw [PMF.map_apply, tsum_bool, add_comm]

end Cslib.Probability.PMF
