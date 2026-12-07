/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.Option
import CslibFrontier.Probability.PMF.Expect

/-!
# Joint laws with an optional second outcome

The first marginal and the projection that erases the first outcome on `none` determine the
whole joint law. This recovers an aborted commitment's mass without discarding that commitment.

## Main results

* `Cslib.Probability.PMF.map_optionMap_apply_none`: mapping `Option.map f` leaves the `none`
  probability unchanged.
* `Cslib.Probability.PMF.tsum_some_mul_eq_map`: reindexing a `some`-sum via `Option.map`.
* `Cslib.Probability.PMF.map_option_prod_apply_some`: erasure preserves every successful atom.
* `Cslib.Probability.PMF.ext_prod_option`: the marginal and erased projection determine the law.
* `Cslib.Probability.PMF.exists_some_ne_zero_of_none_lt_one`: mass `< 1` at `none` implies a
  positive `some` outcome.
-/

public section

namespace Cslib.Probability.PMF

open scoped ENNReal

/-- Mapping `Option.map f` over a distribution on `Option α` leaves its `none` probability
unchanged. -/
theorem map_optionMap_apply_none {α β : Type*} (p : PMF (Option α)) (f : α → β) :
    p.map (Option.map f) none = p none := by
  rw [PMF.map_apply, tsum_eq_single none]
  · simp
  · rintro (_ | a) ho
    · exact absurd rfl ho
    · simp

/-- Reindexing an `ℝ≥0∞`-weighted sum over `some` outcomes via `Option.map f` equals the
corresponding `some`-sum under `μ.map (Option.map f)`. -/
theorem tsum_some_mul_eq_map {β γ : Type*} (μ : PMF (Option β)) (f : β → γ) (g : γ → ℝ≥0∞) :
    ∑' b : β, μ (some b) * g (f b) = ∑' c : γ, (μ.map (Option.map f)) (some c) * g c := by
  have h := tsum_map_mul μ (Option.map f) (fun o => o.elim (0 : ℝ≥0∞) g)
  rw [tsum_option_eq, tsum_option_eq] at h
  simpa only [Option.map_none, Option.map_some, Option.elim_none, Option.elim_some,
    mul_zero, zero_add] using h.symm

/-- Erasing the first component only on `none` preserves every successful point mass. -/
theorem map_option_prod_apply_some {α β : Type*} (p : PMF (α × Option β)) (a : α) (b : β) :
    (p.map fun pair => pair.2.map fun b => (pair.1, b)) (some (a, b)) = p (a, some b) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (a, some b)]
  · simp
  · rintro ⟨a', _ | b'⟩ hne
    · simp
    · simp [show ¬(a = a' ∧ b = b') from fun ⟨rfl, rfl⟩ => hne rfl]

/-- A joint law with an optional outcome is determined by its first marginal and the law that
erases the first component on `none`. The finite total mass makes cancellation legitimate. -/
theorem ext_prod_option {α β : Type*} {p q : PMF (α × Option β)}
    (hfst : p.map Prod.fst = q.map Prod.fst)
    (herase : (p.map fun pair => pair.2.map fun b => (pair.1, b)) =
      q.map fun pair => pair.2.map fun b => (pair.1, b)) : p = q := by
  classical
  have hsome (a : α) (b : β) : p (a, some b) = q (a, some b) := by
    simpa only [map_option_prod_apply_some] using congrArg (fun law => law (some (a, b))) herase
  ext ⟨a, b⟩
  cases b with
  | some b => exact hsome a b
  | none =>
    have h := congrArg (fun law => law a) hfst
    simp only [map_fst_apply] at h
    rw [tsum_eq_add_tsum_ite (f := fun b => p (a, b)) none,
      tsum_eq_add_tsum_ite (f := fun b => q (a, b)) none] at h
    have hfinite : (∑' b, if b = none then 0 else q (a, b)) ≠ (⊤ : ℝ≥0∞) := by
      apply ne_top_of_le_ne_top (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)
      calc
        _ ≤ ∑' b, q (a, b) := tsum_le_tsum fun b => by split_ifs <;> simp
        _ = (q.map Prod.fst) a := (map_fst_apply q a).symm
        _ ≤ 1 := PMF.coe_le_one _ _
    apply (ENNReal.add_left_inj hfinite).mp
    convert h using 2 <;> apply tsum_congr <;> intro b <;> cases b <;> simp [hsome]

/-- If an option-valued PMF assigns mass strictly less than `1` to `none`, then some `some x`
has positive probability. -/
theorem exists_some_ne_zero_of_none_lt_one {α : Type*} (p : PMF (Option α))
    (h : p none < 1) : ∃ x : α, p (some x) ≠ 0 := by
  by_contra hall
  push Not at hall
  have hsum : ∑' o, p o = 1 := PMF.tsum_coe p
  rw [tsum_option_eq] at hsum
  simp only [hall, tsum_zero, add_zero] at hsum
  exact h.ne hsum

end Cslib.Probability.PMF
