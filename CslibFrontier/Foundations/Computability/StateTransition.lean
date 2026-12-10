/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Computability/StateTransition.lean`)

public import CslibFrontier.Init
public import Mathlib.Computability.StateTransition

/-!
# Transport and clocked execution for `StateTransition`

When a map `tr : σ₁ → σ₂` commutes with step functions `f₁ : σ₁ → Option σ₁` and
`f₂ : σ₂ → Option σ₂`, i.e., `(f₁ a).map tr = f₂ (tr a)` for every `a`, `tr` is a
`StateTransition.Respects` refinement (`StateTransition.respects_of_map_step`) and commutes with
running to completion (`StateTransition.eval_of_map_step`). A total clock uses the
optional step when one is defined and stays at the last configuration once it halts.

## Main results

* `StateTransition.respects_of_map_step`: a map commuting with step functions is a refinement.
* `StateTransition.eval_of_map_step`: a map commuting with step functions commutes with
  `StateTransition.eval`.
* `StateTransition.EvalsTo.iterate_getD`: total iteration agrees with a successful exact run.
* `StateTransition.iterate_getD_eq_iff_evalsToInTime`: total iteration reaches the clock limit
  or stays at the first halted configuration.
-/

public section

namespace StateTransition

universe u

/-- A map `tr` commuting with step functions (`(f₁ a).map tr = f₂ (tr a)`) is a step-exact
refinement (`StateTransition.Respects`). -/
theorem respects_of_map_step {σ₁ σ₂ : Type*} {f₁ : σ₁ → Option σ₁} {f₂ : σ₂ → Option σ₂}
    {tr : σ₁ → σ₂} (h : ∀ a, (f₁ a).map tr = f₂ (tr a)) :
    Respects f₁ f₂ fun a b => tr a = b := by
  refine fun_respects.2 fun a => ?_
  have ha := h a
  rcases hs : f₁ a with _ | b <;> rw [hs] at ha
  exacts [ha.symm, Relation.TransGen.single ha.symm]

/-- A map `tr` commuting with step functions (`(f₁ a).map tr = f₂ (tr a)`) commutes with
running to completion (`StateTransition.eval`). -/
theorem eval_of_map_step {σ₁ σ₂ : Type u} {f₁ : σ₁ → Option σ₁} {f₂ : σ₂ → Option σ₂}
    {tr : σ₁ → σ₂} (h : ∀ a, (f₁ a).map tr = f₂ (tr a)) (a : σ₁) :
    eval f₂ (tr a) = tr <$> eval f₁ a :=
  tr_eval' f₁ f₂ tr (respects_of_map_step h) a

/-- A successful partial run agrees with the total step that stays put when the partial step is
undefined. Every step before its endpoint is defined. -/
theorem EvalsTo.iterate_getD {σ : Type*} {f : σ → Option σ} {a b : σ}
    (h : EvalsTo f a (some b)) :
    (fun c => (f c).getD c)^[h.steps] a = b ∧
      ∀ i < h.steps, (f ((fun c => (f c).getD c)^[i] a)).isSome := by
  obtain ⟨n, h⟩ := h
  induction n generalizing a with
  | zero => exact ⟨Option.some.inj h, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    change (flip bind f)^[n] (f a) = some b at h
    cases hf : f a with
    | none =>
      rw [hf, Function.iterate_fixed (show (flip bind f) none = none from rfl)] at h
      contradiction
    | some c =>
      obtain ⟨hend, hstep⟩ := ih (a := c) (by simpa only [hf] using h)
      refine ⟨by simpa only [Function.iterate_succ_apply, hf, Option.getD_some] using hend,
        fun i hi => ?_⟩
      cases i with
      | zero => simp [hf]
      | succ i =>
        simpa only [Function.iterate_succ_apply, hf, Option.getD_some] using
          hstep i (Nat.lt_of_succ_lt_succ hi)

/-- The total step that stays put on halting reaches `b` after `t` iterations exactly when a
partial run reaches `b` either in exactly `t` steps or by halting within `t` steps. -/
theorem iterate_getD_eq_iff_evalsToInTime {σ : Type*} {f : σ → Option σ} {a b : σ} {t : ℕ} :
    (fun c => (f c).getD c)^[t] a = b ↔
      ∃ h : EvalsToInTime f a (some b) t, h.steps = t ∨ f b = none := by
  constructor
  · rintro rfl
    induction t generalizing a with
    | zero => exact ⟨.refl f a, .inl rfl⟩
    | succ t ih =>
      rcases hf : f a with _ | c
      · rw [Function.iterate_fixed (f := fun x => (f x).getD x) (by simp [hf])]
        exact ⟨⟨.refl f a, Nat.zero_le _⟩, .inr hf⟩
      · rw [Function.iterate_succ_apply, show (f a).getD a = c from by simp [hf]]
        obtain ⟨hrest, hh⟩ := ih (a := c)
        exact ⟨EvalsToInTime.trans f 1 t a c _ ⟨⟨1, hf⟩, le_rfl⟩ hrest,
          hh.imp (congrArg (· + 1)) id⟩
  · rintro ⟨h, htime | hhalt⟩
    · exact htime ▸ h.toEvalsTo.iterate_getD.1
    · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h.steps_le_m
      rw [hn, Nat.add_comm, Function.iterate_add_apply, h.toEvalsTo.iterate_getD.1]
      exact Function.iterate_fixed (f := fun c => (f c).getD c) (by simp [hhalt]) _

end StateTransition
