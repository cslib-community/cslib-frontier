/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine

/-!
# Compositional run records for query machines

`Turing.QueryMachine.Runs` packages a non-halted segment of a `QueryMachine` execution together
with its accumulated emitted bits and an invariant holding on every visited state, allowing
multi-phase logspace query machines to be verified compositionally by gluing single steps and
sub-runs.

## Main definitions

* `Turing.QueryMachine.Runs`: non-halted query-machine run segment with exact emitted word and
  visited-state invariant.

## Main results

* `Turing.QueryMachine.Runs.refl`, `Turing.QueryMachine.Runs.step`,
  `Turing.QueryMachine.Runs.trans`: reflexivity, single-step construction, and sequential
  composition of query-machine runs.
* `Turing.QueryMachine.Runs.outputFrom_eq`, `Turing.QueryMachine.Runs.output_eq`: extracting the
  emitted machine output from a completed run with empty finish word.
-/

public section

namespace Turing.QueryMachine

/-- `Runs M w s₁ s₂ T out B`: starting from `s₁`, the query machine `M` executes `T` non-halted
steps on `w`, arrives at `s₂`, emits `out`, and keeps every visited state inside `B`. -/
structure Runs {σ : Type*} (M : QueryMachine σ) (w : List Bool)
    (s₁ s₂ : σ) (T : ℕ) (out : List Bool) (B : σ → Prop) : Prop where
  /-- State reached after `T` steps from `s₁`. -/
  run_eq : M.runFrom w s₁ T = s₂
  /-- None of the `T` executed steps starts from a halted state. -/
  not_halted : ∀ t < T, M.halted (M.runFrom w s₁ t) = false
  /-- Concatenation of the words emitted during the `T` steps. -/
  emit_eq : ((List.range T).map fun i =>
      M.emit (M.runFrom w s₁ i, M.read w (M.runFrom w s₁ i))).flatten = out
  /-- Invariant satisfied by every state visited during the segment, including `s₁` and `s₂`. -/
  bound : ∀ t ≤ T, B (M.runFrom w s₁ t)

/-- Zero-step run from any state satisfying `B`. -/
theorem Runs.refl {σ : Type*} {M : QueryMachine σ} {w : List Bool} {s : σ}
    {B : σ → Prop} (hs : B s) : Runs M w s s 0 [] B where
  run_eq := rfl
  not_halted _ ht := absurd ht (Nat.not_lt_zero _)
  emit_eq := rfl
  bound t ht := by rw [Nat.le_zero.mp ht]; exact hs

/-- Single non-halted step of a query machine. -/
theorem Runs.step {σ : Type*} {M : QueryMachine σ} {w : List Bool} {s s' : σ}
    {B : σ → Prop} (hnh : M.halted s = false) (hnext : M.next (s, M.read w s) = s')
    (hs : B s) (hs' : B s') :
    Runs M w s s' 1 (M.emit (s, M.read w s)) B where
  run_eq := by
    rw [runFrom_succ, runFrom_zero, QueryMachine.step, hnh]
    simpa only [Bool.false_eq_true, ↓reduceIte] using hnext
  not_halted t ht := by
    have h0 : t = 0 := by omega
    subst h0; exact hnh
  emit_eq := by simp only [List.range_one, List.map_singleton, List.flatten_singleton]; rfl
  bound t ht := by
    rcases Nat.eq_zero_or_pos t with rfl | hpos
    · exact hs
    · have h1 : t = 1 := by omega
      subst h1
      rw [runFrom_succ, runFrom_zero, QueryMachine.step, hnh]
      simpa only [Bool.false_eq_true, ↓reduceIte, hnext] using hs'

/-- Sequential composition of two compatible query-machine run segments. -/
theorem Runs.trans {σ : Type*} {M : QueryMachine σ} {w : List Bool}
    {s₁ s₂ s₃ : σ} {T₁ T₂ : ℕ} {out₁ out₂ : List Bool} {B : σ → Prop}
    (h₁ : Runs M w s₁ s₂ T₁ out₁ B) (h₂ : Runs M w s₂ s₃ T₂ out₂ B) :
    Runs M w s₁ s₃ (T₁ + T₂) (out₁ ++ out₂) B where
  run_eq := by rw [runFrom_add, h₁.run_eq, h₂.run_eq]
  not_halted t ht := by
    by_cases hlt : t < T₁
    · exact h₁.not_halted t hlt
    · have hteq : t = T₁ + (t - T₁) := by omega
      rw [hteq, runFrom_add, h₁.run_eq]
      exact h₂.not_halted (t - T₁) (by omega)
  emit_eq := by
    rw [List.range_add, List.map_append, List.flatten_append, h₁.emit_eq, List.map_map]
    congr 1
    have hmap : ((List.range T₂).map ((fun i =>
        M.emit (M.runFrom w s₁ i, M.read w (M.runFrom w s₁ i))) ∘ (T₁ + ·))) =
        (List.range T₂).map fun i =>
          M.emit (M.runFrom w s₂ i, M.read w (M.runFrom w s₂ i)) := by
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply, runFrom_add, h₁.run_eq]
    rw [hmap, h₂.emit_eq]
  bound t ht := by
    by_cases hle : t ≤ T₁
    · exact h₁.bound t hle
    · have hteq : t = T₁ + (t - T₁) := by omega
      rw [hteq, runFrom_add, h₁.run_eq]
      exact h₂.bound (t - T₁) (by omega)

/-- Transport a run along an equality of emitted bit lists. -/
theorem Runs.of_emit_eq {σ : Type*} {M : QueryMachine σ} {w : List Bool}
    {s₁ s₂ : σ} {T : ℕ} {out out' : List Bool} {B : σ → Prop}
    (h : Runs M w s₁ s₂ T out B) (hout : out = out') :
    Runs M w s₁ s₂ T out' B :=
  hout ▸ h

/-- Single non-halted step with an explicit emitted word. -/
theorem Runs.step_of_emit {σ : Type*} {M : QueryMachine σ} {w : List Bool} {s s' : σ}
    {out : List Bool} {B : σ → Prop} (hnh : M.halted s = false)
    (hnext : M.next (s, M.read w s) = s') (hemit : M.emit (s, M.read w s) = out)
    (hs : B s) (hs' : B s') :
    Runs M w s s' 1 out B :=
  (Runs.step hnh hnext hs hs').of_emit_eq hemit

/-- Bounded `n`-step run obtained by chaining single steps along a state trajectory `st`. -/
theorem Runs.iterate {σ : Type*} {M : QueryMachine σ} {w : List Bool} {B : σ → Prop}
    (st : ℕ → σ) (emitStep : ℕ → List Bool) (n : ℕ)
    (hB : ∀ k ≤ n, B (st k))
    (hstep : ∀ k < n, M.halted (st k) = false ∧ M.next (st k, M.read w (st k)) = st (k + 1) ∧
      M.emit (st k, M.read w (st k)) = emitStep k) :
    Runs M w (st 0) (st n) n ((List.range n).map emitStep).flatten B := by
  induction n with
  | zero => exact Runs.refl (hB 0 le_rfl)
  | succ k ih =>
    have hprev := ih (fun j hj => hB j (Nat.le_succ_of_le hj))
      (fun j hj => hstep j (Nat.lt_succ_of_lt hj))
    obtain ⟨hnh, hnext, hemit⟩ := hstep k (Nat.lt_succ_self k)
    refine (hprev.trans (Runs.step_of_emit hnh hnext hemit (hB k (Nat.le_succ k))
      (hB (k + 1) le_rfl))).of_emit_eq ?_
    rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton]

/-- A run from `s₁` to `s₂` with empty finish word produces `M.outputFrom w s₁ T = out`. -/
theorem Runs.outputFrom_eq {σ : Type*} {M : QueryMachine σ} {w : List Bool}
    {s₁ s₂ : σ} {T : ℕ} {out : List Bool} {B : σ → Prop}
    (h : Runs M w s₁ s₂ T out B) (hfin : M.finish s₂ = []) :
    M.outputFrom w s₁ T = out := by
  have hpre : ∀ i < T, ({ M with init := s₁ } : QueryMachine σ).halted
      (({ M with init := s₁ } : QueryMachine σ).run w i) = false := h.not_halted
  rw [outputFrom, output_eq_of_not_halted _ _ hpre]
  change ((List.range T).map fun i =>
      M.emit (M.runFrom w s₁ i, M.read w (M.runFrom w s₁ i))).flatten ++
      M.finish (M.runFrom w s₁ T) = out
  rw [h.emit_eq, h.run_eq, hfin, List.append_nil]

/-- A run from `M.init` to `s₂` with empty finish word produces `M.output w T = out`. -/
theorem Runs.output_eq {σ : Type*} {M : QueryMachine σ} {w : List Bool}
    {s₂ : σ} {T : ℕ} {out : List Bool} {B : σ → Prop}
    (h : Runs M w M.init s₂ T out B) (hfin : M.finish s₂ = []) :
    M.output w T = out :=
  h.outputFrom_eq hfin

end Turing.QueryMachine
