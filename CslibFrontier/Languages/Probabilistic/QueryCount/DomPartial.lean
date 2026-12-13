/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.Probabilistic.QueryCount.Expected
public import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Languages.Probabilistic.Retry
import CslibFrontier.Probability.Option

/-!
# Partial `Option`-Program Domination and Short-Circuiting Finite Tuples

Generic `OracleComp` domination laws and finite-tuple combinators for aborting (`Option`-valued)
oracle programs coupled against total envelope programs.

## Main definitions

* `Cslib.OracleComp.DomPartial`: pointwise `some`-outcome sub-probability and `factor`-scaled
  expected-cost domination of a partial `Option`-valued program by a total envelope program.
* `Cslib.OracleComp.piOption`: short-circuiting `Option`-propagating tuple sampler over `Fin m`.

## Main results

* `Cslib.OracleComp.DomPartial.pure`, `Cslib.OracleComp.DomPartial.mem_support_evalWith_of_some`,
  `Cslib.OracleComp.DomPartial.bind_elim`, `Cslib.OracleComp.DomPartial.map`: unit, `evalWith`
  support transfer, `evalWith`-support-guarded bind, and `Option.map` laws.
* `Cslib.OracleComp.mem_supportWith_piOption_iff`, `Cslib.OracleComp.queriesSatisfy_piOption`,
  `Cslib.OracleComp.evalWith_piOption_none_le`, `Cslib.OracleComp.piOption_pure_some`,
  `Cslib.OracleComp.piOption_eq_pure_none_of_pure`, `Cslib.OracleComp.domPartial_piOption`:
  `some`-outcome support characterization, query containment, failure union bound, pure reductions,
  and `DomPartial` coupling for `piOption`.
-/

public section

open scoped ENNReal

namespace Cslib.OracleComp

open Cslib.Probability

universe u u₁ u₂ v

section DomPartial

variable {ι₁ : Type u₁} {ι₂ : Type u₂} {α β : Type v}
  {spec₁ : OracleSpec.{u₁, v} ι₁} {spec₂ : OracleSpec.{u₂, v} ι₂}

/-- Sub-probability and `factor`-scaled expected-cost domination of a partial `Option`-valued
oracle computation `p` by a total envelope computation `q`. -/
structure DomPartial (h₁ : (r : ι₁) → PMF (spec₁ r)) (cost₁ : ι₁ → ℝ≥0∞)
    (h₂ : (r : ι₂) → PMF (spec₂ r)) (cost₂ : ι₂ → ℝ≥0∞) (factor : ℝ≥0∞)
    (p : OracleComp spec₁ (Option α)) (q : OracleComp spec₂ α) : Prop where
  /-- Every `some a` outcome of `p` has probability at most `q`'s probability of `a`. -/
  eval_some_le : ∀ a : α, evalWith h₁ p (some a) ≤ evalWith h₂ q a
  /-- Expected cost of `p` is at most `factor` times the expected cost of `q`. -/
  cost_le : expectedCost h₁ cost₁ p ≤ factor * expectedCost h₂ cost₂ q

variable {h₁ : (r : ι₁) → PMF (spec₁ r)} {cost₁ : ι₁ → ℝ≥0∞}
  {h₂ : (r : ι₂) → PMF (spec₂ r)} {cost₂ : ι₂ → ℝ≥0∞} {factor : ℝ≥0∞}

/-- Returning `some a` is dominated by returning `a` for every `factor : ℝ≥0∞`. -/
theorem DomPartial.pure (h₁ : (r : ι₁) → PMF (spec₁ r)) (cost₁ : ι₁ → ℝ≥0∞)
    (h₂ : (r : ι₂) → PMF (spec₂ r)) (cost₂ : ι₂ → ℝ≥0∞) (factor : ℝ≥0∞) (a : α) :
    DomPartial h₁ cost₁ h₂ cost₂ factor (Pure.pure (some a)) (Pure.pure a) where
  eval_some_le x := by classical simp only [evalWith_pure, PMF.pure_apply, Option.some.injEq]; rfl
  cost_le := by simp only [expectedCost_pure, mul_zero]; rfl

/-- Any `some a` outcome in `(evalWith h₁ p).support` lies in `(evalWith h₂ q).support` whenever
`p` is `DomPartial`-dominated by `q`. -/
theorem DomPartial.mem_support_evalWith_of_some {p : OracleComp spec₁ (Option α)}
    {q : OracleComp spec₂ α} (hpq : DomPartial h₁ cost₁ h₂ cost₂ factor p q) {a : α}
    (ha : some a ∈ (evalWith h₁ p).support) : a ∈ (evalWith h₂ q).support :=
  (PMF.mem_support_iff _ _).mpr fun h0 =>
    (PMF.mem_support_iff _ _).mp ha (le_antisymm ((hpq.eval_some_le a).trans_eq h0) zero_le)

/-- Compositional bind law for `DomPartial` along `Option.elim (pure none) fp`, guarded on the
positive-probability support `(evalWith h₁ p).support`. -/
theorem DomPartial.bind_elim {p : OracleComp spec₁ (Option α)} {q : OracleComp spec₂ α}
    {fp : α → OracleComp spec₁ (Option β)} {fq : α → OracleComp spec₂ β}
    (hpq : DomPartial h₁ cost₁ h₂ cost₂ factor p q)
    (hf : ∀ a : α, some a ∈ (evalWith h₁ p).support →
      DomPartial h₁ cost₁ h₂ cost₂ factor (fp a) (fq a)) :
    DomPartial h₁ cost₁ h₂ cost₂ factor
      (p >>= fun o => o.elim (Pure.pure none) fp) (q >>= fq) where
  eval_some_le b := by
    rw [evalWith_bind, evalWith_bind, PMF.bind_apply, PMF.bind_apply, tsum_option_eq]
    simp only [Option.elim_none, Option.elim_some, evalWith_pure, PMF.pure_apply,
      reduceCtorEq, ↓reduceIte, mul_zero, zero_add]
    refine tsum_le_tsum fun a => ?_
    rcases eq_or_ne (evalWith h₁ p (some a)) 0 with hp0 | hp0
    · rw [hp0, zero_mul]; exact zero_le
    · exact mul_le_mul' (hpq.eval_some_le a)
        ((hf a ((PMF.mem_support_iff _ _).mpr hp0)).eval_some_le b)
  cost_le := by
    rw [expectedCost_bind, expectedCost_bind, mul_add, ← ENNReal.tsum_mul_left]
    refine add_le_add hpq.cost_le ?_
    rw [tsum_option_eq]
    simp only [Option.elim_none, Option.elim_some, expectedCost_pure, mul_zero, zero_add]
    refine tsum_le_tsum fun a => ?_
    rcases eq_or_ne (evalWith h₁ p (some a)) 0 with hp0 | hp0
    · rw [hp0, zero_mul]; exact zero_le
    · rw [← mul_left_comm]
      exact mul_le_mul' (hpq.eval_some_le a)
        (hf a ((PMF.mem_support_iff _ _).mpr hp0)).cost_le

/-- Post-composing a dominated partial program with `Option.map f` is dominated by `f <$> q`. -/
theorem DomPartial.map {p : OracleComp spec₁ (Option α)} {q : OracleComp spec₂ α}
    (f : α → β) (hpq : DomPartial h₁ cost₁ h₂ cost₂ factor p q) :
    DomPartial h₁ cost₁ h₂ cost₂ factor (Option.map f <$> p) (f <$> q) := by
  have h1 : (Option.map f <$> p) =
      (p >>= fun o => o.elim (Pure.pure none) fun a => Pure.pure (some (f a))) := by
    rw [← bind_pure_comp]
    exact congrArg (p >>= ·) (funext fun o => by cases o <;> rfl)
  rw [h1, ← bind_pure_comp]
  exact hpq.bind_elim fun a _ => DomPartial.pure h₁ cost₁ h₂ cost₂ factor (f a)

end DomPartial

section PiOption

variable {ι : Type u} {spec : OracleSpec.{u, v} ι}

/-- Short-circuiting `Option`-propagating tuple sampler over `Fin m`. -/
@[expose]
def piOption :
    {m : ℕ} → {β : Fin m → Type v} →
      ((i : Fin m) → OracleComp spec (Option (β i))) →
      OracleComp spec (Option ((i : Fin m) → β i))
  | 0, _, _ => pure (some fun i => i.elim0)
  | _ + 1, _, programs => do
    let o0 ← programs 0
    o0.elim (pure none) fun a0 => Option.map (Fin.cons a0) <$> piOption (fun j => programs j.succ)

/-- A successful `some f` outcome lies in `supportWith possible (piOption programs)` iff every
coordinate `some (f i)` lies in `supportWith possible (programs i)`. -/
theorem mem_supportWith_piOption_iff (possible : (r : ι) → Set (spec r)) :
    ∀ {m : ℕ} {β : Fin m → Type v} {programs : (i : Fin m) → OracleComp spec (Option (β i))}
      {f : (i : Fin m) → β i},
      some f ∈ supportWith possible (piOption programs) ↔
        ∀ i : Fin m, some (f i) ∈ supportWith possible (programs i)
  | 0, _, _, _ => by
    simp only [piOption, supportWith_pure, Set.mem_singleton_iff, Option.some.injEq]
    exact ⟨fun _ i => i.elim0, fun _ => Subsingleton.elim _ _⟩
  | _ + 1, _, programs, f => by
    dsimp only [piOption]
    constructor
    · intro hf i
      obtain ⟨o0, ho0, hrest⟩ := mem_supportWith_bind_iff.mp hf
      cases o0 with
      | none => exact absurd (eq_of_mem_supportWith_pure hrest) (by simp)
      | some a0 =>
        obtain ⟨orest, horest, hmap⟩ := mem_supportWith_map_iff.mp hrest
        cases orest with
        | none => simp at hmap
        | some rest =>
          obtain rfl : Fin.cons a0 rest = f := Option.some.inj hmap
          exact Fin.cases ho0 (fun j => (mem_supportWith_piOption_iff possible).mp horest j) i
    · intro hall
      refine mem_supportWith_bind_iff.mpr ⟨some (f 0), hall 0, ?_⟩
      refine mem_supportWith_map_iff.mpr ⟨some (Fin.tail f),
        (mem_supportWith_piOption_iff possible).mpr fun j => hall j.succ, ?_⟩
      exact congrArg some (Fin.cons_self_tail f)

/-- `QueriesSatisfy` lifts coordinatewise through `piOption`. -/
theorem queriesSatisfy_piOption {P : ι → Prop} :
    ∀ {m : ℕ} {β : Fin m → Type v} {programs : (i : Fin m) → OracleComp spec (Option (β i))},
      (∀ i : Fin m, QueriesSatisfy P (programs i)) → QueriesSatisfy P (piOption programs)
  | 0, _, _, _ => QueriesSatisfy.pure _
  | _ + 1, _, _, hprog => (hprog 0).bind fun
    | none => QueriesSatisfy.pure _
    | some _ => (queriesSatisfy_map_iff _ _).mpr (queriesSatisfy_piOption fun j => hprog j.succ)

/-- Union bound for `piOption`: the probability of returning `none` is at most the sum of the
coordinate failure probabilities. -/
theorem evalWith_piOption_none_le (h : (r : ι) → PMF (spec r)) :
    ∀ {m : ℕ} {β : Fin m → Type v} (programs : (i : Fin m) → OracleComp spec (Option (β i))),
      evalWith h (piOption programs) none ≤ ∑ i : Fin m, evalWith h (programs i) none
  | 0, _, _ => by simp [piOption]
  | _ + 1, _, programs => by
    dsimp only [piOption]; rw [Fin.sum_univ_succ]
    refine evalWith_bind_elim_none_le h (programs 0) _ fun a0 _ => ?_
    rw [evalWith_map_option_none]
    exact evalWith_piOption_none_le h fun j => programs j.succ

/-- Running `piOption` on a tuple of `pure (some _)` computations returns `pure (some row)`. -/
theorem piOption_pure_some {m : ℕ} {β : Fin m → Type v} (row : (i : Fin m) → β i) :
    piOption (spec := spec) (fun i => pure (some (row i))) = pure (some row) := by
  induction m with
  | zero => exact congrArg (pure ∘ some) (Subsingleton.elim _ _)
  | succ m ih =>
    dsimp only [piOption]
    rw [pure_bind, Option.elim_some, ih (fun j => row j.succ), map_pure]
    exact congrArg (pure ∘ some) (Fin.cons_self_tail row)

/-- If every coordinate strictly before `i₀` is pure (`pure o`) and coordinate `i₀` returns
`pure none`, then `piOption programs = pure none` regardless of later coordinates. -/
theorem piOption_eq_pure_none_of_pure :
    ∀ {m : ℕ} {β : Fin m → Type v} {programs : (i : Fin m) → OracleComp spec (Option (β i))}
      (i₀ : Fin m),
      (∀ i : Fin m, i < i₀ → ∃ o, programs i = pure o) →
      programs i₀ = pure none →
      piOption programs = pure none
  | 0, _, _, i₀, _, _ => i₀.elim0
  | _ + 1, _, programs, i₀, hlt, hi0 => by
    dsimp only [piOption]
    cases i₀ using Fin.cases with
    | zero => rw [hi0, pure_bind, Option.elim_none]
    | succ j =>
      obtain ⟨o0, ho0⟩ := hlt 0 (Fin.succ_pos j)
      rw [ho0, pure_bind]
      cases o0 with
      | none => rfl
      | some _ =>
        rw [Option.elim_some,
          piOption_eq_pure_none_of_pure j
            (fun k hk => hlt k.succ (Fin.succ_lt_succ_iff.mpr hk)) hi0,
          map_pure]
        rfl

end PiOption

/-- Coordinatewise `DomPartial` lifts from `Fin m` coordinates to `piOption` vs `OracleComp.pi`. -/
theorem domPartial_piOption {ι₁ : Type u₁} {ι₂ : Type u₂}
    {spec₁ : OracleSpec.{u₁, v} ι₁} {spec₂ : OracleSpec.{u₂, v} ι₂}
    {h₁ : (r : ι₁) → PMF (spec₁ r)} {cost₁ : ι₁ → ℝ≥0∞}
    {h₂ : (r : ι₂) → PMF (spec₂ r)} {cost₂ : ι₂ → ℝ≥0∞} {factor : ℝ≥0∞} :
    ∀ {m : ℕ} {β : Fin m → Type v}
      {ps : (i : Fin m) → OracleComp spec₁ (Option (β i))}
      {qs : (i : Fin m) → OracleComp spec₂ (β i)},
      (∀ i : Fin m, DomPartial h₁ cost₁ h₂ cost₂ factor (ps i) (qs i)) →
      DomPartial h₁ cost₁ h₂ cost₂ factor (piOption ps) (pi qs)
  | 0, _, _, _, _ => DomPartial.pure h₁ cost₁ h₂ cost₂ factor _
  | _ + 1, _, ps, qs, hdom => by
    dsimp only [piOption]; rw [pi_succ]
    exact (hdom 0).bind_elim fun a0 _ =>
      (domPartial_piOption fun j => hdom j.succ).map (Fin.cons a0)

end Cslib.OracleComp
