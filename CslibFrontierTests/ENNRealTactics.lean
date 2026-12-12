/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Tests for `ennreal_to_nnreal` and `ennreal_to_real`

Consolidated tactic tests for `ennreal_to_nnreal` and `ennreal_to_real`.
-/

set_option linter.privateModule false

/-! ## `ennreal_to_nnreal`: reading finite `ℝ≥0∞` statements in `ℝ≥0` -/
namespace Section_ENNRealToNNReal
namespace CslibFrontierTests.ENNRealToNNReal

open scoped ENNReal NNReal

variable {α ι : Type*}

example : (2 : ℝ≥0∞)⁻¹ + 4⁻¹ = 3 / 4 := by
  ennreal_to_nnreal
  norm_num

example (p : PMF α) (a : α) (h : (p a).toNNReal ≤ 1 / 2) : p a ≤ 1 / 2 := by
  ennreal_to_nnreal
  exact h

example {q k t : ℕ} [NeZero q] [NeZero t] (p : PMF α) (f : ι → PMF α)
    (s : Finset ι) (a : α) (c : ℝ≥0)
    (h1 : p a ≤ ((q : ℝ≥0∞)⁻¹) ^ k) (h2 : p a ≤ (1 : ℝ≥0∞) / (t : ℝ≥0∞))
    (hsum : p a ≤ ∑ i ∈ s, f i a + (c : ℝ≥0∞) * p a)
    (heq : p a = ((2 : ℝ≥0∞) / 3) ^ k) :
    (p a).toNNReal ≤ ((q : ℝ≥0)⁻¹) ^ k ∧ (p a).toNNReal ≤ (1 : ℝ≥0) / t ∧
      (p a).toNNReal ≤ ∑ i ∈ s, (f i a).toNNReal + c * (p a).toNNReal ∧
      (p a).toNNReal = ((2 : ℝ≥0) / 3) ^ k :=
  ⟨by ennreal_to_nnreal using h1, by ennreal_to_nnreal using h2,
    by ennreal_to_nnreal using hsum, by ennreal_to_nnreal using heq⟩

example {q : ℕ} [NeZero q] (p : PMF Bool) (h : p true ≤ (q : ℝ≥0∞)⁻¹) :
    let prob := (p true).toNNReal
    prob ≤ (q : ℝ≥0)⁻¹ := by
  intro prob
  ennreal_to_nnreal [prob] using h

example (p : PMF Bool) (h : p true ≤ 1 / 2) : (p true).toNNReal ≤ 1 / 2 := by
  ennreal_to_nnreal at h
  exact h

/--
error: ennreal_to_nnreal: could not show that
  x + 1
is finite. `finiteness` is left with
  x ≠ ∞
Add the missing fact as a hypothesis, or register it as a `finiteness` rule.
-/
#guard_msgs in
example (x : ℝ≥0∞) : x + 1 ≤ 3 := by ennreal_to_nnreal

/--
error: ennreal_to_nnreal made no progress: no `ℝ≥0∞` relation to transfer and no `toNNReal`
to push (check that every summand under `toNNReal` is known finite).
-/
#guard_msgs (whitespace := lax) in
example (x y : ℝ≥0) (_ : x ≤ y) : x ≤ y := by ennreal_to_nnreal

/--
error: ennreal_to_nnreal: `at *` is not supported; name the hypotheses
-/
#guard_msgs in
example (p : PMF Bool) (h : p true ≤ 1) : (p true).toNNReal ≤ 1 := by
  ennreal_to_nnreal at *

-- `finiteness` runs at a fresh metavariable depth, so unassigned outer metavariables in both
-- `proveNeTop` and `ennreal_to_nnreal_side` are never silently instantiated.
example (p : PMF Bool) : ∃ x : ℝ≥0∞, x ≤ 1 ∧ x = p true := by
  apply Exists.intro
  · constructor
    · fail_if_success ennreal_to_nnreal
      exact PMF.coe_le_one p true
    · rfl

example (p : PMF Bool) : ∃ x : ℝ≥0∞, (x + 1).toNNReal ≤ 2 ∧ x = p true := by
  apply Exists.intro
  · constructor
    · fail_if_success ennreal_to_nnreal
      have hle : p true + 1 ≤ 2 := by
        simpa [one_add_one_eq_two] using add_le_add (PMF.coe_le_one p true) (le_refl (1 : ℝ≥0∞))
      simpa only [ENNReal.toNNReal_ofNat] using ENNReal.toNNReal_mono (by finiteness) hle
    · rfl

-- `NeZero.natCast_ne` discharges `[Fact Nat.Prime]`, `[Fintype] [Nonempty]`, and `ℕ+`.
example {q : ℕ} [Fact q.Prime] [Fintype α] [Nonempty α] (k : ℕ+) (p : PMF Bool)
    (hq : p true ≤ (q : ℝ≥0∞)⁻¹) (hc : p true ≤ (Fintype.card α : ℝ≥0∞)⁻¹)
    (hk : p true ≤ ((k : ℕ) : ℝ≥0∞)⁻¹) :
    (p true).toNNReal ≤ (q : ℝ≥0)⁻¹ ∧ (p true).toNNReal ≤ (Fintype.card α : ℝ≥0)⁻¹ ∧
      (p true).toNNReal ≤ ((k : ℕ) : ℝ≥0)⁻¹ :=
  ⟨by ennreal_to_nnreal using hq, by ennreal_to_nnreal using hc, by ennreal_to_nnreal using hk⟩

-- `(1 : ℝ≥0∞)⁻¹` exercises `1 ≠ 0` without leaving an unassigned type metavariable.
example (p : PMF Bool) (h : p true ≤ (1 : ℝ≥0∞)⁻¹ + 1 / 1) :
    (p true).toNNReal ≤ (1 : ℝ≥0)⁻¹ + 1 / 1 := by
  ennreal_to_nnreal using h

-- Non-canonical `HAdd ℝ≥0∞` is rejected by the fast prover and falls back cleanly.
example : (2 : ℝ≥0∞) ≤ @HAdd.hAdd ℝ≥0∞ ℝ≥0∞ ℝ≥0∞ ⟨fun _ _ => ⊤⟩ 1 1 := by
  fail_if_success ennreal_to_nnreal
  exact le_top

-- Repeated subexpressions and nested/sibling `Finset.sum`/`Finset.prod` binders never leak fvars.
example (f : ι → PMF α) (s t : Finset ι) (a : α) (x : ℝ≥0∞) (hx : x < 1)
    (h : ((∑ i ∈ s, ∏ j ∈ t, (f i a + f j a)) + (∑ i ∈ s, ∏ j ∈ t, (f i a + f j a))) +
      (∑ i ∈ t, f i a) ≤ x) :
    ((∑ i ∈ s, (∏ j ∈ t, (f i a + f j a)).toNNReal) +
      (∑ i ∈ s, (∏ j ∈ t, (f i a + f j a)).toNNReal)) + (∑ i ∈ t, (f i a).toNNReal) ≤
      x.toNNReal := by
  ennreal_to_nnreal using h

-- A local `Membership` instance on `Finset` must not break `Finset.sum` or `Finset.prod` proofs.
example [Membership Nat (Finset Nat)] (s : Finset Nat) (f : Nat → PMF Bool)
    (hsum : ∑ i ∈ s, (f i true).toNNReal ≤ 1)
    (hprod : (@Finset.prod Nat ℝ≥0∞ _ s (fun i => f i true)).toNNReal ≤ 1) :
    @Finset.sum Nat ℝ≥0∞ ENNReal.instAddCommMonoid s (fun i => f i true) ≤ 1 ∧
      @Finset.prod Nat ℝ≥0∞ _ s (fun i => f i true) ≤ 1 :=
  ⟨by ennreal_to_nnreal; exact hsum, by ennreal_to_nnreal; exact hprod⟩

end CslibFrontierTests.ENNRealToNNReal
end Section_ENNRealToNNReal

/-! ## `ennreal_to_real`: reading finite `ℝ≥0∞` statements in `ℝ` -/
namespace Section_ENNRealToReal
namespace CslibFrontierTests.ENNRealToReal

open scoped ENNReal

variable {α β ι : Type*}

/-! ### The goal -/

-- A closed identity: both sides are finite by their shape, and `norm_num` finishes in `ℝ`.
example : (2 : ℝ≥0∞)⁻¹ + 4⁻¹ = 3 / 4 := by
  ennreal_to_real
  norm_num

-- A strict inequality.
example : (1 / 2 : ℝ≥0∞) < 2 / 3 := by
  ennreal_to_real
  norm_num

-- Disequality (`≠`).
example : (1 / 2 : ℝ≥0∞) ≠ 2 / 3 := by
  ennreal_to_real
  norm_num

-- Finite products, real powers, and conditionals under `toReal`.
example (p : ι → PMF α) (x : ι → α) (s : Finset ι) :
    (∏ i ∈ s, p i (x i)).toReal = ∏ i ∈ s, (p i (x i)).toReal := by
  ennreal_to_real

example (p q : PMF α) (a : α) (z : ℝ) :
    ((p a / q a) ^ z).toReal = ((p a).toReal / (q a).toReal) ^ z := by
  ennreal_to_real

example (P : ι → Prop) [DecidablePred P] (p : PMF ι) (s : Finset ι) :
    (∑ i ∈ s, if P i then p i else 0).toReal =
      ∑ i ∈ s, if P i then (p i).toReal else 0 := by
  ennreal_to_real

-- `Set.indicator` under both `∑'` and `∑` (via `indicator_ne_top` and `toReal_indicator`).
example (p : PMF α) (s : Set α) (t : Finset α) :
    (∑' a, s.indicator p a).toReal = ∑' a, s.indicator (fun a => (p a).toReal) a ∧
      (∑ i ∈ t, s.indicator p i).toReal = ∑ i ∈ t, s.indicator (fun i => (p i).toReal) i :=
  ⟨by ennreal_to_real, by ennreal_to_real⟩

-- Quantified nonnegativity hypotheses discharge `ENNReal.ofReal` side conditions under binders.
example (p : PMF α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) (hf1 : ∀ a, p a * ENNReal.ofReal (f a) ≠ ∞) :
    (∑' a, p a * ENNReal.ofReal (f a)).toReal = ∑' a, (p a).toReal * f a := by
  ennreal_to_real

-- A goal that is already real: `toReal` is pushed through `∑'` and `*`.
example (p : PMF α) (f : α → PMF β) (s : Set β) :
    (∑' a, p a * (f a).toOuterMeasure s).toReal =
      ∑' a, (p a).toReal * ((f a).toOuterMeasure s).toReal := by
  ennreal_to_real

/-! ### Hypotheses -/

-- `ENNReal.ofReal ε` becomes `ε` when `0 ≤ ε` is a hypothesis. The tactic is not terminal.
example (p q : PMF α) (s : Set α) {ε : ℝ} (hε : 0 ≤ ε)
    (h₁ : p.toOuterMeasure s ≤ q.toOuterMeasure s + ENNReal.ofReal ε)
    (h₂ : q.toOuterMeasure s ≤ p.toOuterMeasure s + ENNReal.ofReal ε) :
    |(p.toOuterMeasure s).toReal - (q.toOuterMeasure s).toReal| ≤ ε := by
  ennreal_to_real at h₁ h₂
  rw [abs_le]
  constructor <;> linarith

-- A hypothesis `a ≤ b` needs only the upper bound finite: `x` is arbitrary here.
example (x : ℝ≥0∞) (p : PMF α) (a : α) (h : x ≤ 2 * p a) : x.toReal ≤ 2 * (p a).toReal := by
  ennreal_to_real at h
  exact h

-- A disequality hypothesis (or `¬ a = b`) transfers when both sides are finite.
example (p : PMF α) (a : α) (h : p a ≠ 0) : (p a).toReal ≠ 0 := by
  ennreal_to_real using h

example (p : PMF α) (a : α) (h : ¬p a = 0) : (p a).toReal ≠ 0 := by
  ennreal_to_real using h

-- Finite measures work directly via `finiteness`.
example [MeasurableSpace α] (μ ν : MeasureTheory.Measure α) [MeasureTheory.IsFiniteMeasure μ]
    (s : Set α) (h : ν s ≤ μ s) : (ν s).toReal ≤ (μ s).toReal := by
  ennreal_to_real using h

-- One-sided `ENNReal.ofReal r ≤ b` bounds need no `0 ≤ r` premise.
example (p : PMF α) (a : α) (r : ℝ) (h : r ≤ (p a).toReal) : ENNReal.ofReal r ≤ p a := by
  ennreal_to_real using h

example (p : PMF α) (a : α) (r : ℝ) (h : ENNReal.ofReal r ≤ p a) : r ≤ (p a).toReal := by
  ennreal_to_real using h

-- Strict `<` with `ENNReal.ofReal` on the RHS needs no `0 ≤ r` (and hyp needs no `a ≠ ∞`).
example (p : PMF α) (a : α) (r : ℝ) (h : (p a).toReal < r) : p a < ENNReal.ofReal r := by
  ennreal_to_real using h

example (x : ℝ≥0∞) (r : ℝ) (h : x < ENNReal.ofReal r) : x.toReal < r := by
  ennreal_to_real using h

-- Without `0 ≤ x`, both hypothesis and goal preserve `(ENNReal.ofReal x).toReal < y` losslessly.
example (x y : ℝ) (h : ENNReal.ofReal x < ENNReal.ofReal y) :
    ENNReal.ofReal x < ENNReal.ofReal y := by
  ennreal_to_real using h

-- A strict hypothesis, with a bound `δ : ℝ≥0`.
example (p : PMF α) (s t : Set α) (δ : NNReal) (h : p.toOuterMeasure s + δ < p.toOuterMeasure t) :
    (p.toOuterMeasure s).toReal + δ < (p.toOuterMeasure t).toReal := by
  ennreal_to_real at h
  exact h

/-! ### `using` -/

-- The usual shape: an `ℝ≥0∞` bound read as a real one.
example (p q : PMF α) (s : Set α) {ε : ℝ} (hε : 0 ≤ ε)
    (h : p.toOuterMeasure s ≤ q.toOuterMeasure s + ENNReal.ofReal ε) :
    (p.toOuterMeasure s).toReal ≤ (q.toOuterMeasure s).toReal + ε := by
  ennreal_to_real using h

-- A finite sum.
example {k : ℕ} (p : PMF α) (q : Fin k → PMF α) (s : Set α) (t : Fin k → Set α)
    (h : p.toOuterMeasure s ≤ ∑ i, (q i).toOuterMeasure (t i)) :
    (p.toOuterMeasure s).toReal ≤ ∑ i, ((q i).toOuterMeasure (t i)).toReal := by
  ennreal_to_real using h

-- From `ℝ` to `ℝ≥0∞`: the goal is transferred, and the real fact closes it.
example (p : PMF α) (s : Set α) {ε : ℝ} (hε : 0 ≤ ε) (h : (p.toOuterMeasure s).toReal ≤ ε) :
    p.toOuterMeasure s ≤ ENNReal.ofReal ε := by
  ennreal_to_real using h

-- The term after `using` is elaborated on its own, so a bound that the goal would otherwise
-- determine is given explicitly (`b := ENNReal.ofReal ε` here).
example (p : PMF α) (s : Set α) {ε : ℝ} (hε : 0 ≤ ε)
    (bound : ∀ b : ℝ≥0∞, (∀ a, p a ≤ b) → p.toOuterMeasure s ≤ b + b)
    (h : ∀ a, (p a).toReal ≤ ε) : (p.toOuterMeasure s).toReal ≤ ε + ε := by
  ennreal_to_real using bound (ENNReal.ofReal ε) fun a => by ennreal_to_real using h a

/-! ### Side conditions that are not found stay visible -/

-- Truncated subtraction is rewritten when `b ≤ a` is a hypothesis.
example (p : PMF α) (a : α) (x : ℝ≥0∞) (hx : x ≤ 1) (h : p a ≤ 1 - x) :
    (p a).toReal ≤ 1 - x.toReal := by
  ennreal_to_real using h

-- The hypothesis may be about `ℝ≥0`, as for a success probability `c`.
example (p : PMF α) (a : α) (c : NNReal) (hc : c ≤ 1) (k : ℕ) (h : p a ≤ (1 - (c : ℝ≥0∞)) ^ k) :
    (p a).toReal ≤ (1 - (c : ℝ)) ^ k := by
  ennreal_to_real using h

-- Truncated subtraction discharges `≤ 1` for probabilities, powers of `1 - x`, `ENNReal.ofReal`,
-- and closed numeric bounds; without `r ≤ 1`, `(1 - ENNReal.ofReal r).toReal` stays visible.
example (p : PMF α) (a : α) (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (1 - p a).toReal = 1 - (p a).toReal ∧
      (1 - (1 - p a) ^ k).toReal = 1 - (1 - (p a).toReal) ^ k ∧
      (1 - ENNReal.ofReal r).toReal = 1 - r ∧ (1 - ENNReal.ofReal (1 / 200)).toReal = 1 - 1 / 200 ∧
      (ENNReal.ofReal (1 - 1 / 4)).toReal = 1 - 1 / 4 ∧ (1 - (1 / 2 : ℝ≥0∞)).toReal = 1 - 1 / 2 :=
  ⟨by ennreal_to_real, by ennreal_to_real, by ennreal_to_real, by ennreal_to_real,
    by ennreal_to_real, by ennreal_to_real⟩

example (p : PMF α) (a : α) (r : ℝ) (_hr0 : 0 ≤ r) (h : p a ≤ 2 * (1 - ENNReal.ofReal r)) :
    (p a).toReal ≤ 2 * (1 - ENNReal.ofReal r).toReal := by
  ennreal_to_real at h
  exact h

-- Without it, `(1 - x).toReal` is left as it is.
example (p : PMF α) (a : α) (x : ℝ≥0∞) (h : p a ≤ 2 * (1 - x)) :
    (p a).toReal ≤ 2 * (1 - x).toReal := by
  ennreal_to_real at h
  exact h

-- `ENNReal.ofReal r` without `0 ≤ r` is left as it is.
example (p : PMF α) (a : α) (r : ℝ) (h : p a ≤ 2 * ENNReal.ofReal r) :
    (p a).toReal ≤ 2 * (ENNReal.ofReal r).toReal := by
  ennreal_to_real at h
  exact h

-- Under `∑'` each term must be finite by its shape. A probability of a bind is; the `∑'` it
-- unfolds to is not. So push `toReal` through the outer sum first, then unfold the inner one.
example (p : PMF α) (f : α → PMF β) (g : β → PMF Bool) :
    (∑' a, p a * ((f a).bind g).toOuterMeasure {true}).toReal =
      ∑' a, (p a).toReal * ∑' b, (f a b).toReal * ((g b).toOuterMeasure {true}).toReal := by
  ennreal_to_real
  simp only [PMF.toOuterMeasure_bind_apply]
  ennreal_to_real

/-! ### Failures -/

/--
error: ennreal_to_real: could not show that
  x * p a + 1
is finite. `finiteness` is left with
  x * p a ≠ ∞
Add the missing fact as a hypothesis, or register it as a `finiteness` rule.
-/
#guard_msgs in
example (x : ℝ≥0∞) (p : PMF α) (a : α) : x * p a + 1 ≤ 3 := by
  ennreal_to_real

-- With the missing fact as a hypothesis, the same call succeeds.
example (x : ℝ≥0∞) (hx : x ≠ ∞) (p : PMF α) (a : α) (h : 3 ≤ x * p a + 1) :
    3 ≤ x.toReal * (p a).toReal + 1 := by
  ennreal_to_real using h

-- A real sum under `toReal` that cannot be split: the error names the summand.
/--
error: ennreal_to_real: could not show that
  x + 1
is finite. `finiteness` is left with
  x ≠ ∞
Add the missing fact as a hypothesis, or register it as a `finiteness` rule.
-/
#guard_msgs in
example (x : ℝ≥0∞) : (x + 1).toReal = x.toReal + 1 := by
  ennreal_to_real

/--
error: ennreal_to_real made no progress: no `ℝ≥0∞` relation to transfer and no `toReal` to push.
A `toReal` stays in place when its side condition is not found:
`(a - b).toReal` needs `b ≤ a`, and `(ENNReal.ofReal r).toReal` needs `0 ≤ r`.
-/
#guard_msgs in
example (x y : ℝ) (h : x ≤ y) : x ≤ y := by
  ennreal_to_real

/-- error: ennreal_to_real: `at *` is not supported; name the hypotheses -/
#guard_msgs in
example (x y : ℝ≥0∞) (h : x ≤ y) : x ≤ y := by
  ennreal_to_real at *

-- Boundary check: `h : x ≠ 0` needs `x ≠ ∞`, because `∞ ≠ 0` while `∞.toReal = 0`.
/--
error: ennreal_to_real: could not show that
  x
is finite. `finiteness` is left with
  x ≠ ∞
Add the missing fact as a hypothesis, or register it as a `finiteness` rule.
-/
#guard_msgs in
example (x : ℝ≥0∞) (h : x ≠ 0) : x.toReal ≠ 0 := by
  ennreal_to_real at h

-- Boundary check: `Set.indicator` still requires the underlying value to be finite.
/--
error: ennreal_to_real: could not show that
  s.indicator f a + 1
is finite. `finiteness` is left with
  s.indicator f a ≠ ∞
Add the missing fact as a hypothesis, or register it as a `finiteness` rule.
-/
#guard_msgs in
example (s : Set α) (f : α → ℝ≥0∞) (a : α) : s.indicator f a + 1 ≤ 3 := by
  ennreal_to_real

end CslibFrontierTests.ENNRealToReal
end Section_ENNRealToReal
