/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.FormalComplexityMeasure
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Razborov's submodular formal complexity measure barrier

A *real formal complexity measure* (`RealFormalComplexityMeasure`) assigns a nonnegative real
number to each Boolean function on `n` bits, bounds positive and negative input literals by `1`,
and is subadditive under conjunction and disjunction. Every integer `FormalComplexityMeasure`
embeds into `RealFormalComplexityMeasure` via `FormalComplexityMeasure.toReal`, and every
`RealFormalComplexityMeasure` lower-bounds constant-free De Morgan formula leaf size
(`RealFormalComplexityMeasure.le_leafSize`).

A complexity measure `μ` is *submodular* (`IsSubmodular`) when
`μ(f ∧ g) + μ(f ∨ g) ≤ μ(f) + μ(g)` for all Boolean functions `f` and `g`. Examples include
nonnegative modular truth-table weights and nonnegative directed cut functions on `{0, 1} ^ n`.
Razborov [Razborov1992Submodular] proved that **every submodular formal complexity
measure on `n ≥ 1` variables is bounded above by `O(n)` on every Boolean function** (see also
Kushilevitz's averaging proof in [Jukna, Section 6.6, Theorem 6.18][Jukna2012]), so submodular
formal complexity measures cannot establish superlinear (`ω(n)`) formula leaf-size lower bounds.

## Proof overview

1. **Telescoping inductive average bound (`sum_measure_le`):**
   Splitting `BooleanFunction (n + 1)` into pairs `(g₀, g₁)` along input `0` and applying
   submodularity four times—to `(g₀, x₀)`, `(g₁, ¬x₀)`, `(g₀ ∨ x₀, g₁ ∨ ¬x₀)`, and
   `(g₀ ∧ x₀, g₁ ∧ ¬x₀)`—yields
   `μ(join(g₀, g₁)) + μ(join(g₁, g₀)) + μ(false) + μ(true) ≤ μ(g₀) + μ(g₁) + 2`.
   Summing over all `(g₀, g₁)` cancels `μ(false) + μ(true)` identically at the base step `0 → 1`,
   giving `∑ f : BooleanFunction 1, μ(f) ≤ 4`, and inductively yields
   `∑ f : BooleanFunction n, μ(f) ≤ 2 ^ (2 ^ n) * n` for all `n ≥ 1`.
2. **Worst-case `4 n` ceiling (`measure_le_four_mul`):**
   Decomposing `f = (¬(f ⊕ g) ∧ g) ∨ ((f ⊕ g) ∧ ¬g)` (`le_four_terms`) and summing over all
   `g : BooleanFunction n` via the involutions `¬·`, `f ⊕ ·`, and `¬(f ⊕ ·)` bounds
   `2 ^ (2 ^ n) * μ(f) ≤ 4 * ∑ g, μ(g)` for *every* real formal complexity measure `μ`. Combining
   with step 1 gives `μ(f) ≤ 4 * n` for every `f` when `n ≥ 1`, and
   `μ(f) ≤ 4 * n + μ(false) + μ(true)` for all `n : ℕ` (at `n = 0` literal axioms are vacuous, so
   constant weights can be arbitrary).

## Main definitions

* `Cslib.Circuits.Boolean.RealFormalComplexityMeasure`: nonnegative real-valued formal complexity
  measures on `BooleanFunction n`.
* `Cslib.Circuits.Boolean.FormalComplexityMeasure.toReal`: canonical coercion from integer formal
  complexity measures to real ones.
* `Cslib.Circuits.Boolean.RealFormalComplexityMeasure.IsSubmodular`,
  `Cslib.Circuits.Boolean.FormalComplexityMeasure.IsSubmodular`: submodularity
  `μ(f ∧ g) + μ(f ∨ g) ≤ μ(f) + μ(g)`.

## Main results

* `Cslib.Circuits.Boolean.RealFormalComplexityMeasure.le_leafSize`: a real formal complexity
  measure lower-bounds the leaf size of any constant-free De Morgan formula.
* `Cslib.Circuits.Boolean.RealFormalComplexityMeasure.card_mul_measure_le_four_mul_sum`: for any
  real formal complexity measure, `2 ^ (2 ^ n) * μ(f) ≤ 4 * ∑ g, μ(g)`.
* `Cslib.Circuits.Boolean.RealFormalComplexityMeasure.sum_measure_le`: for `1 ≤ n` and submodular
  `μ`, the sum of `μ` over all `2 ^ (2 ^ n)` Boolean functions is at most `2 ^ (2 ^ n) * n`.
* `Cslib.Circuits.Boolean.RealFormalComplexityMeasure.measure_le_four_mul`,
  `Cslib.Circuits.Boolean.RealFormalComplexityMeasure.measure_le_four_mul_add_consts`:
  **Razborov's submodular barrier** (`μ(f) ≤ 4 * n` for `n ≥ 1`).
* `Cslib.Circuits.Boolean.FormalComplexityMeasure.measure_le_four_mul`: integer corollary of
  Razborov's submodular barrier (`μ(f) ≤ 4 * n` for `n ≥ 1`).

## References

* [A. A. Razborov, *On Submodular Complexity Measures*][Razborov1992Submodular]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, §6.6, Theorem 6.18][Jukna2012]
-/

public section

namespace Cslib.Circuits.Boolean

open Finset
open scoped BigOperators

/-- A nonnegative real-valued formal complexity measure on `n`-variable Boolean functions,
extending `FormalComplexityMeasure` to `ℝ` as in [Razborov1992Submodular] and
[Jukna, §6.6][Jukna2012]. No complement-invariance axiom is assumed. -/
structure RealFormalComplexityMeasure (n : ℕ) where
  /-- The complexity measure of a Boolean function. -/
  measure : BooleanFunction n → ℝ
  /-- Every Boolean function has nonnegative measure. -/
  measure_nonneg (f : BooleanFunction n) : 0 ≤ measure f
  /-- Positive literals have measure at most one. -/
  input_le (i : Fin n) : measure (fun x => x i) ≤ 1
  /-- Negative literals have measure at most one. -/
  not_input_le (i : Fin n) : measure (fun x => !(x i)) ≤ 1
  /-- Conjunction is subadditive. -/
  and_le (f g : BooleanFunction n) :
    measure (fun x => f x && g x) ≤ measure f + measure g
  /-- Disjunction is subadditive. -/
  or_le (f g : BooleanFunction n) :
    measure (fun x => f x || g x) ≤ measure f + measure g

/-- Canonical inclusion of an integer `FormalComplexityMeasure` into
`RealFormalComplexityMeasure`. -/
@[expose] def FormalComplexityMeasure.toReal {n : ℕ}
    (μ : FormalComplexityMeasure n) : RealFormalComplexityMeasure n where
  measure f := (μ.measure f : ℝ)
  measure_nonneg f := Nat.cast_nonneg (μ.measure f)
  input_le i := by exact_mod_cast μ.input_le i
  not_input_le i := by exact_mod_cast μ.not_input_le i
  and_le f g := by exact_mod_cast μ.and_le f g
  or_le f g := by exact_mod_cast μ.or_le f g

/-- `μ.toReal` evaluates to `(μ.measure f : ℝ)`. -/
@[simp] theorem FormalComplexityMeasure.toReal_measure {n : ℕ}
    (μ : FormalComplexityMeasure n) (f : BooleanFunction n) :
    μ.toReal.measure f = (μ.measure f : ℝ) :=
  rfl

/-- A `RealFormalComplexityMeasure` is *submodular* if
`μ(f ∧ g) + μ(f ∨ g) ≤ μ(f) + μ(g)` for all `f, g : BooleanFunction n` [Razborov1992Submodular]. -/
@[expose] def RealFormalComplexityMeasure.IsSubmodular {n : ℕ}
    (μ : RealFormalComplexityMeasure n) : Prop :=
  ∀ f g : BooleanFunction n,
    μ.measure (fun x => f x && g x) + μ.measure (fun x => f x || g x) ≤
      μ.measure f + μ.measure g

/-- An integer `FormalComplexityMeasure` is *submodular* if
`μ(f ∧ g) + μ(f ∨ g) ≤ μ(f) + μ(g)` for all `f, g : BooleanFunction n` [Razborov1992Submodular]. -/
@[expose] def FormalComplexityMeasure.IsSubmodular {n : ℕ}
    (μ : FormalComplexityMeasure n) : Prop :=
  ∀ f g : BooleanFunction n,
    μ.measure (fun x => f x && g x) + μ.measure (fun x => f x || g x) ≤
      μ.measure f + μ.measure g

/-- `μ.toReal` is submodular if and only if `μ` is submodular. -/
@[simp] theorem FormalComplexityMeasure.isSubmodular_toReal_iff {n : ℕ}
    (μ : FormalComplexityMeasure n) :
    μ.toReal.IsSubmodular ↔ μ.IsSubmodular := by
  simp only [RealFormalComplexityMeasure.IsSubmodular, FormalComplexityMeasure.IsSubmodular,
    FormalComplexityMeasure.toReal_measure]
  constructor <;> intro h f g <;> exact_mod_cast h f g

namespace RealFormalComplexityMeasure

section Basic

variable {n : ℕ} (μ : RealFormalComplexityMeasure n)

private theorem eval_le_leafSize_pair {a b : ℝ} {f₀ f₁ : BooleanFunction n}
    (h0 : μ.measure f₀ ≤ a ∧ μ.measure (fun x => !f₀ x) ≤ a)
    (h1 : μ.measure f₁ ≤ b ∧ μ.measure (fun x => !f₁ x) ≤ b) :
    (μ.measure (fun x => f₀ x && f₁ x) ≤ a + b ∧
      μ.measure (fun x => !(f₀ x && f₁ x)) ≤ a + b) ∧
    (μ.measure (fun x => f₀ x || f₁ x) ≤ a + b ∧
      μ.measure (fun x => !(f₀ x || f₁ x)) ≤ a + b) :=
  ⟨⟨(μ.and_le _ _).trans (add_le_add h0.1 h1.1),
      by simpa only [Bool.not_and] using (μ.or_le _ _).trans (add_le_add h0.2 h1.2)⟩,
    ⟨(μ.or_le _ _).trans (add_le_add h0.1 h1.1),
      by simpa only [Bool.not_or] using (μ.and_le _ _).trans (add_le_add h0.2 h1.2)⟩⟩

/-- Both polarities of a constant-free De Morgan formula are bounded by its input-leaf count. -/
theorem eval_le_leafSize : ∀ (F : Formula signature n), F.IsConstantFree →
    μ.measure (F.eval interpretation) ≤ F.leafSize ∧
      μ.measure (fun x => !(F.eval interpretation x)) ≤ F.leafSize
  | .input i, _ => by
    simpa only [Formula.eval, Formula.leafSize, Nat.cast_one] using
      And.intro (μ.input_le i) (μ.not_input_le i)
  | .gate (.const _) _, hF => hF.elim
  | .gate .not args, hF => by
    have ⟨hp, hn⟩ := eval_le_leafSize (args 0) hF
    simpa [Formula.eval, interpretation, Formula.leafSize, Fin.sum_univ_one] using And.intro hn hp
  | .gate .and args, hF => by
    simpa only [Formula.eval, interpretation, Formula.leafSize, Fin.sum_univ_two,
      Nat.cast_add] using (μ.eval_le_leafSize_pair
        (eval_le_leafSize (args 0) hF.1) (eval_le_leafSize (args 1) hF.2)).1
  | .gate .or args, hF => by
    simpa only [Formula.eval, interpretation, Formula.leafSize, Fin.sum_univ_two,
      Nat.cast_add] using (μ.eval_le_leafSize_pair
        (eval_le_leafSize (args 0) hF.1) (eval_le_leafSize (args 1) hF.2)).2

/-- A real formal complexity measure lower-bounds the leaf size of any constant-free De Morgan
formula computing `f`. -/
theorem le_leafSize {f : BooleanFunction n} {F : Formula signature n}
    (hF : F.IsConstantFree) (hf : F.Computes interpretation f) :
    μ.measure f ≤ F.leafSize :=
  (funext hf : F.eval interpretation = f) ▸ (μ.eval_le_leafSize F hF).1

/-- Four-term exclusive-or decomposition bound for real formal complexity measures. -/
theorem le_four_terms (f g : BooleanFunction n) :
    μ.measure f ≤ μ.measure g + μ.measure (fun x => !(g x)) +
      μ.measure (fun x => f x ^^ g x) + μ.measure (fun x => !(f x ^^ g x)) := by
  have he : f = fun x => (!(f x ^^ g x) && g x) || ((f x ^^ g x) && !(g x)) := by
    funext x
    cases f x <;> cases g x <;> rfl
  have h := μ.or_le (fun x => !(f x ^^ g x) && g x)
    (fun x => (f x ^^ g x) && !(g x))
  have h₀ := μ.and_le (fun x => !(f x ^^ g x)) g
  have h₁ := μ.and_le (fun x => f x ^^ g x) (fun x => !(g x))
  rw [← he] at h
  linarith

private theorem sum_involution {α : Type*} [Fintype α]
    (m : α → ℝ) (e : α → α) (he : Function.Involutive e) :
    (∑ x : α, m (e x)) = ∑ x : α, m x :=
  Finset.sum_bijective e he.bijective (fun _ => by simp only [Finset.mem_univ])
    (fun _ _ => rfl)

private theorem card_booleanFunction (k : ℕ) :
    Fintype.card (BooleanFunction k) = 2 ^ 2 ^ k := by
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Averaging `le_four_terms` over all `2 ^ (2 ^ n)` Boolean functions shows that any single
function's measure is at most four times the uniform average of `μ`. -/
theorem card_mul_measure_le_four_mul_sum (f : BooleanFunction n) :
    (2 : ℝ) ^ (2 ^ n) * μ.measure f ≤ 4 * ∑ g : BooleanFunction n, μ.measure g := by
  let neg : BooleanFunction n → BooleanFunction n := fun g x => !(g x)
  let shift : BooleanFunction n → BooleanFunction n := fun g x => f x ^^ g x
  have hn : Function.Involutive neg := fun g => funext fun x => Bool.not_not (g x)
  have hs : Function.Involutive shift := fun g => funext fun x => by
    dsimp only [shift]
    cases f x <;> cases g x <;> rfl
  have hns : Function.Involutive (fun g => neg (shift g)) := fun g => funext fun x => by
    dsimp only [neg, shift]
    cases f x <;> cases g x <;> rfl
  have hsum : (∑ _g : BooleanFunction n, μ.measure f) ≤
      ∑ g : BooleanFunction n,
        (μ.measure g + μ.measure (neg g) + μ.measure (shift g) +
          μ.measure (neg (shift g))) :=
    Finset.sum_le_sum fun g _ => μ.le_four_terms f g
  simp only [Finset.sum_const, Finset.card_univ, card_booleanFunction, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat, Finset.sum_add_distrib] at hsum
  rw [sum_involution μ.measure neg hn, sum_involution μ.measure shift hs,
    sum_involution μ.measure (fun g => neg (shift g)) hns] at hsum
  linarith

end Basic

/-! ### Inductive restriction and submodular pair inequality -/

/-- Pull back a `RealFormalComplexityMeasure (n + 1)` to `BooleanFunction n` by ignoring input `0`
and reading the remaining `n` inputs `x 1, …, x n`. -/
private def restrictTail {n : ℕ} (ν : RealFormalComplexityMeasure (n + 1)) :
    RealFormalComplexityMeasure n where
  measure h := ν.measure (fun x => h (fun i => x i.succ))
  measure_nonneg _ := ν.measure_nonneg _
  input_le i := ν.input_le i.succ
  not_input_le i := ν.not_input_le i.succ
  and_le _ _ := ν.and_le _ _
  or_le _ _ := ν.or_le _ _

/-- Restricting a submodular measure along `Fin.succ` preserves submodularity. -/
private theorem IsSubmodular.restrictTail {n : ℕ} {ν : RealFormalComplexityMeasure (n + 1)}
    (hν : ν.IsSubmodular) : ν.restrictTail.IsSubmodular :=
  fun f g => hν (fun x => f (fun i => x i.succ)) (fun x => g (fun i => x i.succ))

/-- Combine `(g₀, g₁) : BooleanFunction n × BooleanFunction n` into a function on `n + 1` bits by
branching on `x 0` (`g₀` when `x 0 = false`, `g₁` when `x 0 = true`). -/
private def joinPair {k : ℕ} (p : BooleanFunction k × BooleanFunction k) :
    BooleanFunction (k + 1) :=
  fun x => if x 0 then p.2 (fun i => x i.succ) else p.1 (fun i => x i.succ)

/-- Equivalence between pairs of `k`-bit Boolean functions and `(k + 1)`-bit Boolean functions via
Shannon expansion on input `0`. -/
private def joinEquiv (k : ℕ) :
    (BooleanFunction k × BooleanFunction k) ≃ BooleanFunction (k + 1) where
  toFun := joinPair
  invFun f := (fun y => f (Fin.cons false y), fun y => f (Fin.cons true y))
  left_inv := fun ⟨g₀, g₁⟩ => Prod.ext
    (funext fun y => by
      simp only [joinPair, Fin.cons_zero, Fin.cons_succ, ↓reduceIte, Bool.false_eq_true])
    (funext fun y => by
      simp only [joinPair, Fin.cons_zero, Fin.cons_succ, ↓reduceIte])
  right_inv f := funext fun x => by
    have htail : (fun i : Fin k => x i.succ) = Fin.tail x := rfl
    dsimp only [joinPair]
    rw [htail]
    cases hx : x 0
    · change f (Fin.cons false (Fin.tail x)) = f x
      rw [← hx, Fin.cons_self_tail]
    · change f (Fin.cons true (Fin.tail x)) = f x
      rw [← hx, Fin.cons_self_tail]

/-- Core submodular identity of Razborov / Kushilevitz: for any pair `(g₀, g₁)` of `k`-bit
functions and any submodular `ν : RealFormalComplexityMeasure (k + 1)`,
`ν(join(g₀, g₁)) + ν(join(g₁, g₀)) + ν(false) + ν(true) ≤ ν(g₀) + ν(g₁) + 2`. -/
private theorem pair_measure_step {k : ℕ} (ν : RealFormalComplexityMeasure (k + 1))
    (hsub : ν.IsSubmodular) (g₀ g₁ : BooleanFunction k) :
    ν.measure (joinPair (g₀, g₁)) + ν.measure (joinPair (g₁, g₀)) +
      ν.measure (fun _ => false) + ν.measure (fun _ => true) ≤
      ν.restrictTail.measure g₀ + ν.restrictTail.measure g₁ + 2 := by
  let L₀ : BooleanFunction (k + 1) := fun x => g₀ (fun i => x i.succ)
  let L₁ : BooleanFunction (k + 1) := fun x => g₁ (fun i => x i.succ)
  let X₀ : BooleanFunction (k + 1) := fun x => x 0
  let NX₀ : BooleanFunction (k + 1) := fun x => !(x 0)
  let A₀ : BooleanFunction (k + 1) := fun x => L₀ x || X₀ x
  let B₀ : BooleanFunction (k + 1) := fun x => L₀ x && X₀ x
  let A₁ : BooleanFunction (k + 1) := fun x => L₁ x || NX₀ x
  let B₁ : BooleanFunction (k + 1) := fun x => L₁ x && NX₀ x
  have hAA_and : (fun x => A₀ x && A₁ x) = joinPair (g₀, g₁) := by
    funext x
    dsimp only [A₀, A₁, L₀, L₁, X₀, NX₀, joinPair]
    cases x 0 <;> cases g₀ (fun i => x i.succ) <;> cases g₁ (fun i => x i.succ) <;> rfl
  have hAA_or : (fun x => A₀ x || A₁ x) = fun _ => true := by
    funext x
    dsimp only [A₀, A₁, L₀, L₁, X₀, NX₀]
    cases x 0 <;> cases g₀ (fun i => x i.succ) <;> cases g₁ (fun i => x i.succ) <;> rfl
  have hBB_and : (fun x => B₀ x && B₁ x) = fun _ => false := by
    funext x
    dsimp only [B₀, B₁, L₀, L₁, X₀, NX₀]
    cases x 0 <;> cases g₀ (fun i => x i.succ) <;> cases g₁ (fun i => x i.succ) <;> rfl
  have hBB_or : (fun x => B₀ x || B₁ x) = joinPair (g₁, g₀) := by
    funext x
    dsimp only [B₀, B₁, L₀, L₁, X₀, NX₀, joinPair]
    cases x 0 <;> cases g₀ (fun i => x i.succ) <;> cases g₁ (fun i => x i.succ) <;> rfl
  have h₁ := hsub L₀ X₀
  have h₂ := hsub L₁ NX₀
  have h₃ := hsub A₀ A₁
  have h₄ := hsub B₀ B₁
  rw [hAA_and, hAA_or] at h₃
  rw [hBB_and, hBB_or] at h₄
  have hx₀ := ν.input_le 0
  have hnx₀ := ν.not_input_le 0
  change ν.measure B₀ + ν.measure A₀ ≤ ν.restrictTail.measure g₀ + ν.measure X₀ at h₁
  change ν.measure B₁ + ν.measure A₁ ≤ ν.restrictTail.measure g₁ + ν.measure NX₀ at h₂
  linarith

/-- Summing `pair_measure_step` over all `2 ^ (2 ^ k) × 2 ^ (2 ^ k)` pairs relates the sum of `ν`
on `BooleanFunction (k + 1)` to the sum of `ν.restrictTail` on `BooleanFunction k`. -/
private theorem sum_measure_succ_step {k : ℕ} (ν : RealFormalComplexityMeasure (k + 1))
    (hsub : ν.IsSubmodular) :
    2 * (∑ f : BooleanFunction (k + 1), ν.measure f) +
      (2 : ℝ) ^ (2 ^ (k + 1)) * (ν.measure (fun _ => false) + ν.measure (fun _ => true)) ≤
      2 * (2 : ℝ) ^ (2 ^ k) * (∑ g : BooleanFunction k, ν.restrictTail.measure g) +
        2 * (2 : ℝ) ^ (2 ^ (k + 1)) := by
  have hraw :
      ∑ p : BooleanFunction k × BooleanFunction k,
        (ν.measure (joinPair p) + ν.measure (joinPair (p.2, p.1)) +
          (ν.measure (fun _ => false) + ν.measure (fun _ => true))) ≤
      ∑ p : BooleanFunction k × BooleanFunction k,
        (ν.restrictTail.measure p.1 + ν.restrictTail.measure p.2 + 2) :=
    Finset.sum_le_sum fun p _ => by
      have hp := pair_measure_step ν hsub p.1 p.2
      linarith
  simp only [Finset.sum_add_distrib] at hraw
  have hj₁ : (∑ p : BooleanFunction k × BooleanFunction k, ν.measure (joinPair p)) =
      ∑ f : BooleanFunction (k + 1), ν.measure f :=
    Finset.sum_bijective (joinEquiv k) (joinEquiv k).bijective
      (fun _ => by simp only [Finset.mem_univ]) (fun _ _ => rfl)
  let swapJoin := (Equiv.prodComm (BooleanFunction k) (BooleanFunction k)).trans (joinEquiv k)
  have hj₂ : (∑ p : BooleanFunction k × BooleanFunction k, ν.measure (joinPair (p.2, p.1))) =
      ∑ f : BooleanFunction (k + 1), ν.measure f :=
    Finset.sum_bijective swapJoin swapJoin.bijective
      (fun _ => by simp only [Finset.mem_univ]) (fun _ _ => rfl)
  have hfst : (∑ p : BooleanFunction k × BooleanFunction k, ν.restrictTail.measure p.1) =
      (2 : ℝ) ^ (2 ^ k) * ∑ g : BooleanFunction k, ν.restrictTail.measure g := by
    rw [← Finset.univ_product_univ, Finset.sum_product]
    simp only [Finset.sum_const, Finset.card_univ, card_booleanFunction, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum]
  have hsnd : (∑ p : BooleanFunction k × BooleanFunction k, ν.restrictTail.measure p.2) =
      (2 : ℝ) ^ (2 ^ k) * ∑ g : BooleanFunction k, ν.restrictTail.measure g := by
    have hcomm : (∑ p : BooleanFunction k × BooleanFunction k, ν.restrictTail.measure p.2) =
        ∑ p : BooleanFunction k × BooleanFunction k, ν.restrictTail.measure p.1 :=
      Finset.sum_bijective (Equiv.prodComm _ _) (Equiv.prodComm _ _).bijective
        (fun _ => by simp only [Finset.mem_univ]) (fun _ _ => rfl)
    exact hcomm.trans hfst
  have hcard_prod : (Fintype.card (BooleanFunction k × BooleanFunction k) : ℝ) =
      (2 : ℝ) ^ (2 ^ (k + 1)) := by
    rw [Fintype.card_prod, card_booleanFunction, ← pow_add, ← mul_two, ← pow_succ]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_prod] at hraw
  rw [hj₁, hj₂, hfst, hsnd] at hraw
  have hlhs :
      (∑ f : BooleanFunction (k + 1), ν.measure f) +
          (∑ f : BooleanFunction (k + 1), ν.measure f) +
          ((2 : ℝ) ^ (2 ^ (k + 1)) * ν.measure (fun _ => false) +
            (2 : ℝ) ^ (2 ^ (k + 1)) * ν.measure (fun _ => true)) =
        2 * (∑ f : BooleanFunction (k + 1), ν.measure f) +
          (2 : ℝ) ^ (2 ^ (k + 1)) *
            (ν.measure (fun _ => false) + ν.measure (fun _ => true)) := by
    ring
  have hrhs :
      (2 : ℝ) ^ (2 ^ k) * (∑ g : BooleanFunction k, ν.restrictTail.measure g) +
          (2 : ℝ) ^ (2 ^ k) * (∑ g : BooleanFunction k, ν.restrictTail.measure g) +
          (2 : ℝ) ^ (2 ^ (k + 1)) * 2 =
        2 * (2 : ℝ) ^ (2 ^ k) * (∑ g : BooleanFunction k, ν.restrictTail.measure g) +
          2 * (2 : ℝ) ^ (2 ^ (k + 1)) := by
    ring
  rwa [hlhs, hrhs] at hraw

private def boolEquivBooleanFunctionZero : Bool ≃ BooleanFunction 0 where
  toFun b _ := b
  invFun h := h Fin.elim0
  left_inv _ := rfl
  right_inv h := funext fun _ => congrArg h (funext fun i => i.elim0)

private theorem sum_booleanFunction_zero (m : BooleanFunction 0 → ℝ) :
    (∑ h : BooleanFunction 0, m h) = m (fun _ => false) + m (fun _ => true) := by
  have hbij : (∑ b : Bool, m (boolEquivBooleanFunctionZero b)) = ∑ h : BooleanFunction 0, m h :=
    Finset.sum_bijective boolEquivBooleanFunctionZero boolEquivBooleanFunctionZero.bijective
      (fun _ => by simp only [Finset.mem_univ]) (fun _ _ => rfl)
  rw [← hbij, Fintype.sum_bool]
  simp only [boolEquivBooleanFunctionZero, Equiv.coe_fn_mk]
  ring

/-- **Telescoping uniform sum bound for submodular measures** [Razborov1992Submodular; Jukna2012,
Theorem 6.18]: for every `n ≥ 1` and every submodular `μ : RealFormalComplexityMeasure n`, the
sum of `μ.measure` over all `2 ^ (2 ^ n)` Boolean functions on `n` bits is at most
`2 ^ (2 ^ n) * n` (so the uniform average measure is at most `n`). -/
theorem sum_measure_le {n : ℕ} (hn : 1 ≤ n) (μ : RealFormalComplexityMeasure n)
    (hsub : μ.IsSubmodular) :
    (∑ f : BooleanFunction n, μ.measure f) ≤ (2 : ℝ) ^ (2 ^ n) * n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have hstep := sum_measure_succ_step μ hsub
      have hzero : (∑ g : BooleanFunction 0, μ.restrictTail.measure g) =
          μ.measure (fun _ => false) + μ.measure (fun _ => true) :=
        sum_booleanFunction_zero μ.restrictTail.measure
      have h20 : (2 : ℝ) ^ (2 ^ 0) = 2 := by norm_num
      have h21 : (2 : ℝ) ^ (2 ^ 1) = 4 := by norm_num
      rw [hzero, h20, h21] at hstep
      change (∑ f : BooleanFunction 1, μ.measure f) ≤ (2 : ℝ) ^ (2 ^ 1) * ((1 : ℕ) : ℝ)
      rw [h21, Nat.cast_one, mul_one]
      linarith
    | succ m =>
      have hstep := sum_measure_succ_step μ hsub
      have hih := ih (Nat.succ_pos m) μ.restrictTail hsub.restrictTail
      have hc0 := μ.measure_nonneg (fun _ => false)
      have hc1 := μ.measure_nonneg (fun _ => true)
      have hnn : 0 ≤ (2 : ℝ) ^ (2 ^ (m + 1 + 1)) *
          (μ.measure (fun _ => false) + μ.measure (fun _ => true)) := by positivity
      have hpow : (2 : ℝ) ^ (2 ^ (m + 1)) * ((2 : ℝ) ^ (2 ^ (m + 1)) * ((m + 1 : ℕ) : ℝ)) =
          (2 : ℝ) ^ (2 ^ (m + 1 + 1)) * ((m + 1 : ℕ) : ℝ) := by
        have hexp : 2 ^ (m + 1) + 2 ^ (m + 1) = 2 ^ (m + 1 + 1) := by
          rw [pow_succ 2 (m + 1), mul_two]
        rw [← mul_assoc, ← pow_add, hexp]
      have hmul : 2 * (2 : ℝ) ^ (2 ^ (m + 1)) *
          (∑ g : BooleanFunction (m + 1), μ.restrictTail.measure g) ≤
          2 * ((2 : ℝ) ^ (2 ^ (m + 1 + 1)) * ((m + 1 : ℕ) : ℝ)) := by
        calc 2 * (2 : ℝ) ^ (2 ^ (m + 1)) *
              (∑ g : BooleanFunction (m + 1), μ.restrictTail.measure g)
            ≤ 2 * (2 : ℝ) ^ (2 ^ (m + 1)) *
                ((2 : ℝ) ^ (2 ^ (m + 1)) * ((m + 1 : ℕ) : ℝ)) := by
              gcongr
          _ = 2 * ((2 : ℝ) ^ (2 ^ (m + 1 + 1)) * ((m + 1 : ℕ) : ℝ)) := by
              rw [mul_assoc 2, hpow]
      have hcast : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast, mul_add, mul_one]
      linarith

/-- **Razborov's submodular formal complexity measure barrier** [Razborov1992Submodular; Jukna2012,
§6.6, Theorem 6.18]: for `n ≥ 1`, every submodular `RealFormalComplexityMeasure n` satisfies
`μ.measure f ≤ 4 * n` on **every** Boolean function `f : BooleanFunction n`. -/
theorem measure_le_four_mul {n : ℕ} (hn : 1 ≤ n) (μ : RealFormalComplexityMeasure n)
    (hsub : μ.IsSubmodular) (f : BooleanFunction n) :
    μ.measure f ≤ 4 * n := by
  have h1 := μ.card_mul_measure_le_four_mul_sum f
  have h2 := sum_measure_le hn μ hsub
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ n) := by positivity
  have hcomb : (2 : ℝ) ^ (2 ^ n) * μ.measure f ≤ (2 : ℝ) ^ (2 ^ n) * (4 * (n : ℝ)) :=
    calc (2 : ℝ) ^ (2 ^ n) * μ.measure f
        ≤ 4 * ∑ g : BooleanFunction n, μ.measure g := h1
      _ ≤ 4 * ((2 : ℝ) ^ (2 ^ n) * (n : ℝ)) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = (2 : ℝ) ^ (2 ^ n) * (4 * (n : ℝ)) := by ring
  exact le_of_mul_le_mul_left hcomb hpos

/-- Unrestricted-arity form of Razborov's submodular barrier valid for all `n : ℕ` (including
`n = 0`, where no literal axioms constrain the two constants):
`μ.measure f ≤ 4 * n + μ.measure (fun _ => false) + μ.measure (fun _ => true)`. -/
theorem measure_le_four_mul_add_consts {n : ℕ} (μ : RealFormalComplexityMeasure n)
    (hsub : μ.IsSubmodular) (f : BooleanFunction n) :
    μ.measure f ≤
      4 * n + μ.measure (fun _ => false) + μ.measure (fun _ => true) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hf : f = boolEquivBooleanFunctionZero (f Fin.elim0) :=
      (boolEquivBooleanFunctionZero.right_inv f).symm
    rw [hf]
    cases f Fin.elim0
    · have h1 := μ.measure_nonneg (fun _ => true)
      simp only [boolEquivBooleanFunctionZero, Equiv.coe_fn_mk, Nat.cast_zero, mul_zero, zero_add]
      linarith
    · have h0 := μ.measure_nonneg (fun _ => false)
      simp only [boolEquivBooleanFunctionZero, Equiv.coe_fn_mk, Nat.cast_zero, mul_zero, zero_add]
      linarith
  · have hlin := measure_le_four_mul hn μ hsub f
    have hc0 := μ.measure_nonneg (fun _ => false)
    have hc1 := μ.measure_nonneg (fun _ => true)
    linarith

end RealFormalComplexityMeasure

namespace FormalComplexityMeasure

/-- **Razborov's submodular barrier for integer formal complexity measures**
[Razborov1992Submodular]: for `n ≥ 1`, every submodular `FormalComplexityMeasure n` assigns value
at most `4 * n` to every `f : BooleanFunction n`. -/
theorem measure_le_four_mul {n : ℕ} (hn : 1 ≤ n) (μ : FormalComplexityMeasure n)
    (hsub : μ.IsSubmodular) (f : BooleanFunction n) :
    μ.measure f ≤ 4 * n := by
  have hreal := RealFormalComplexityMeasure.measure_le_four_mul hn μ.toReal
    (μ.isSubmodular_toReal_iff.2 hsub) f
  rw [μ.toReal_measure] at hreal
  exact_mod_cast hreal

end FormalComplexityMeasure

end Cslib.Circuits.Boolean
