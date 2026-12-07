/-
Copyright (c) 2026 Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Ring

/-!
# Expected outcome of a fold over independent inputs

Feed `m` independent random inputs `ω_0, …, ω_{m-1}`, the `j`-th drawn with weights `w j`, into a
state machine `step` from a start state `s`, and score the final state with `φ`. The expected score
is computed by the backward recursion `Cslib.Probability.foldValue`: with no inputs it is `φ s`,
and otherwise it averages, over the first input `c`, the value of the remaining `m - 1` inputs
from `step s c` (`Cslib.Probability.sum_prod_mul_foldl_ofFn_eq_foldValue`). This is the exactness
statement behind dynamic programs that evaluate the law of a sequentially built object, such as
the set of rows hit by random columns or the span of random vectors, through a small state.

For the span, folding `S ↦ S ⊔ K ∙ v` over `v_0, …, v_{m-1}` from `S` gives
`S ⊔ span {v_j}` (`Cslib.Probability.foldl_ofFn_sup_span_singleton`), so the expectation of any
function of the span of independent random vectors (for example, the indicator that the span
has a given dimension, that is, the rank law of a random matrix with independent columns) is the
subspace recursion from `⊥` (`Cslib.Probability.sum_prod_mul_span_range_eq_foldValue`).

The weights are arbitrary reals; they are probability laws when nonnegative with total one.

## Main definitions

* `Cslib.Probability.foldValue`: the backward recursion for the expected score of a fold.

## Main results

* `Cslib.Probability.sum_prod_mul_foldl_ofFn_eq_foldValue`: the expected score of a fold over
  independent inputs is the backward recursion.
* `Cslib.Probability.foldl_ofFn_sup_span_singleton`: the span fold computes the span.
* `Cslib.Probability.sum_prod_mul_span_range_eq_foldValue`: the law of the span of independent
  random vectors is the subspace recursion.
-/

@[expose] public section

namespace Cslib.Probability

open Finset

section Fold

variable {C S : Type*} [Fintype C]

/-- The backward recursion for the expected score `φ` of feeding `m` independent inputs into
`step` from the state `s`, the `j`-th input drawn with weights `w j`. -/
noncomputable def foldValue (step : S → C → S) (φ : S → ℝ) : (ℕ → C → ℝ) → ℕ → S → ℝ
  | _, 0, s => φ s
  | w, m + 1, s => ∑ c, w 0 c * foldValue step φ (fun j => w (j + 1)) m (step s c)

/-- `foldValue` with no inputs is the score of the start state. -/
@[simp]
theorem foldValue_zero (step : S → C → S) (φ : S → ℝ) (w : ℕ → C → ℝ) (s : S) :
    foldValue step φ w 0 s = φ s := rfl

/-- One step of the backward recursion. -/
theorem foldValue_succ (step : S → C → S) (φ : S → ℝ) (w : ℕ → C → ℝ) (m : ℕ) (s : S) :
    foldValue step φ w (m + 1) s =
      ∑ c, w 0 c * foldValue step φ (fun j => w (j + 1)) m (step s c) := rfl

/-- **The expected score of a fold over independent inputs is the backward recursion.** For
inputs `ω_j` drawn independently with weights `w j`, the weighted sum of `φ` at the final state of
`step` folded over `ω_0, …, ω_{m-1}` from `s` is `foldValue step φ w m s`. -/
theorem sum_prod_mul_foldl_ofFn_eq_foldValue (step : S → C → S) (φ : S → ℝ) (m : ℕ)
    (w : ℕ → C → ℝ) (s : S) :
    ∑ ω : Fin m → C, (∏ j : Fin m, w j (ω j)) * φ ((List.ofFn ω).foldl step s) =
      foldValue step φ w m s := by
  induction m generalizing w s with
  | zero => simp
  | succ m ih =>
    rw [← (Fin.consEquiv fun _ : Fin (m + 1) => C).sum_comp, Fintype.sum_prod_type,
      foldValue_succ]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← ih (fun j => w (j + 1)) (step s c), Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      List.ofFn_succ, List.foldl_cons, Fin.val_zero, Fin.val_succ]
    ring

end Fold

section Span

variable {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]

/-- **The span fold computes the span.** Folding `S ↦ S ⊔ K ∙ v` over `v_0, …, v_{m-1}` from `S`
gives `S ⊔ span K {v_0, …, v_{m-1}}`. -/
theorem foldl_ofFn_sup_span_singleton (m : ℕ) (S : Submodule K V) (ω : Fin m → V) :
    (List.ofFn ω).foldl (fun S v => S ⊔ K ∙ v) S = S ⊔ Submodule.span K (Set.range ω) := by
  induction m generalizing S with
  | zero => simp
  | succ m ih =>
    have hr : Set.range ω = insert (ω 0) (Set.range fun i : Fin m => ω i.succ) := by
      rw [← Fin.range_cons]
      exact congrArg Set.range (Fin.cons_self_tail ω).symm
    rw [List.ofFn_succ, List.foldl_cons, ih, hr, Submodule.span_insert, sup_assoc]

/-- **The law of the span of independent random vectors.** For vectors `ω_j` drawn independently
with weights `Q j`, the weighted sum of any function `φ` of their span is the subspace recursion
`foldValue (fun S v => S ⊔ K ∙ v) φ Q m ⊥`. Taking `φ` the indicator of a dimension gives the rank
law of a random matrix with independent columns. -/
theorem sum_prod_mul_span_range_eq_foldValue [Fintype V] (φ : Submodule K V → ℝ) (m : ℕ)
    (Q : ℕ → V → ℝ) :
    ∑ ω : Fin m → V, (∏ j : Fin m, Q j (ω j)) * φ (Submodule.span K (Set.range ω)) =
      foldValue (fun S v => S ⊔ K ∙ v) φ Q m ⊥ := by
  rw [← sum_prod_mul_foldl_ofFn_eq_foldValue]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [foldl_ofFn_sup_span_singleton, bot_sup_eq]

end Span

end Cslib.Probability
