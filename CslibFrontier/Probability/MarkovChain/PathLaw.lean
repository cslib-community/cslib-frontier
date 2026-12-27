/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Entropy
public import Mathlib.Data.Fin.Tuple.Basic
import CslibFrontier.Foundations.Data.Fin.Snoc
import CslibFrontier.Probability.PMF.Marginal

/-!
# Stationary paths of a finite Markov chain

The law `Cslib.Probability.MarkovChain.pathLaw π P n` of the first `n + 1` states of the chain with
kernel `P` started from `π`: append one step of `P` at a time. When `π` is stationary, every state
of the path has law `π` (`Cslib.Probability.MarkovChain.pathLaw_map_eval`), and paths restrict to
shorter paths (`Cslib.Probability.MarkovChain.pathLaw_map_init`). Dropping the first state of a
stationary path also gives the shorter path law (`Cslib.Probability.MarkovChain.pathLaw_map_tail`).

The *block entropy* of a labeling `L` is the entropy of the labels of a path
(`Cslib.Probability.MarkovChain.blockEntropy`); the entropy rate of
[OpenAI2026HamiltonianPermanent, Section 5] is its growth rate.

## Main definitions

* `Cslib.Probability.MarkovChain.pathLaw`, `Cslib.Probability.MarkovChain.blockEntropy`.

## Main results

* `Cslib.Probability.MarkovChain.pathLaw_map_init`: paths restrict to shorter paths.
* `Cslib.Probability.MarkovChain.pathLaw_map_eval`: from a stationary law, every state has law `π`.
* `Cslib.Probability.MarkovChain.pathLaw_map_tail`: stationary paths are shift-invariant.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 5][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Probability.MarkovChain

variable {V : Type*}

/-- The law of the first `n + 1` states of the chain with kernel `P` started from `π`. -/
@[expose] noncomputable def pathLaw (π : PMF V) (P : V → PMF V) : (n : ℕ) → PMF (Fin (n + 1) → V)
  | 0 => π.map fun v _ => v
  | n + 1 => (pathLaw π P n).bind fun y => (P (y (Fin.last n))).map (Fin.snoc y)

@[simp] theorem pathLaw_succ (π : PMF V) (P : V → PMF V) (n : ℕ) :
    pathLaw π P (n + 1) = (pathLaw π P n).bind fun y => (P (y (Fin.last n))).map (Fin.snoc y) :=
  rfl

/-- **Paths restrict to shorter paths.** -/
theorem pathLaw_map_init (π : PMF V) (P : V → PMF V) (n : ℕ) :
    (pathLaw π P (n + 1)).map Fin.init = pathLaw π P n := by
  simp only [pathLaw_succ, PMF.map_bind, PMF.map_comp, Function.comp_def, Fin.init_snoc]
  exact (Probability.PMF.bind_map_const _ _ id).trans (PMF.map_id _)

/-- **The last state of a stationary path has law `π`.** -/
theorem pathLaw_map_last (π : PMF V) (P : V → PMF V) (hP : π.bind P = π) (n : ℕ) :
    (pathLaw π P n).map (fun y => y (Fin.last n)) = π := by
  induction n with
  | zero => exact Probability.PMF.map_map_eq_self π fun _ => rfl
  | succ n ih =>
    rw [pathLaw_succ, PMF.map_bind]
    simp only [PMF.map_comp, Function.comp_def, Fin.snoc_last]
    conv_rhs => rw [← hP, ← ih]
    rw [PMF.bind_map]
    congr 1
    funext y
    exact PMF.map_id _

/-- **Every state of a stationary path has law `π`.** -/
theorem pathLaw_map_eval (π : PMF V) (P : V → PMF V) (hP : π.bind P = π) (n : ℕ)
    (i : Fin (n + 1)) : (pathLaw π P n).map (fun y => y i) = π := by
  induction n with
  | zero =>
    rw [pathLaw, PMF.map_comp]
    exact PMF.map_id π
  | succ n ih =>
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · calc (pathLaw π P (n + 1)).map (fun y => y j.castSucc)
          = ((pathLaw π P (n + 1)).map Fin.init).map (fun y => y j) := by
            rw [PMF.map_comp]; rfl
        _ = π := by rw [pathLaw_map_init]; exact ih j
    · exact pathLaw_map_last π P hP (n + 1)

/-- **Stationary paths are shift-invariant**: dropping the first state of a stationary path gives
the law of the shorter path. -/
theorem pathLaw_map_tail (π : PMF V) (P : V → PMF V) (hP : π.bind P = π) (n : ℕ) :
    (pathLaw π P (n + 1)).map Fin.tail = pathLaw π P n := by
  induction n with
  | zero =>
    have h (y : Fin 1 → V) (z : V) : Fin.tail (Fin.snoc y z : Fin 2 → V) = fun _ : Fin 1 => z :=
      funext fun i => by
        rw [Subsingleton.elim i (Fin.last 0)]
        simp only [Fin.tail, Fin.succ_last, Fin.snoc_last]
    simp only [pathLaw_succ, PMF.map_bind, PMF.map_comp, Function.comp_def, h]
    rw [show pathLaw π P 0 = π.map fun v _ => v from rfl, PMF.bind_map]
    simp only [Function.comp_def]
    rw [← PMF.map_bind, hP]
  | succ n ih =>
    conv_rhs => rw [pathLaw_succ, ← ih, PMF.bind_map]
    rw [pathLaw_succ, PMF.map_bind]
    simp only [PMF.map_comp, Function.comp_def, Cslib.ForMathlib.Fin.tail_snoc]
    rfl

variable {Lab : Type*}

/-- The *block entropy*: the entropy of the labels of the first `n + 1` states. -/
@[expose] noncomputable def blockEntropy [Finite Lab] (π : PMF V) (P : V → PMF V)
    (L : V → Lab) (n : ℕ) : ℝ :=
  Cslib.Probability.PMF.entropy ((pathLaw π P n).map fun y i => L (y i))

end Cslib.Probability.MarkovChain
