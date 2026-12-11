/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Tactic.CircuitBound

/-!
# Constant-depth DNF circuits over `Unbounded.signature`

Every Boolean function `f : BooleanFunction t` is computed by a depth-`≤ 3` unbounded-fan-in DNF
circuit (`NOT → AND → OR`) of exact size `t + #{a | f a = true} + 1 ≤ 2 ^ t + t + 1`.

## Main definitions

* `Cslib.Circuits.Boolean.Unbounded.litsCircuit`: depth-`≤ 1`, size-`t` literal layer exposing
  `(x₀, …, x_{t-1}, !x₀, …, !x_{t-1})`.
* `Cslib.Circuits.Boolean.Unbounded.dnfCircuit`: depth-`≤ 3` DNF circuit over
  `Unbounded.signature` computing any `BooleanFunction t`.

## Main results

* `Cslib.Circuits.Boolean.Unbounded.eval_litsCircuit_left`,
  `Cslib.Circuits.Boolean.Unbounded.eval_litsCircuit_right`,
  `Cslib.Circuits.Boolean.Unbounded.size_litsCircuit`,
  `Cslib.Circuits.Boolean.Unbounded.depth_litsCircuit_le`: evaluation, size, and depth of
  `litsCircuit`.
* `Cslib.Circuits.Boolean.Unbounded.eval_dnfCircuit`,
  `Cslib.Circuits.Boolean.Unbounded.size_dnfCircuit`,
  `Cslib.Circuits.Boolean.Unbounded.size_dnfCircuit_le`,
  `Cslib.Circuits.Boolean.Unbounded.depth_dnfCircuit_le`: evaluation, exact and worst-case size,
  and depth `≤ 3` for `dnfCircuit`.
-/

public section

namespace Cslib.Circuits.Boolean.Unbounded

open Finset

/-- Literal layer exposing `x₀, …, x_{t-1}` on the left `t` outputs and `!x₀, …, !x_{t-1}` on the
right `t` outputs, using `t` negation gates and depth at most `1`. -/
def litsCircuit (t : ℕ) : Circuit signature t (t + t) :=
  (Circuit.wiring signature (id : Fin t → Fin t)).append
    (Circuit.pi fun i : Fin t => Circuit.oneGate (σ := signature) .not fun _ : Fin 1 => i)

/-- The left `t` outputs of `litsCircuit t` reproduce the input bits `x i`. -/
theorem eval_litsCircuit_left {t : ℕ} (x : BitString t) (i : Fin t) :
    (litsCircuit t).eval interpretation x (Fin.castAdd t i) = x i := by
  simp only [litsCircuit, Circuit.eval_append, Fin.append_left, Circuit.eval_wiring,
    Function.comp_apply, id_eq]

/-- The right `t` outputs of `litsCircuit t` compute the negated input bits `!x i`. -/
theorem eval_litsCircuit_right {t : ℕ} (x : BitString t) (i : Fin t) :
    (litsCircuit t).eval interpretation x (Fin.natAdd t i) = !x i := by
  simp only [litsCircuit, Circuit.eval_append, Fin.append_right, Circuit.eval_pi,
    Circuit.eval_oneGate, interpretation_not]

/-- `litsCircuit t` uses exactly `t` gates. -/
theorem size_litsCircuit (t : ℕ) : (litsCircuit t).size = t := by
  simp [litsCircuit, Circuit.size_pi]

/-- `litsCircuit t` has depth at most `1`. -/
theorem depth_litsCircuit_le (t : ℕ) : (litsCircuit t).depth ≤ 1 := by
  circuit_bound [litsCircuit]

private def mintermGate {t : ℕ} (a : BitString t) : Circuit signature (t + t) 1 :=
  Circuit.oneGate (.and t) fun i => if a i then Fin.castAdd t i else Fin.natAdd t i

private theorem eval_mintermGate {t : ℕ} (a x : BitString t) :
    (mintermGate a).eval interpretation ((litsCircuit t).eval interpretation x) 0 =
      decide (x = a) := by
  rw [mintermGate, Circuit.eval_oneGate, interpretation_and, Bool.eq_iff_iff,
    decide_eq_true_iff, decide_eq_true_iff, funext_iff]
  refine forall_congr' fun i => ?_
  cases ha : a i
  · simp only [Bool.false_eq_true, ↓reduceIte, eval_litsCircuit_right, Bool.not_eq_true']
  · simp only [↓reduceIte, eval_litsCircuit_left]

/-- **Depth-`≤ 3` DNF circuit** over `Unbounded.signature` computing any `BooleanFunction t` with
exact size `t + #{a | f a = true} + 1 ≤ 2 ^ t + t + 1`. -/
noncomputable def dnfCircuit {t : ℕ} (f : BooleanFunction t) : Circuit signature t 1 :=
  let T : Finset (BitString t) := univ.filter fun a => f a = true
  let terms : Circuit signature (t + t) #T :=
    Circuit.pi fun j : Fin #T => mintermGate (T.equivFin.symm j).val
  (Circuit.oneGate (σ := signature) (.or #T) id).comp (terms.comp (litsCircuit t))

/-- `dnfCircuit f` computes `f` exactly under `Unbounded.interpretation`. -/
@[simp] theorem eval_dnfCircuit {t : ℕ} (f : BooleanFunction t) (x : BitString t) (o : Fin 1) :
    (dnfCircuit f).eval interpretation x o = f x := by
  rw [Subsingleton.elim o 0]
  dsimp only [dnfCircuit]
  set T : Finset (BitString t) := univ.filter fun a => f a = true
  rw [Circuit.eval_comp, Circuit.eval_comp, Circuit.eval_oneGate, interpretation_or,
    Bool.eq_iff_iff, decide_eq_true_iff]
  constructor
  · rintro ⟨j, hj⟩
    rw [id_eq, Circuit.eval_pi] at hj
    dsimp only at hj
    rw [eval_mintermGate, decide_eq_true_iff] at hj
    have hmem := (T.equivFin.symm j).property
    rw [← hj] at hmem
    exact (mem_filter.mp hmem).2
  · intro hfx
    have hmem : x ∈ T := mem_filter.mpr ⟨mem_univ x, hfx⟩
    refine ⟨T.equivFin ⟨x, hmem⟩, ?_⟩
    rw [id_eq, Circuit.eval_pi]
    dsimp only
    rw [eval_mintermGate, Equiv.symm_apply_apply, decide_eq_true_iff]

/-- Exact gate count of `dnfCircuit f`: `t` negations, `#{a | f a = true}` conjunctions, and `1`
top disjunction. -/
theorem size_dnfCircuit {t : ℕ} (f : BooleanFunction t) :
    (dnfCircuit f).size = t + #(univ.filter fun a : BitString t => f a = true) + 1 := by
  dsimp only [dnfCircuit]
  rw [Circuit.size_comp, Circuit.size_comp, Circuit.size_oneGate, Circuit.size_pi, size_litsCircuit]
  simp only [mintermGate, Circuit.size_oneGate, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]

/-- `dnfCircuit f` has at most `2 ^ t + t + 1` gates. -/
theorem size_dnfCircuit_le {t : ℕ} (f : BooleanFunction t) :
    (dnfCircuit f).size ≤ 2 ^ t + t + 1 := by
  rw [size_dnfCircuit]
  have hT : #(univ.filter fun a : BitString t => f a = true) ≤ 2 ^ t :=
    (card_le_univ _).trans_eq BitString.card
  omega

/-- `dnfCircuit f` has depth at most `3`. -/
theorem depth_dnfCircuit_le {t : ℕ} (f : BooleanFunction t) :
    (dnfCircuit f).depth ≤ 3 := by
  have := depth_litsCircuit_le t
  circuit_bound [dnfCircuit, mintermGate]

end Cslib.Circuits.Boolean.Unbounded
