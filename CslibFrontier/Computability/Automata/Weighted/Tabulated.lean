/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.Weighted.Derandomization
public import Init.Data.Vector.OfFn

/-!
# Tabulated derandomization for finite-dimensional representations

For states indexed by `Fin n`, `Rep.prepareTabulated` constructs each mean suffix in an
array-backed `Vector`, retaining its coordinate lookup function in the existing prepared-plan
type. `Rep.roundTabulated` likewise stores every new prefix row in a `Vector`. This gives an
executable path whose backward and forward recurrences read the stored coordinates of their
previous vectors.

The three equality theorems identify the tabulated operations with the corresponding generic
operations. In particular, the residual certificates and the uniform-mean guarantee transfer
without additional mathematical assumptions. These are semantic correctness theorems; no
machine running-time bound is asserted.

## Main definitions

* `Rep.prepareTabulated`: prepare a binary schedule with materialized suffix coordinates.
* `Rep.roundTabulated`: round with materialized prefix coordinates.
* `Rep.derandomizeTabulated`: combine tabulated preparation and rounding.

## Main results

* `Rep.prepareTabulated_eq_prepare`: the prepared plans agree extensionally.
* `Rep.roundTabulated_eq_round`: the words and both certificate accounts agree.
* `Rep.derandomizeTabulated_eq_derandomize`: the constructed words agree.
-/

public section

namespace Cslib.Automata.Weighted.Rep

open Matrix

variable {F Ω : Type*} {n : ℕ} [Field F]

/-- Prepare exact suffix annotations, storing every suffix as an array-backed vector. -/
@[expose] def prepareTabulated (r : Rep F Ω (Fin n)) :
    List (Bool → Ω) → PreparedRounding F Ω (Fin n)
  | [] =>
      let v := Vector.ofFn r.gam
      ⟨fun i => v[i.val], []⟩
  | a :: rounds =>
      let p := r.prepareTabulated rounds
      let v := Vector.ofFn ((2 : F)⁻¹ •
        (r.mu (a true) *ᵥ p.initial + r.mu (a false) *ᵥ p.initial))
      ⟨fun i => v[i.val], ⟨a, p.initial⟩ :: p.steps⟩

/-- Tabulating suffix coordinates preserves the complete prepared plan. -/
@[simp] theorem prepareTabulated_eq_prepare (r : Rep F Ω (Fin n))
    (rounds : List (Bool → Ω)) : r.prepareTabulated rounds = r.prepare rounds := by
  induction rounds with
  | nil => simp only [prepareTabulated, prepare, Vector.getElem_ofFn]
  | cons a rounds ih => simp only [prepareTabulated, prepare, ih, Vector.getElem_ofFn]

variable [LinearOrder F]

/-- Round from a stored prefix row, materializing each subsequent row before recursing.
The supplied suffix functions can be arbitrary; `Rep.prepareTabulated` supplies lookups into
stored suffix vectors. -/
@[expose] def roundTabulated (r : Rep F Ω (Fin n)) :
    List (RoundingStep F Ω (Fin n)) → Vector F n → (Fin n → F) → RoundingResult F Ω
  | [], u, v => ⟨[], (fun i => u[i.val]) ⬝ᵥ (r.gam - v), 0⟩
  | s :: ss, u, v =>
      let row : Fin n → F := fun i => u[i.val]
      let a := PessimisticEstimator.greedyStep (fun (a : Bool → Ω) b _ => a b)
        (fun a => row ⬝ᵥ (r.mu a *ᵥ s.suffix)) (s.letter true) s.letter
      let t := r.roundTabulated ss (Vector.ofFn (row ᵥ* r.mu a)) s.suffix
      let avg := (2 : F)⁻¹ •
        (r.mu (s.letter true) *ᵥ s.suffix + r.mu (s.letter false) *ᵥ s.suffix)
      ⟨a :: t.word, row ⬝ᵥ (avg - v) + t.residual,
        row ⬝ᵥ avg - row ⬝ᵥ (r.mu a *ᵥ s.suffix) + t.improvement⟩

/-- Tabulating prefix coordinates preserves the selected word and both certificate accounts. -/
@[simp] theorem roundTabulated_eq_round (r : Rep F Ω (Fin n))
    (steps : List (RoundingStep F Ω (Fin n))) (u : Vector F n) (v : Fin n → F) :
    r.roundTabulated steps u v = r.round steps (fun i => u[i.val]) v := by
  induction steps generalizing u v with
  | nil => simp [roundTabulated, round]
  | cons s ss ih => simp only [roundTabulated, round, ih, Vector.getElem_ofFn]

/-- Construct a word using tabulated suffixes and tabulated prefix rows. -/
@[expose] def derandomizeTabulated (r : Rep F Ω (Fin n)) (rounds : List (Bool → Ω)) :
    List Ω :=
  let p := r.prepareTabulated rounds
  (r.roundTabulated p.steps (Vector.ofFn r.lam) p.initial).word

/-- The tabulated implementation constructs the same word as generic derandomization. -/
@[simp] theorem derandomizeTabulated_eq_derandomize (r : Rep F Ω (Fin n))
    (rounds : List (Bool → Ω)) : r.derandomizeTabulated rounds = r.derandomize rounds := by
  simp only [derandomizeTabulated, derandomize, roundTabulated_eq_round,
    prepareTabulated_eq_prepare, Vector.getElem_ofFn]

end Cslib.Automata.Weighted.Rep
