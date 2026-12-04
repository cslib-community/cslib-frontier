/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Complex.RationalBox
public import CslibFrontier.Languages.Electrical.PortImmittance

/-!
# Enclosures of transmission (`ABCD`) matrices on frequency bands

The transmission matrix of a cascade of two-ports is the product of the stages' matrices
(`Cslib.Electrical.TwoPort.satisfiesABCD_mul_iff`). This file checks enclosures of each section's
transmission matrix on a frequency band and carries them through that product with the interval
matrix product of `CslibFrontier.Foundations.Analysis.Complex.RationalBox`, so that certified
bounds on each section of a ladder give certified bounds on the whole cascade, loading included.

An `ABCDEnclosure` pairs a matrix of exact rational functions of `s` (`Cslib.Electrical.Immittance`
entries, the transmission matrix of a section) with a matrix of complex boxes
(`Cslib.ComplexBox`). `ABCDEnclosure.checkOn` checks each entry on a band with the band check
`Immittance.checkOn` of `CslibFrontier.Languages.Electrical.PortImmittance`, the box read as
bounds on the real and imaginary parts (`ImmittanceBounds.ofBox`). An accepted check proves that
at every `ω ≥ 0` of the band the entries are defined and their values lie in the boxes
(`ABCDEnclosure.memMatrix_of_checkOn`); `ABCDEnclosure.memMatrix_chain_of_checkOn` composes these
along a ladder of sections, enclosing the product of the sections' matrices in the rounded chain
product `ComplexBox.chain` of their boxes.

Combined with the cascade product theorem, this encloses the transmission matrix of the cascade:
by `TwoPort.satisfiesABCD_mul_iff`, the cascade of behaviours with transmission matrices `M` and
`N` is the behaviour with transmission matrix `M * N`, and `M * N` lies in the enclosure. For
instance, with port 2 open (`I₂ = 0`) a behaviour with transmission matrix `T` satisfies
`V₁ = A V₂`, where `A = T 0 0`; so `‖V₁‖² = ‖A‖² ‖V₂‖²`, and `ComplexBox.normSqLo` of the box of
`A` bounds the open-circuit voltage gain: `‖V₂‖ / ‖V₁‖ ≤ 1 / √(normSqLo)` when `V₁ ≠ 0` and
`normSqLo > 0`. The tests prove such a bound in the form `‖V₂‖ ≤ g ‖V₁‖`, which needs no case on
`V₁`.

## Main definitions

* `Cslib.Electrical.ImmittanceBounds.ofBox`.
* `Cslib.Electrical.ABCDEnclosure`, `ABCDEnclosure.eval`, `ABCDEnclosure.checkOn`.

## Main results

* `ABCDEnclosure.memMatrix_of_checkOn`: soundness of the band check.
* `ABCDEnclosure.memMatrix_chain_of_checkOn`: composition along a ladder.

The proofs do not follow a source.
-/

public section

open Complex Matrix Polynomial Cslib.LinearAlgebra

namespace Cslib.Electrical

namespace ImmittanceBounds

/-- A complex box as one-port bounds on the real and imaginary parts, with no modulus bounds. -/
@[expose] def ofBox (b : ComplexBox) : ImmittanceBounds where
  reLo := some b.reLo
  reHi := some b.reHi
  imLo := some b.imLo
  imHi := some b.imHi

/-- The bounds of a box hold exactly on the box. -/
theorem holds_ofBox_iff {b : ComplexBox} {z : ℂ} : (ofBox b).Holds z ↔ b.Mem z := by
  simp [Holds, ofBox, ComplexBox.Mem]

end ImmittanceBounds

/-- **An enclosure of a two-port's transmission matrix**: the entries `entries` as exact rational
functions of `s`, and a box matrix `box` claimed to enclose their values on a band. -/
structure ABCDEnclosure where
  /-- The transmission matrix as rational functions of `s`. -/
  entries : Matrix (Fin 2) (Fin 2) Immittance
  /-- The claimed enclosure of its values. -/
  box : Matrix (Fin 2) (Fin 2) ComplexBox

namespace ABCDEnclosure

open ComplexBox

/-- The value of the transmission matrix at `s`. -/
noncomputable def eval (E : ABCDEnclosure) (s : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  E.entries.map (·.eval s)

/-- Entry `(i, j)` of the value at `s` is the value of the entry. -/
@[simp] theorem eval_apply (E : ABCDEnclosure) (s : ℂ) (i j : Fin 2) :
    E.eval s i j = (E.entries i j).eval s := by
  rw [eval, Matrix.map_apply]

/-- **The band check**: each entry passes `Immittance.checkOn` on the band `B` with the bounds of
its box. -/
@[expose] def checkOn (E : ABCDEnclosure) (B : FreqBand) : Bool :=
  decide (∀ i j, (E.entries i j).checkOn B (ImmittanceBounds.ofBox (E.box i j)) = true)

/-- **Soundness of the band check**: at every `ω ≥ 0` of the band, every entry's denominator is
nonzero at `i ω`, and the transmission matrix at `i ω` lies in the box matrix. -/
theorem memMatrix_of_checkOn {E : ABCDEnclosure} {B : FreqBand} (h : E.checkOn B = true)
    {ω : ℝ} (h0 : 0 ≤ ω) (hω : B.Mem ω) :
    (∀ i j, aeval (ω * I) (ofCoeffList (E.entries i j).den) ≠ 0) ∧
      MemMatrix E.box (E.eval (ω * I)) := by
  simp only [checkOn, decide_eq_true_eq] at h
  refine ⟨fun i j => (Immittance.encloses_of_checkOn (h i j) h0 hω).1, fun i j => ?_⟩
  exact ImmittanceBounds.holds_ofBox_iff.1 (Immittance.encloses_of_checkOn (h i j) h0 hω).2

/-- **Composition along a ladder.** If every section's enclosure passes the band check, then at
every `ω ≥ 0` of the band the transmission matrix of the cascade, the product of the sections'
matrices at `i ω`, lies in the rounded chain product of their boxes. -/
theorem memMatrix_chain_of_checkOn {Es : List ABCDEnclosure} {B : FreqBand}
    (h : Es.all (·.checkOn B) = true) (p : ℕ) {ω : ℝ} (h0 : 0 ≤ ω) (hω : B.Mem ω) :
    MemMatrix (chain p (Es.map (·.box))) (Es.map (·.eval (ω * I))).prod := by
  refine memMatrix_chain p ?_
  rw [List.all_eq_true] at h
  induction Es with
  | nil => exact List.Forall₂.nil
  | cons E Es ih =>
    exact List.Forall₂.cons (memMatrix_of_checkOn (h E (List.mem_cons_self ..)) h0 hω).2
      (ih fun F hF => h F (List.mem_cons_of_mem _ hF))

end ABCDEnclosure

end Cslib.Electrical
