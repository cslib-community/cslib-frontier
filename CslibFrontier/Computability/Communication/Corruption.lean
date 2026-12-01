/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Distributional
public import CslibFrontier.Computability.Communication.Rectangle
import CslibFrontier.Computability.Communication.ViewProtocol.TwoParty
import Mathlib.Tactic.Linarith

/-!
# The corruption bound

Let `ν` be a distribution on the pairs of inputs and `z` an output. The function `f` is
`(α, δ)`-*corrupted* on `z` under `ν` when every rectangle is corrupted by inputs on which `f` is
not `z`: their `ν`-mass is at least `α` times the mass of the inputs on which `f` is `z`, up to `δ`
(`Corrupted`) [Razborov1992]. Via `Protocol.viewProtocolEquiv` (`ViewProtocol.TwoParty`), this
specializes `ViewProtocol.Corrupted` and its unified corruption lower bound: a protocol sending `c`
bits and erring with probability `err` on inputs drawn from `ν` has
`α (ν(f⁻¹(z)) - err) ≤ err + 2 ^ c δ` (`Corrupted.mul_sub_distributionalError_le`), and the same
follows for distributional and public-coin complexity (`Corrupted.mul_sub_le_of_ecomplexityFun_le`,
by Yao's principle). Unlike the discrepancy bound, the corruption bound constrains only the
rectangles on which `f` is mostly `z`, so it applies to functions such as disjointness that have
large monochromatic rectangles of another value, which make their discrepancy large
[Kushilevitz and Nisan][KushilevitzNisan1997].

## Main definitions

* `Cslib.Communication.Corrupted`: rectangles are corrupted.

## Main results

* `Cslib.Communication.Corrupted.mul_sub_distributionalError_le`: the corruption bound for
  deterministic protocols.
* `Cslib.Communication.Corrupted.mul_sub_le_of_distributionalComplexity_le`,
  `Cslib.Communication.Corrupted.mul_sub_le_of_ecomplexityFun_le`: the corruption bound on
  distributional and public-coin complexity.

## References

* [A. A. Razborov, *On the distributional complexity of disjointness*][Razborov1992]
* [E. Kushilevitz and N. Nisan, *Communication Complexity*][KushilevitzNisan1997]
-/

@[expose] public section

namespace Cslib.Communication

open Finset Probability

variable {X Y Z : Type*}

/-- The function `f` is `(α, δ)`-*corrupted* on the value `z` under `ν` when on every rectangle
`A × B` the `ν`-mass of the pairs on which `f` is not `z` is at least `α` times the mass of the
pairs on which `f` is `z`, up to `δ`: `α ν(A × B ∩ f⁻¹(z)) ≤ ν(A × B \ f⁻¹(z)) + δ`. -/
def Corrupted [DecidableEq Z] (ν : PMF (X × Y)) (f : X → Y → Z) (z : Z) (α δ : ℝ) : Prop :=
  ∀ (A : Finset X) (B : Finset Y),
    α * ∑ x ∈ A, ∑ y ∈ B, (if f x y = z then (ν (x, y)).toReal else 0) ≤
      ∑ x ∈ A, ∑ y ∈ B, (if f x y = z then 0 else (ν (x, y)).toReal) + δ

namespace Corrupted

variable [DecidableEq Z] {ν : PMF (X × Y)} {f : X → Y → Z} {z : Z} {α δ : ℝ}

/-- The slack `δ` of a corrupted function is nonnegative: the empty rectangle has no mass. -/
theorem nonneg (h : Corrupted ν f z α δ) : 0 ≤ δ := by
  simpa using h ∅ ∅

private theorem toViewProtocol [Fintype X] [Fintype Y] (h : Corrupted ν f z α δ) :
    ViewProtocol.Corrupted twoPartyView ν (fun q => f q.1 q.2) z α δ := fun φ => by
  rw [sum_viewCylinder_twoPartyView φ fun q => if f q.1 q.2 = z then (ν q).toReal else 0,
    sum_viewCylinder_twoPartyView φ fun q => if f q.1 q.2 = z then 0 else (ν q).toReal]
  exact h (univ.filter fun x => φ false (ULift.up x) = true)
    (univ.filter fun y => φ true (ULift.up y) = true)

variable [Finite X] [Finite Y]

/-- **The corruption bound** for deterministic protocols: if `f` is `(α, δ)`-corrupted on `z` under
`ν`, with `α ≥ 0`, a protocol erring with probability `err` on inputs drawn from `ν` has
`α (ν(f⁻¹(z)) - err) ≤ err + 2 ^ depth δ`. -/
theorem mul_sub_distributionalError_le (h : Corrupted ν f z α δ) (hα : 0 ≤ α)
    (p : Protocol X Y Z) :
    α * ((ν.toOuterMeasure {q | f q.1 q.2 = z}).toReal -
        p.distributionalError ν (fun x y b => f x y = b)) ≤
      p.distributionalError ν (fun x y b => f x y = b) + 2 ^ p.depth * δ := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  have hbound := h.toViewProtocol.mul_sub_distributionalError_le hα p.toViewProtocol
  rwa [p.distributionalError_toViewProtocol ν (fun x y b => f x y = b),
    p.depth_toViewProtocol] at hbound

/-- **The corruption bound** on distributional complexity: if `f` is `(α, δ)`-corrupted on `z`
under `ν`, with `α ≥ 0`, and some protocol sending at most `c` bits errs with probability at most
`ε` on inputs drawn from `ν`, then `α (ν(f⁻¹(z)) - ε) ≤ ε + 2 ^ c δ`. -/
theorem mul_sub_le_of_distributionalComplexity_le (h : Corrupted ν f z α δ) (hα : 0 ≤ α)
    {ε : ℝ} {c : ℕ}
    (hc : Protocol.distributionalComplexity ε (fun x y b => f x y = b) ν ≤ c) :
    α * ((ν.toOuterMeasure {q | f q.1 q.2 = z}).toReal - ε) ≤ ε + 2 ^ c * δ := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  obtain ⟨p, hp, hd⟩ := Protocol.distributionalComplexity_le_iff.mp hc
  exact h.toViewProtocol.mul_sub_le_of_distributionalComplexity_le hα <|
    ViewProtocol.distributionalComplexity_le_iff.mpr
      ⟨p.toViewProtocol,
        by rwa [p.distributionalError_toViewProtocol ν (fun x y b => f x y = b)],
        by simpa using hd⟩

/-- **The corruption bound** on public-coin complexity: if `f` is `(α, δ)`-corrupted on `z` under
`ν`, with `α ≥ 0`, then a public-coin protocol computing `f` with error `ε` and sending at most `c`
bits has `α (ν(f⁻¹(z)) - ε) ≤ ε + 2 ^ c δ`. -/
theorem mul_sub_le_of_ecomplexityFun_le (h : Corrupted ν f z α δ) (hα : 0 ≤ α) {ε : ℝ} {c : ℕ}
    (hc : PublicCoin.ecomplexityFun ε f ≤ c) :
    α * ((ν.toOuterMeasure {q | f q.1 q.2 = z}).toReal - ε) ≤ ε + 2 ^ c * δ :=
  h.mul_sub_le_of_distributionalComplexity_le hα
    ((PublicCoin.distributionalComplexity_le_ecomplexity fun _ _ => ⟨trivial, trivial⟩).trans hc)

end Corrupted

end Cslib.Communication
