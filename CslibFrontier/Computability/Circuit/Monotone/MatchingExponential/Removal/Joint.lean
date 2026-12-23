/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.CryptoNotes.Probability.Entropy.Definitions
import CslibFrontier.Foundations.CryptoNotes.Probability.Divergence.ChangeOfMeasure
import CslibFrontier.Foundations.CryptoNotes.Probability.Divergence.KullbackLeibler
import CslibFrontier.Foundations.CryptoNotes.Probability.Events
import CslibFrontier.Foundations.CryptoNotes.Probability.Product
import CslibFrontier.Tactic.PositivityLemma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import CslibFrontier.Foundations.CryptoNotes.Probability.Conditioning
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Experiments in two steps, and Bayes' rule

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

namespace MonotoneMatching.Removal

open Law

variable {X Y : Type} {μ μ' : Law Y} {C C' : Y → Law X} {D : X → Law Y}

/-- The law of `(y, x)`, where `y` is drawn from `μ` and then `x` from `C y`. -/
def joint (μ : Law Y) (C : Y → Law X) : Law (Y × X) := μ.bind fun y => (C y).map fun x => (y, x)

theorem mass_joint (μ : Law Y) (C : Y → Law X) (y : Y) (x : X) : (joint μ C).mass (y,
    x) = μ.mass y * (C y).mass x :=
  mass_twoStep μ C y x

theorem mem_support_joint {y : Y} {x : X} : (y,
    x) ∈ (joint μ C).support ↔ y ∈ μ.support ∧ x ∈ (C y).support := by
  simp only [mem_support, mass_joint, mul_ne_zero_iff]

theorem joint_map_fst (μ : Law Y) (C : Y → Law X) : (joint μ C).map Prod.fst = μ := by simp [joint]

/-- Every law of pairs can be sampled in two steps. -/
theorem exists_eq_joint (Q : Law (Y × X)) : ∃ μ C, Q = joint μ C :=
  ⟨Q.map Prod.fst, fun y => (Q.cond (·.1 = y)).map Prod.snd,
    Law.ext' fun φ => (Q.ex_ex_cond Prod.fst fun y e => φ (y, e.2)).symm⟩

theorem support_joint_subset (h : (joint μ' C').support ⊆ (joint μ C).support) :
    μ'.support ⊆ μ.support ∧ ∀ y ∈ μ'.support, (C' y).support ⊆ (C y).support := by
  refine ⟨fun y hy =>
      ?_, fun y hy x hx => (mem_support_joint.1 (h (mem_support_joint.2 ⟨hy, hx⟩))).2⟩
  obtain ⟨x, hx⟩ := (C' y).support_nonempty
  exact (mem_support_joint.1 (h (mem_support_joint.2 ⟨hy, hx⟩))).1

/-- The chain rule for relative entropy. -/
theorem klDiv_joint (h : (joint μ' C').support ⊆ (joint μ C).support) :
    klDiv (joint μ' C') (joint μ C) = klDiv μ' μ + μ'.ex fun y => klDiv (C' y) (C y) :=
  klDiv_twoStep (support_joint_subset h).1 (support_joint_subset h).2

/-- `D x` is the law of `y` given `x`: the same pair is obtained by drawing `x` first, and then `y`
from `D x`. -/
def IsReverse (μ : Law Y) (C : Y → Law X) (D : X → Law Y) : Prop :=
    joint (μ.bind C) D = (joint μ C).map Prod.swap

theorem exists_isReverse (μ : Law Y) (C : Y → Law X) : ∃ D, IsReverse μ C D := by
  obtain ⟨ν, D, h⟩ := exists_eq_joint ((joint μ C).map Prod.swap)
  obtain rfl : μ.bind C = ν := (congrArg (Law.map · Prod.fst) h).trans (joint_map_fst ν D)
  exact ⟨D, h.symm⟩

theorem IsReverse.ex_eq (h : IsReverse μ C D) (φ : Y → X → ℝ) :
    ((μ.bind C).ex fun x => (D x).ex fun y => φ y x) = μ.ex fun y => (C y).ex fun x => φ y x :=
  congrArg (fun R : Law (X × Y) => R.ex fun e => φ e.2 e.1) h

theorem IsReverse.mem_support (h : IsReverse μ C D) {x : X} {y : Y} (hx : x ∈ (μ.bind C).support)
    (hy : y ∈ (D x).support) :
    y ∈ μ.support := by
  obtain ⟨⟨y', x'⟩, mem, ⟨⟩⟩ := mem_support_map.1 (h ▸ mem_support_joint.2 ⟨hx, hy⟩)
  exact (mem_support_joint.1 mem).1

/-- Independent experiments are reversed one by one. -/
theorem IsReverse.pi {V : Type} [Finite V] {X Y : V → Type} {μ : ∀ u, Law (Y u)} {C : ∀ u,
    Y u → Law (X u)}
    {D : ∀ u, X u → Law (Y u)} (h : ∀ u, IsReverse (μ u) (C u) (D u)) :
    IsReverse (.pi μ) (fun y => .pi fun u => C u (y u)) fun x => .pi fun u => D u (x u) := by
  have all := congrArg (fun R : ∀ u, Law (X u × Y u) =>
      (Law.pi R).map fun e => (fun u => (e u).1, fun u => (e u).2)) (funext h)
  simp only [joint, pi_bind, pi_map] at all
  exact all

end MonotoneMatching.Removal

end Cslib.CryptoNotes
