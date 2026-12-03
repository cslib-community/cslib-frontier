/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Additive states of an ordered semiring

An additive state of a partially ordered commutative semiring `S` is a monotone additive map
`f : S → ℝ` with `f 1 = 1`. Given `T : S` and `k : ℕ`, the state *detects* `T` with
multiplicity `k` if `k * f s ≤ f (T * s)` for every `s`. Multiplicativity is not required: the
multiplicative states (characters) are obtained from these in
`CslibFrontier.Foundations.Algebra.Order.SemiringSpectrum.Character`.

In the topology of pointwise convergence the detecting states form a closed convex set. If every
element is nonnegative and below a natural number, the set is compact.

## Main definitions

* `Cslib.SemiringSpectrum.IsState`: `f` is a monotone additive state detecting `T` with
  multiplicity `k`.
* `Cslib.SemiringSpectrum.stateSet`: the set of these states.

## Main results

* `Cslib.SemiringSpectrum.isCompact_stateSet`, `Cslib.SemiringSpectrum.convex_stateSet`.

## References

* [OpenAI2026EuclideanSpectrum], §2.4, proof of Lemma 2.2
-/

public section

namespace Cslib.SemiringSpectrum

open Set

variable {S : Type*} [CommSemiring S] [PartialOrder S]

/-- `f` is a monotone additive map with `f 1 = 1` that detects `T` with multiplicity `k`:
`k * f s ≤ f (T * s)` for every `s`. With `T = 0` and `k = 0` the last condition is empty. -/
structure IsState (T : S) (k : ℕ) (f : S → ℝ) : Prop where
  map_zero : f 0 = 0
  map_one : f 1 = 1
  map_add : ∀ x y, f (x + y) = f x + f y
  monotone : Monotone f
  detect : ∀ s, (k : ℝ) * f s ≤ f (T * s)

/-- The monotone additive states detecting `T` with multiplicity `k`. -/
@[expose] def stateSet (T : S) (k : ℕ) : Set (S → ℝ) :=
  {f | IsState T k f}

namespace IsState

variable {T : S} {k : ℕ} {f : S → ℝ}

/-- A state as an additive monoid homomorphism. -/
private def toAddMonoidHom (hf : IsState T k f) : S →+ ℝ where
  toFun := f
  map_zero' := hf.map_zero
  map_add' := hf.map_add

/-- A state takes the value `n` at `n : ℕ`. -/
theorem map_natCast (hf : IsState T k f) (n : ℕ) : f n = n :=
  map_natCast' hf.toAddMonoidHom hf.map_one n

/-- If every element lies between `0` and a natural number `R x`, so do the values of a state. -/
theorem mem_Icc (hf : IsState T k f) {R : S → ℕ} (hzero : ∀ x : S, 0 ≤ x)
    (hR : ∀ x : S, x ≤ R x) (x : S) : f x ∈ Icc 0 (R x : ℝ) :=
  ⟨hf.map_zero ▸ hf.monotone (hzero x), hf.map_natCast (R x) ▸ hf.monotone (hR x)⟩

end IsState

/-- The detecting states form a closed set. -/
theorem isClosed_stateSet (T : S) (k : ℕ) : IsClosed (stateSet T k) := by
  have : stateSet T k = {f | f 0 = 0} ∩ {f | f 1 = 1} ∩
      (⋂ x, ⋂ y, {f | f (x + y) = f x + f y}) ∩ {f | Monotone f} ∩
      ⋂ s, {f | (k : ℝ) * f s ≤ f (T * s)} := by
    ext f
    simp only [stateSet, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    exact ⟨fun ⟨h0, h1, ha, hm, hd⟩ => ⟨⟨⟨⟨h0, h1⟩, ha⟩, hm⟩, hd⟩,
      fun ⟨⟨⟨⟨h0, h1⟩, ha⟩, hm⟩, hd⟩ => ⟨h0, h1, ha, hm, hd⟩⟩
  rw [this]
  refine ((((isClosed_eq (continuous_apply 0) continuous_const).inter
    (isClosed_eq (continuous_apply 1) continuous_const)).inter ?_).inter
    isClosed_monotone).inter ?_
  · exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (continuous_apply _) ((continuous_apply x).add (continuous_apply y))
  · exact isClosed_iInter fun s =>
      isClosed_le (continuous_const.mul (continuous_apply s)) (continuous_apply _)

/-- If every element is nonnegative and below a natural number, the detecting states form a
compact set. -/
theorem isCompact_stateSet (T : S) (k : ℕ) (hzero : ∀ x : S, 0 ≤ x)
    (hbound : ∀ x : S, ∃ n : ℕ, x ≤ n) : IsCompact (stateSet T k) := by
  choose R hR using hbound
  exact (isCompact_univ_pi fun x => isCompact_Icc (a := (0 : ℝ)) (b := R x)).of_isClosed_subset
    (isClosed_stateSet T k) fun f hf x _ => hf.mem_Icc hzero hR x

/-- The detecting states form a convex set. -/
theorem convex_stateSet (T : S) (k : ℕ) : Convex ℝ (stateSet T k) := by
  intro f hf g hg a b ha hb hab
  refine ⟨?_, ?_, fun x y => ?_, fun x y hxy => ?_, fun s => ?_⟩
  · simp [hf.map_zero, hg.map_zero]
  · simp [hf.map_one, hg.map_one, hab]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hf.map_add, hg.map_add]
    ring
  · exact add_le_add (mul_le_mul_of_nonneg_left (hf.monotone hxy) ha)
      (mul_le_mul_of_nonneg_left (hg.monotone hxy) hb)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left (hf.detect s) ha,
      mul_le_mul_of_nonneg_left (hg.detect s) hb]

end Cslib.SemiringSpectrum
