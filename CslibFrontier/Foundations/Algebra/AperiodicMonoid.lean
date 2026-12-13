/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Group.Defs

/-!
# Aperiodic monoids

Defines aperiodic (group-free) monoids (`Cslib.IsAperiodicMonoid`)—monoids in which every
element's powers eventually stabilize (`m ^ (t + 1) = m ^ t`)—together with the power-stabilization
lemma `Cslib.pow_eq_of_pow_succ_eq`.

Shared between the Barrington–Thérien `AC⁰` characterization
(`CslibFrontier.Computability.Circuit.Boolean.BarringtonAperiodic`) and Schützenberger's theorem
for star-free languages (`CslibFrontier.Logics.SecondOrder.WordMSO.Schutzenberger`).

## Main definitions

* `Cslib.IsAperiodicMonoid`: a monoid in which every element satisfies `m ^ (t + 1) = m ^ t`
  for some `t : ℕ`.

## Main results

* `Cslib.pow_eq_of_pow_succ_eq`: once `m ^ (t + 1) = m ^ t`, every higher power `m ^ k`
  (`t ≤ k`) equals `m ^ t`.

## References

* [M. P. Schützenberger, *On finite monoids having only trivial subgroups*][Schutzenberger1965]
* [D. A. Mix Barrington, D. Thérien, *Finite monoids and the fine structure of
  NC¹*][BarringtonTherien1988]
-/

public section

namespace Cslib

/-- A monoid `M` is *aperiodic* (group-free) if every element's powers eventually stabilize:
for every `m : M`, there exists `t : ℕ` with `m ^ (t + 1) = m ^ t`
[Schutzenberger1965] [BarringtonTherien1988]. -/
@[expose] def IsAperiodicMonoid (M : Type*) [Monoid M] : Prop :=
  ∀ m : M, ∃ t : ℕ, m ^ (t + 1) = m ^ t

/-- Once the powers of `m` stabilize at exponent `t` (`m ^ (t + 1) = m ^ t`), every higher power
`m ^ k` (`t ≤ k`) equals `m ^ t`. -/
theorem pow_eq_of_pow_succ_eq {M : Type*} [Monoid M] {m : M} {t : ℕ}
    (h : m ^ (t + 1) = m ^ t) : ∀ k : ℕ, t ≤ k → m ^ k = m ^ t := by
  intro k hk
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction r with
  | zero => rw [Nat.add_zero]
  | succ r ih => rw [← Nat.add_assoc, pow_succ, ih, ← pow_succ, h]

end Cslib
