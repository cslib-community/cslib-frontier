/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Basic.Finite.Defs
import Mathlib.Data.Fintype.Pigeonhole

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
* `Cslib.exists_idempotent_pow`: every element of a finite monoid has a positive idempotent power.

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

/-- If the powers at `i` and `i + p` coincide, any multiple of `p` preserves powers at `n ≥ i`. -/
theorem pow_add_mul_eq_of_pow_add_eq {M : Type*} [Monoid M] {m : M} {i p n : ℕ}
    (h : m ^ i = m ^ (i + p)) (hn : i ≤ n) (t : ℕ) : m ^ (n + t * p) = m ^ n := by
  rw [pow_add] at h
  have ht := Function.iterate_fixed (f := (· * m ^ p)) h.symm t
  rw [mul_right_iterate_apply, ← pow_mul, Nat.mul_comm p, ← pow_add] at ht
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_right_comm, pow_add, ht, ← pow_add]

/-- Every element of a finite monoid has a positive idempotent power
(`IsIdempotentElem (b ^ k)`, i.e. `b ^ k * b ^ k = b ^ k`). -/
theorem exists_idempotent_pow {M : Type*} [Monoid M] [Finite M] (b : M) :
    ∃ k : ℕ, 0 < k ∧ IsIdempotentElem (b ^ k) := by
  obtain ⟨i, j, hne, hij⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => b ^ (n + 1))
  wlog hlt : i < j generalizing i j
  · exact this j i hne.symm hij.symm (lt_of_le_of_ne (not_lt.1 hlt) hne.symm)
  let p : ℕ := j - i
  refine ⟨(i + 1) * p, Nat.mul_pos (Nat.succ_pos i) (by omega), ?_⟩
  rw [IsIdempotentElem, ← pow_add]
  exact pow_add_mul_eq_of_pow_add_eq (i := i + 1) (p := p)
    (by rwa [show i + 1 + p = j + 1 by omega])
    (Nat.le_mul_of_pos_right (i + 1) (Nat.sub_pos_of_lt hlt)) (i + 1)

end Cslib
