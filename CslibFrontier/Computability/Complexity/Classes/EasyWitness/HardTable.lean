/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.ExactLengthVerifier
public import CslibFrontier.Computability.MCSP.NP
import Mathlib.Data.Set.Finite.List

/-!
# Hard witnesses are hard truth tables

A witness `y` of length `ℓ` is the first `ℓ` bits of a truth table of `2 ^ ⌈log₂ ℓ⌉` bits
(`Cslib.Complexity.EasyWitness.exists_take_eq`). If no truth table of a function on `⌈log₂ ℓ⌉`
inputs with at most `s` gates has an accepted witness as its first `ℓ` bits, then every table of
`2 ^ ⌈log₂ ℓ⌉` bits whose first `ℓ` bits are accepted has a function with more than `s` gates
(`Cslib.Complexity.EasyWitness.lt_complexity_tableFunction_of_take`).

Instances that are hard for every size bound have unbounded length: a given length has finitely
many instances, and each has a witness of some size
(`Cslib.Complexity.EasyWitness.exists_large_hard`, for any notion of witness and of size bound).

## Main results

* `Cslib.Complexity.EasyWitness.lt_complexity_tableFunction_of_take`: a hard witness is a hard
  table.
* `Cslib.Complexity.EasyWitness.exists_large_hard`: hard instances of unbounded length.
* `Cslib.Complexity.EasyWitness.ExactLengthVerifier.exists_large_hard`: the same for the
  truth-table witnesses of a verifier.

## References

* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In search of an easy witness: exponential time
  vs. probabilistic polynomial time*][ImpagliazzoKabanetsWigderson2002]
-/

open Cslib.Circuits Cslib.Circuits.Boolean

public section

namespace Cslib.Complexity.EasyWitness

/-- A word of length `ℓ` is the first `ℓ` bits of a table of `2 ^ ⌈log₂ ℓ⌉` bits: pad it with
`false`. -/
theorem exists_take_eq {y : List Bool} {ℓ : ℕ} (hy : y.length = ℓ) :
    ∃ T : List Bool, T.length = 2 ^ Nat.clog 2 ℓ ∧ T.take ℓ = y := by
  have hle : ℓ ≤ 2 ^ Nat.clog 2 ℓ := Nat.le_pow_clog (by norm_num) _
  refine ⟨y ++ List.replicate (2 ^ Nat.clog 2 ℓ - ℓ) false, ?_, List.take_left' hy⟩
  simp only [List.length_append, List.length_replicate]
  omega

/-- **A hard witness is a hard table.** If no function on `⌈log₂ ℓ⌉` inputs with at most `s` gates
has a truth table whose first `ℓ` bits satisfy `P`, then every table `T` of `2 ^ ⌈log₂ ℓ⌉` bits
whose first `ℓ` bits satisfy `P` has a function with more than `s` gates. -/
theorem lt_complexity_tableFunction_of_take {ℓ s : ℕ} {P : List Bool → Prop}
    (hno : ∀ f : BooleanFunction (Nat.clog 2 ℓ), complexity interpretation (single f) ≤ s →
      ¬ P ((List.ofFn (MCSP.truthTable _ f)).take ℓ))
    {T : List Bool} (hT : T.length = 2 ^ Nat.clog 2 ℓ) (hP : P (T.take ℓ)) :
    s < complexity interpretation (single (MCSP.tableFunction (Nat.clog 2 ℓ) T)) := by
  by_contra hle
  exact hno _ (not_lt.mp hle) (by rwa [MCSP.ofFn_truthTable_tableFunction hT])

/-- **Hard instances of unbounded length.** Let `E x s` say that `x` has a witness of size at most
`s`, monotone in `s`, and let every `x ∈ H` have a witness of some size. If for every `c` some
`x ∈ H` has no witness of size `s c x`, where `s` is monotone in `c` and `c ≤ s c x`, then for every
`c` and `N₀` some instance of length at least `N₀` has no witness of size `s c x`: the instances
shorter than `N₀` are finitely many, and their witnesses are below some size. -/
theorem exists_large_hard {H : Set (List Bool)} {E : List Bool → ℕ → Prop}
    (hE : ∀ x ∈ H, ∃ s, E x s) (hEmono : ∀ x s s', s ≤ s' → E x s → E x s')
    {s : ℕ → List Bool → ℕ} (hs : ∀ c x, c ≤ s c x)
    (hsmono : ∀ c c' x, c ≤ c' → s c x ≤ s c' x)
    (hfail : ∀ c, ∃ x ∈ H, ¬ E x (s c x)) (c N₀ : ℕ) :
    ∃ x ∈ H, N₀ ≤ x.length ∧ ¬ E x (s c x) := by
  classical
  have hm : ∀ x : List Bool, ∃ m : ℕ, x ∈ H → E x m := fun x => by
    by_cases hx : x ∈ H
    · obtain ⟨m, hm⟩ := hE x hx
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose m hm using hm
  have hfin : {x : List Bool | x.length < N₀}.Finite := List.finite_length_lt Bool N₀
  obtain ⟨x, hxH, hx⟩ := hfail (max c (hfin.toFinset.sup m))
  refine ⟨x, hxH, ?_, fun h => hx (hEmono _ _ _ (hsmono _ _ _ (le_max_left _ _)) h)⟩
  by_contra hlt
  have hmx : m x ≤ hfin.toFinset.sup m := Finset.le_sup (f := m) (by simpa using hlt)
  exact hx (hEmono _ _ _ (hmx.trans ((le_max_right _ _).trans (hs _ _))) (hm x hxH))

/-- **Instances of a verifier without small witness circuits have unbounded length.** Suppose
that for every `c` some `x` has a witness that `V` accepts, but none made of the first `ℓ x` bits of
the truth table of a function with at most `s c x` gates, where `ℓ = V.witnessLen`, `s` is monotone
in `c` and `c ≤ s c x`. Then for every `c` and `N₀` such an `x` has length at least `N₀` and no such
witness of size `s c x`. -/
theorem ExactLengthVerifier.exists_large_hard (V : ExactLengthVerifier) {s : ℕ → List Bool → ℕ}
    (hs : ∀ c x, c ≤ s c x) (hsmono : ∀ c c' x, c ≤ c' → s c x ≤ s c' x)
    (hfail : ∀ c : ℕ, ∃ x y : List Bool, y.length = V.witnessLen x ∧ V.verify (x, y) = true ∧
      ∀ f : BooleanFunction (Nat.clog 2 (V.witnessLen x)),
        complexity interpretation (single f) ≤ s c x →
        V.verify (x, (List.ofFn (MCSP.truthTable _ f)).take (V.witnessLen x)) ≠ true)
    (c N₀ : ℕ) :
    ∃ x : List Bool, (∃ y, y.length = V.witnessLen x ∧ V.verify (x, y) = true) ∧
      N₀ ≤ x.length ∧
      ∀ f : BooleanFunction (Nat.clog 2 (V.witnessLen x)),
        complexity interpretation (single f) ≤ s c x →
        ¬ V.verify (x, (List.ofFn (MCSP.truthTable _ f)).take (V.witnessLen x)) = true := by
  obtain ⟨x, hxH, hxN, hx⟩ := EasyWitness.exists_large_hard
    (H := {x | ∃ y, y.length = V.witnessLen x ∧ V.verify (x, y) = true})
    (E := fun x s => ∃ f : BooleanFunction (Nat.clog 2 (V.witnessLen x)),
      complexity interpretation (single f) ≤ s ∧
        V.verify (x, (List.ofFn (MCSP.truthTable _ f)).take (V.witnessLen x)) = true)
    (fun x ⟨y, hy, hVy⟩ => by
      obtain ⟨T, hT, hTy⟩ := exists_take_eq hy
      refine ⟨_, MCSP.tableFunction _ T, le_rfl, ?_⟩
      rw [MCSP.ofFn_truthTable_tableFunction hT, hTy]
      exact hVy)
    (fun _ _ _ hs ⟨f, hf, hfV⟩ => ⟨f, hf.trans hs, hfV⟩) hs hsmono
    (fun c => by
      obtain ⟨x, y, hy, hVy, hx⟩ := hfail c
      exact ⟨x, ⟨y, hy, hVy⟩, fun ⟨f, hf, hfV⟩ => hx f hf hfV⟩) c N₀
  exact ⟨x, hxH, hxN, fun f hf hfV => hx ⟨f, hf, hfV⟩⟩

end Cslib.Complexity.EasyWitness
