/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Advice
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Closure
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Complement
import CslibFrontier.Computability.Complexity.Classes.LogSpace.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words

/-!
# Logarithmic and nondeterministic logarithmic space with advice (`L/poly` and `NL/poly`)

Mirroring `Cslib.Complexity.PWithAdvice` (`Advice.lean`), `LWithAdvice length` and
`NLWithAdvice length` consist of bit languages decided in deterministic or nondeterministic
logarithmic space when supplied with an arbitrary advice string of exact length `length n` at
input length `n`, encoded as `encProd encBits encBits (advice x.length, x)` (with framed advice
first; space is logarithmic in the complete encoded pair length).

`LPoly`, `NLPoly`, and `coNLPoly` are the corresponding polynomial-advice classes **`L/poly`**,
**`NL/poly`**, and **`coNL/poly`**, unions over `PolynomiallyBounded` exact-length schedules.

## Main definitions

* `Cslib.Complexity.LWithAdvice`, `Cslib.Complexity.NLWithAdvice`,
  `Cslib.Complexity.coNLWithAdvice`: deterministic, nondeterministic, and co-nondeterministic
  logarithmic space with exact advice length `length n`.
* `Cslib.Complexity.LPoly`, `Cslib.Complexity.NLPoly`, `Cslib.Complexity.coNLPoly`: **`L/poly`**,
  **`NL/poly`**, and **`coNL/poly`**.

## Main results

* `Cslib.Complexity.L_subset_LWithAdvice`, `Cslib.Complexity.LWithAdvice_zero_eq_L`,
  `Cslib.Complexity.L_subset_LPoly`.
* `Cslib.Complexity.NL_subset_NLWithAdvice`, `Cslib.Complexity.NLWithAdvice_zero_eq_NL`,
  `Cslib.Complexity.NL_subset_NLPoly`.
* `Cslib.Complexity.LWithAdvice_subset_NLWithAdvice`, `Cslib.Complexity.LPoly_subset_NLPoly`,
  `Cslib.Complexity.NLWithAdvice_subset_PWithAdvice`.
* `Cslib.Complexity.compl_mem_LWithAdvice`, `Cslib.Complexity.compl_mem_LPoly`,
  `Cslib.Complexity.compl_mem_NLWithAdvice`, `Cslib.Complexity.compl_mem_NLPoly`,
  `Cslib.Complexity.NLWithAdvice_eq_coNLWithAdvice`, `Cslib.Complexity.NLPoly_eq_coNLPoly`:
  closure under complement and **`NL/poly = coNL/poly`** via Immerman–Szelepcsényi
  (`compl_mem_NL`) [Immerman1988], [Szelepcsenyi1987].

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 6.3][AroraBarak09]
* [N. Immerman, *Nondeterministic Space Is Closed under Complementation*][Immerman1988]
* [M. Sipser, *Introduction to the Theory of Computation*, Sections 8.4 & 8.6][Sipser2013]
* [R. Szelepcsényi, *The Method of Forcing for Nondeterministic Automata*][Szelepcsenyi1987]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-- Deterministic logarithmic space with an arbitrary advice family of exact length `length n` at
input length `n`. The machine reads `encProd encBits encBits (advice x.length, x)` (space is
logarithmic in the complete encoded pair length). -/
@[expose] def LWithAdvice (length : ℕ → ℕ) : Set (Set (List Bool)) :=
  {S | ∃ advice : ℕ → List Bool, (∀ n, (advice n).length = length n) ∧
    ∃ A ∈ L (encProd encBits encBits), ∀ x, x ∈ S ↔ (advice x.length, x) ∈ A}

/-- **`L/poly`**: bit languages decidable in deterministic logarithmic space with polynomially
bounded advice. -/
@[expose] def LPoly : Set (Set (List Bool)) :=
  {S | ∃ length : ℕ → ℕ, PolynomiallyBounded length ∧ S ∈ LWithAdvice length}

/-- Nondeterministic logarithmic space with an arbitrary advice family of exact length `length n`
at input length `n`. The machine reads `encProd encBits encBits (advice x.length, x)` (space is
logarithmic in the complete encoded pair length). -/
@[expose] def NLWithAdvice (length : ℕ → ℕ) : Set (Set (List Bool)) :=
  {S | ∃ advice : ℕ → List Bool, (∀ n, (advice n).length = length n) ∧
    ∃ A ∈ NL (encProd encBits encBits), ∀ x, x ∈ S ↔ (advice x.length, x) ∈ A}

/-- **`NL/poly`**: bit languages decidable in nondeterministic logarithmic space with polynomially
bounded advice. -/
@[expose] def NLPoly : Set (Set (List Bool)) :=
  {S | ∃ length : ℕ → ℕ, PolynomiallyBounded length ∧ S ∈ NLWithAdvice length}

/-- Complements of bit languages in `NLWithAdvice length` (`coNL/length`), mirroring `coNL`. -/
@[expose] def coNLWithAdvice (length : ℕ → ℕ) : Set (Set (List Bool)) :=
  {S | Sᶜ ∈ NLWithAdvice length}

/-- **`coNL/poly`**: complements of bit languages in `NLPoly`. -/
@[expose] def coNLPoly : Set (Set (List Bool)) :=
  {S | Sᶜ ∈ NLPoly}

/-- Deterministic logspace ignores advice of any specified length. -/
theorem L_subset_LWithAdvice (length : ℕ → ℕ) : L encBits ⊆ LWithAdvice length := by
  rintro S ⟨v, hv, hvS⟩
  refine ⟨fun n => List.replicate (length n) false, fun _ => List.length_replicate,
    {p | v p.2 = true}, ⟨fun p => v p.2, hv.comp' (ComputableInLogSpace.snd encBits encBits),
      fun _ => Iff.rfl⟩, fun x => hvS x⟩

/-- Zero advice recovers ordinary deterministic logarithmic space `L`. -/
theorem LWithAdvice_zero_eq_L : LWithAdvice (fun _ => 0) = L encBits := by
  ext S
  constructor
  · rintro ⟨advice, hlen, A, ⟨v, hv, hvA⟩, hS⟩
    refine ⟨fun x => v ([], x), hv.comp' (ComputableInLogSpace.pair
      (ComputableInLogSpace.const ([] : List Bool)) ComputableInLogSpace.id), fun x => ?_⟩
    have hempty : advice x.length = [] := List.length_eq_zero_iff.mp (hlen x.length)
    rw [hS x, hempty, hvA]
  · exact fun hS => L_subset_LWithAdvice (fun _ => 0) hS

/-- **`L ⊆ L/poly`**. -/
theorem L_subset_LPoly : L encBits ⊆ LPoly := fun _ hS =>
  ⟨fun _ => 0, by fun_prop, L_subset_LWithAdvice (fun _ => 0) hS⟩

/-- **`L/length ⊆ NL/length`**. -/
theorem LWithAdvice_subset_NLWithAdvice (length : ℕ → ℕ) :
    LWithAdvice length ⊆ NLWithAdvice length := by
  rintro S ⟨advice, hlen, A, hA, hS⟩
  exact ⟨advice, hlen, A, L_subset_NL hA, hS⟩

/-- **`L/poly ⊆ NL/poly`**. -/
theorem LPoly_subset_NLPoly : LPoly ⊆ NLPoly := by
  rintro S ⟨length, hpoly, hS⟩
  exact ⟨length, hpoly, LWithAdvice_subset_NLWithAdvice length hS⟩

/-- Nondeterministic logspace ignores advice of any specified length. -/
theorem NL_subset_NLWithAdvice (length : ℕ → ℕ) : NL encBits ⊆ NLWithAdvice length := by
  rintro S hS
  refine ⟨fun n => List.replicate (length n) false, fun _ => List.length_replicate,
    {p : List Bool × List Bool | p.2 ∈ S}, ?_, fun _ => Iff.rfl⟩
  exact LogSpaceReducible.mem_NL
    ⟨Prod.snd, ComputableInLogSpace.snd encBits encBits, fun _ => Iff.rfl⟩ hS

/-- Zero advice recovers ordinary nondeterministic logarithmic space `NL`. -/
theorem NLWithAdvice_zero_eq_NL : NLWithAdvice (fun _ => 0) = NL encBits := by
  ext S
  constructor
  · rintro ⟨advice, hlen, A, hA, hS⟩
    refine LogSpaceReducible.mem_NL
      ⟨fun x => ([], x), ComputableInLogSpace.pair
        (ComputableInLogSpace.const ([] : List Bool)) ComputableInLogSpace.id, fun x => ?_⟩ hA
    have hempty : advice x.length = [] := List.length_eq_zero_iff.mp (hlen x.length)
    rw [hS x, hempty]
  · exact fun hS => NL_subset_NLWithAdvice (fun _ => 0) hS

/-- **`NL ⊆ NL/poly`**. -/
theorem NL_subset_NLPoly : NL encBits ⊆ NLPoly := fun _ hS =>
  ⟨fun _ => 0, by fun_prop, NL_subset_NLWithAdvice (fun _ => 0) hS⟩

/-- **`NL/length ⊆ P/length`**. -/
theorem NLWithAdvice_subset_PWithAdvice (length : ℕ → ℕ) :
    NLWithAdvice length ⊆ PWithAdvice length := by
  rintro S ⟨advice, hlen, A, hA, hS⟩
  exact ⟨advice, hlen, A, NL_subset_P hA, hS⟩

/-- **`L/length` is closed under complement.** -/
theorem compl_mem_LWithAdvice {length : ℕ → ℕ} {S : Set (List Bool)}
    (h : S ∈ LWithAdvice length) : Sᶜ ∈ LWithAdvice length := by
  obtain ⟨advice, hlen, A, hA, hS⟩ := h
  exact ⟨advice, hlen, Aᶜ, compl_mem_L hA, fun x => not_congr (hS x)⟩

/-- **`L/poly` is closed under complement.** -/
theorem compl_mem_LPoly {S : Set (List Bool)} (h : S ∈ LPoly) : Sᶜ ∈ LPoly := by
  obtain ⟨length, hpoly, hS⟩ := h
  exact ⟨length, hpoly, compl_mem_LWithAdvice hS⟩

/-- **`NL/length` is closed under complement** (Immerman–Szelepcsényi) [Immerman1988],
[Szelepcsenyi1987]. -/
theorem compl_mem_NLWithAdvice {length : ℕ → ℕ} {S : Set (List Bool)}
    (h : S ∈ NLWithAdvice length) : Sᶜ ∈ NLWithAdvice length := by
  obtain ⟨advice, hlen, A, hA, hS⟩ := h
  exact ⟨advice, hlen, Aᶜ, compl_mem_NL hA, fun x => not_congr (hS x)⟩

/-- **`NL/poly` is closed under complement** (Immerman–Szelepcsényi) [Immerman1988],
[Szelepcsenyi1987]. -/
theorem compl_mem_NLPoly {S : Set (List Bool)} (h : S ∈ NLPoly) : Sᶜ ∈ NLPoly := by
  obtain ⟨length, hpoly, hS⟩ := h
  exact ⟨length, hpoly, compl_mem_NLWithAdvice hS⟩

/-- **`NL/length = coNL/length`** via Immerman–Szelepcsényi (`compl_mem_NLWithAdvice`)
[Immerman1988], [Szelepcsenyi1987]. -/
theorem NLWithAdvice_eq_coNLWithAdvice (length : ℕ → ℕ) :
    NLWithAdvice length = coNLWithAdvice length := by
  ext S
  exact ⟨fun h => compl_mem_NLWithAdvice h, fun h => compl_compl S ▸ compl_mem_NLWithAdvice h⟩

/-- **`NL/poly = coNL/poly`** via Immerman–Szelepcsényi (`compl_mem_NLPoly`) [Immerman1988],
[Szelepcsenyi1987]. -/
theorem NLPoly_eq_coNLPoly : NLPoly = coNLPoly := by
  ext S
  exact ⟨fun h => compl_mem_NLPoly h, fun h => compl_compl S ▸ compl_mem_NLPoly h⟩

end Cslib.Complexity
