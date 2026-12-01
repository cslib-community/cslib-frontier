/-
Copyright (c) 2026 Christian Reitwiessner, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Complexity.Classes.Space.Unambiguous
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import Mathlib.Data.Nat.Prime.Defs

/-!
# Counting and unambiguous logarithmic space

`SharpL` counts first-halting accepting occurrence traces of one finite native counting
machine. The work-tape space bound applies to every computation prefix. On each encoded
input an all-branches clock guarantees that the count includes every accepting occurrence.
Identical transitions at one configuration can still contribute distinct occurrences.
`WeaklyUnambiguousSharpL` prohibits distinct accepting occurrence traces from ending in
the same first-halting configuration.

`GapL` takes differences of two `SharpL` counts. `UL`, `FewL`, `LFew`, `LogFewNL`, `LogFew`,
`VariableModL`, `PL`, and `SPL` restrict or test these counts and differences; fixed-modulus
`Mod_k L` (including parity logspace `ModL 2`) lives in
`CslibFrontier.Computability.Complexity.Classes.LogSpace.Modular` as `Cslib.Complexity.ModL`.
Forgetting transition multiplicities retains acceptance and the same space bound, giving `UL ⊆ NL`.
The additions `GapL`, `LFew`, `LogFew`, `VariableModL`, `PL`, and `SPL` are definitions only
(no theorems are proved about them in this module yet).

## Main definitions

* `Turing.MultiTapeCTM.CountsInLogSpace`: a logspace accepting-count witness for a fixed machine.
* `Turing.MultiTapeCTM.WeaklyUnambiguousFrom`: distinct accepting traces end in distinct
  first-halting configurations.
* `Cslib.Complexity.SharpL`: accepting occurrence counts of native logspace machines.
* `Cslib.Complexity.WeaklyUnambiguousSharpL`: accepting counts of weakly unambiguous logspace
  machines.
* `Cslib.Complexity.GapL`: integer differences of two `SharpL` functions.
* `Cslib.Complexity.UL`, `FewL`, `LFew`, `LogFewNL`, `LogFew`, `VariableModL`,
  `PL`, `SPL`: unambiguous, few-path, modular and probabilistic logspace counting classes.

## Main results

* `Cslib.Complexity.UL_subset_NL`: forgetting accepting branch multiplicity gives an NL decider.
* `Cslib.Complexity.UL_eq_USPACE`: `UL` is unambiguous space `USPACE(log₂ n)`.
* `Cslib.Complexity.UL_subset_LogFewNL`: unambiguous logspace machines are weakly unambiguous.

## References

* [Complexity Zoo, symbols](https://complexityzoo.net/Complexity_Zoo:Symbols#sharpl)
* [Complexity Zoo, logarithmic-space fewness](https://complexityzoo.net/Complexity_Zoo:L#logfew)
* [Complexity Zoo, modular logarithmic space](https://complexityzoo.net/Complexity_Zoo:M#modl)
* [E. Allender and M. Ogihara, *Relationships Among PL, #L, and the Determinant*]
  (https://archive.numdam.org/item/ITA_1996__30_1_1_0/)
* [L. Fortnow, *Counting Complexity*][Fortnow1997]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM

variable {α : Type}

/-- A given counting machine realizes the accepting count in logarithmic workspace:
`Turing.MultiTapeCTM.CountsInSpace` at a bound `c * (Nat.log2 n + 1)` in the encoded length `n`. -/
@[expose] def _root_.Turing.MultiTapeCTM.CountsInLogSpace {k : ℕ} {State : Type}
    (M : MultiTapeCTM k Bool State) (enc : α ↪ List Bool) (f : α → ℕ) : Prop :=
  ∃ c : ℕ, M.CountsInSpace enc f fun a => c * (Nat.log2 (enc a).length + 1)

/-- Weak unambiguity from a configuration. Distinct accepting occurrence traces must have
different first-halting configurations. Rejecting traces may have the same endpoint. -/
@[expose] def _root_.Turing.MultiTapeCTM.WeaklyUnambiguousFrom {k : ℕ} {State : Type}
    (M : MultiTapeCTM k Bool State) {input : List Bool} (cfg : Cfg k Bool State input) : Prop :=
  ∀ ⦃first second final⦄, M.runBranch cfg first = some final →
    M.runBranch cfg second = some final → final.Halted → final.output = [true] → first = second

/-- The accepting branch counts of finite logspace counting machines. -/
@[expose] def SharpL (enc : α ↪ List Bool) : Set (α → ℕ) :=
  {f | ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : MultiTapeCTM k Bool State),
    M.CountsInLogSpace enc f}

/-- The accepting branch counts of logspace machines whose computations are weakly unambiguous. -/
@[expose] def WeaklyUnambiguousSharpL (enc : α ↪ List Bool) : Set (α → ℕ) :=
  {f | ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : MultiTapeCTM k Bool State),
    M.CountsInLogSpace enc f ∧ ∀ a, M.WeaklyUnambiguousFrom (Cfg.init M.initial (enc a))}

/-- Integer-valued differences of two `SharpL` functions. -/
@[expose] def GapL (enc : α ↪ List Bool) : Set (α → ℤ) :=
  {g | ∃ f₁ ∈ SharpL enc, ∃ f₂ ∈ SharpL enc, ∀ a, g a = f₁ a - f₂ a}

/-- Unambiguous logarithmic space. There is one accepting branch on members and none on
nonmembers. -/
@[expose] def UL (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ f ∈ SharpL enc, (∀ a, f a ≤ 1) ∧ ∀ a, a ∈ A ↔ 0 < f a}

/-- FewP with logarithmic workspace. The number of accepting branches has a polynomial bound. -/
@[expose] def FewL (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ f ∈ SharpL enc, ∃ p : Polynomial ℕ,
    (∀ a, f a ≤ p.eval (enc a).length) ∧ ∀ a, a ∈ A ↔ 0 < f a}

/-- Test a polynomially bounded logspace accepting count by a deterministic logspace predicate
on the instance paired with the binary count. -/
@[expose] def LFew (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ f ∈ SharpL enc, ∃ p : Polynomial ℕ,
    (∀ a, f a ≤ p.eval (enc a).length) ∧
    ∃ R : α × ℕ → Bool, ComputableInLogSpace R (encPair enc encNat) encBool ∧
      ∀ a, a ∈ A ↔ R (a, f a) = true}

/-- LogFewNL (FewUL), as in [Allender–Reinhardt–Zhou, §5.1.1,
Definition 1][AllenderReinhardtZhou1999]. -/
@[expose] def LogFewNL (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ f ∈ WeaklyUnambiguousSharpL enc, ∀ a, a ∈ A ↔ 0 < f a}

/-- Test a weakly unambiguous accepting branch count by a deterministic logspace predicate
on the instance paired with the binary count. See
[Allender–Reinhardt–Zhou, §5.1.1][AllenderReinhardtZhou1999]. -/
@[expose] def LogFew (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ f ∈ WeaklyUnambiguousSharpL enc,
    ∃ R : α × ℕ → Bool, ComputableInLogSpace R (encPair enc encNat) encBool ∧
      ∀ a, a ∈ A ↔ R (a, f a) = true}

/-- Variable-modulus logspace counting (called `ModL` in [Vijayaraghavan, Definition 2.6]
(https://eccc.weizmann.ac.il/report/2009/082/download/#page=4); fixed-modulus `Mod_k L` uses the
name `Cslib.Complexity.ModL` in `LogSpace.Modular`). The modulus is the length of a unary string
output in deterministic logarithmic space and must be a positive power of a prime. Membership
uses nonzero residue of a `GapL` function. -/
@[expose] def VariableModL (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ f ∈ GapL enc, ∃ g : α → List Bool, ComputableInLogSpace g enc encBits ∧
    ∀ a, (∃ p e : ℕ, Nat.Prime p ∧ 0 < e ∧ g a = List.replicate (p ^ e) false) ∧
      (a ∈ A ↔ f a % (g a).length ≠ 0)}

/-- Unbounded-error probabilistic logarithmic space in its equivalent positive-gap
characterization [Allender and Ogihara, Proposition 3(1), (3),
and Theorem 6]
(https://archive.numdam.org/item/ITA_1996__30_1_1_0/). -/
@[expose] def PL (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ f ∈ GapL enc, ∀ a, a ∈ A ↔ 0 < f a}

/-- Stoic probabilistic logspace, whose indicator is a `GapL` function. -/
@[expose] def SPL (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ f ∈ GapL enc, (∀ a, f a = 0 ∨ f a = 1) ∧ ∀ a, a ∈ A ↔ f a = 1}

/-- An unambiguous logspace witness yields an NL witness by forgetting transition
multiplicity. Its accepting count is positive exactly when the resulting machine accepts. -/
theorem UL_subset_NL {enc : α ↪ List Bool} : UL enc ⊆ NL enc := by
  rintro A ⟨f, ⟨k, State, hfinite, machine, c, hmachine⟩, -, hA⟩
  exact ⟨k, State, hfinite, machine.toNTM, c, hmachine.decidesInSpace hA⟩

/-- **`UL` is `USPACE(log₂ n)`**: the bounds `c * (log₂ n + 1)` and `c₁ * log₂ n + c₂` give the
same problems. -/
theorem UL_eq_USPACE {enc : α ↪ List Bool} : UL enc = USPACE enc Nat.log2 := by
  ext A
  constructor
  · rintro ⟨f, ⟨k, State, hfinite, M, c, hM⟩, hle, hA⟩
    exact ⟨k, State, hfinite, M, c, c, f,
      hM.mono fun a => by rw [Nat.mul_add, Nat.mul_one], hle, hA⟩
  · rintro ⟨k, State, hfinite, M, c₁, c₂, f, hM, hle, hA⟩
    exact ⟨f, ⟨k, State, hfinite, M, c₁ + c₂, hM.mono fun a => by nlinarith⟩, hle, hA⟩

/-- Unambiguous machines satisfy the fewness bound with the constant polynomial one. -/
theorem UL_subset_FewL {enc : α ↪ List Bool} : UL enc ⊆ FewL enc := by
  rintro A ⟨f, hf, hle, hA⟩
  exact ⟨f, hf, 1, fun a => by simpa using hle a, hA⟩

/-- An unambiguous logspace machine is weakly unambiguous. -/
theorem UL_subset_LogFewNL {enc : α ↪ List Bool} : UL enc ⊆ LogFewNL enc := by
  rintro A ⟨f, ⟨k, State, finiteState, M, hcount⟩, hle, hA⟩
  refine ⟨f, ⟨k, State, finiteState, M, hcount, fun a => ?_⟩, hA⟩
  obtain ⟨c, hc⟩ := hcount
  obtain ⟨_, t, ht, hft⟩ := hc a
  intro first second final hfirst hsecond hhalt hout
  let cfg : Cfg k Bool State (enc a) := Cfg.init M.initial (enc a)
  let accepting := (M.branches t cfg).filter fun trace =>
    (M.runBranch cfg trace).any fun out => out.output == [true]
  have hcard : accepting.card ≤ 1 := by
    change M.acceptCount t (Cfg.init M.initial (enc a)) ≤ 1
    rw [← hft]
    exact hle a
  have mem (trace : List ℕ) (hrun : M.runBranch cfg trace = some final) : trace ∈ accepting := by
    refine Finset.mem_filter.mpr ⟨(M.mem_branches_iff _ _ _).mpr
      ⟨ht.length_le hrun, final, hrun, hhalt⟩, ?_⟩
    rw [hrun]
    simp [hout]
  exact Finset.card_le_one.mp hcard first (mem first hfirst) second (mem second hsecond)

end Cslib.Complexity
