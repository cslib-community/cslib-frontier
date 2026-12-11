/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Complexity.Classes.Time
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Infinitely-Often (`io-C`) and Subexponential (`SUBEXP`, `NSUBEXP`) Complexity Classes

This lightweight module defines the shared slice-inhabited infinitely-often operators and
subexponential time classes used across hardness-versus-randomness tradeoffs
(`CslibFrontier.Computability.Complexity.Classes.BPP.HardnessTradeoffs`,
`CslibFrontier.Computability.Complexity.Classes.BPP.TargetedHSGRefutation`,
`CslibFrontier.Computability.Complexity.Classes.Hierarchy.AdviceTime`,
`CslibFrontier.Computability.Circuit.Boolean.Threshold.TargetedTC0Derand`)
[BabaiFortnowNisanWigderson1993], [ImpagliazzoWigderson1997],
[ImpagliazzoKabanetsWigderson2002], [AroraBarak09]:

* `Cslib.Complexity.InfinitelyOften enc C`: decision problems `A : Set α` that agree with some
  `B ∈ C` on all encoded instances of length `n`, for infinitely many lengths `n` that admit at
  least one encoded instance (`∃ a : α, (enc a).length = n`). Requiring slice inhabitation
  prevents sparse or bounded-length encodings (such as `encBool` or `encFramed encBits`) from
  collapsing `InfinitelyOften enc C` to `Set.univ` vacuously.
* `Cslib.Complexity.InfinitelyOftenPromise enc C`: promise problems `Q : PromiseProblem α`
  separated by some `B ∈ C` on all encoded instances of length `n`, for infinitely many lengths `n`
  containing at least one promise instance (`a ∈ Q.yes ∨ a ∈ Q.no`).
* `Cslib.Complexity.SUBEXP enc`: deterministic subexponential time
  `⋂_{ε > 0} DTIME enc (fun n => 2 ^ ⌈(n : ℝ) ^ ε⌉₊)`.
* `Cslib.Complexity.NSUBEXP enc`: nondeterministic subexponential time
  `⋂_{ε > 0} NTIME enc (fun n => 2 ^ ⌈(n : ℝ) ^ ε⌉₊)`.

## Main definitions

* `Cslib.Complexity.InfinitelyOften`: slice-inhabited infinitely-often agreement class `io-C`.
* `Cslib.Complexity.InfinitelyOftenPromise`: slice-inhabited infinitely-often promise separation.
* `Cslib.Complexity.SUBEXP`: deterministic subexponential time class.
* `Cslib.Complexity.NSUBEXP`: nondeterministic subexponential time class.

## Main results

* `Cslib.Complexity.ofSet_mem_InfinitelyOftenPromise`: on decision problems,
  `InfinitelyOftenPromise` agrees with `InfinitelyOften`.
* `Cslib.Complexity.mem_SUBEXP_iff`: intersection characterization of `SUBEXP`.
* `Cslib.Complexity.mem_NSUBEXP_iff`: intersection characterization of `NSUBEXP`.
* `Cslib.Complexity.SUBEXP_subset_NSUBEXP`: `SUBEXP enc ⊆ NSUBEXP enc`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [L. Babai, L. Fortnow, N. Nisan, A. Wigderson, *BPP has subexponential time simulations unless
  EXPTIME has publishable proofs*][BabaiFortnowNisanWigderson1993]
* [R. Impagliazzo, A. Wigderson, *P = BPP if E requires exponential circuits: Derandomizing the
  XOR lemma*][ImpagliazzoWigderson1997]
* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In search of an easy witness: exponential time vs.
  probabilistic polynomial time*][ImpagliazzoKabanetsWigderson2002]
-/

public section

open Filter

namespace Cslib.Complexity

/-- **Infinitely-often agreement class `io-C`**: decision problems `A : Set α` that agree with some
problem `B ∈ C` on all instances of encoded length `n` for infinitely many lengths `n` admitting
at least one encoded instance (`∃ a : α, (enc a).length = n`). -/
@[expose] def InfinitelyOften {α : Type*} (enc : α ↪ List Bool) (C : Set (Set α)) : Set (Set α) :=
  {A | ∃ B ∈ C, ∃ᶠ n in atTop,
    (∃ a : α, (enc a).length = n) ∧ ∀ a, (enc a).length = n → (a ∈ A ↔ a ∈ B)}

/-- **Infinitely-often promise separation class**: promise problems `Q : PromiseProblem α` separated
by some problem `B ∈ C` on all instances of encoded length `n` for infinitely many lengths `n`
containing at least one promise instance (`a ∈ Q.yes ∨ a ∈ Q.no`). -/
@[expose] def InfinitelyOftenPromise {α : Type*} (enc : α ↪ List Bool) (C : Set (Set α)) :
    Set (PromiseProblem α) :=
  {Q | ∃ B ∈ C, ∃ᶠ n in atTop,
    (∃ a : α, (a ∈ Q.yes ∨ a ∈ Q.no) ∧ (enc a).length = n) ∧
    ∀ a, (enc a).length = n → (a ∈ Q.yes → a ∈ B) ∧ (a ∈ Q.no → a ∉ B)}

/-- A decision problem belongs to `InfinitelyOftenPromise enc C` iff it belongs to
`InfinitelyOften enc C`. -/
@[simp]
theorem ofSet_mem_InfinitelyOftenPromise {α : Type*} {enc : α ↪ List Bool} {C : Set (Set α)}
    {A : Set α} :
    PromiseProblem.ofSet A ∈ InfinitelyOftenPromise enc C ↔ A ∈ InfinitelyOften enc C := by
  simp only [InfinitelyOftenPromise, InfinitelyOften, PromiseProblem.yes_ofSet,
    PromiseProblem.no_ofSet, Set.mem_compl_iff, Set.mem_ofPred_eq]
  refine exists_congr fun B => and_congr_right fun _ => ?_
  refine Filter.frequently_congr (Filter.Eventually.of_forall fun n => ?_)
  refine and_congr ?_ (forall_congr' fun a => imp_congr_right fun _ => by tauto)
  exact exists_congr fun a => by simp [Classical.em]

/-- **Deterministic subexponential time `SUBEXP`**:
`⋂_{ε > 0} DTIME enc (fun n => 2 ^ ⌈(n : ℝ) ^ ε⌉₊)` [AroraBarak09]. -/
@[expose] noncomputable def SUBEXP {α : Type*} (enc : α ↪ List Bool) : Set (Set α) :=
  ⋂ (ε : ℝ), ⋂ (_ : 0 < ε), DTIME enc fun n => 2 ^ ⌈(n : ℝ) ^ ε⌉₊

/-- Membership characterization for `SUBEXP`. -/
theorem mem_SUBEXP_iff {α : Type*} {enc : α ↪ List Bool} {A : Set α} :
    A ∈ SUBEXP enc ↔ ∀ ε : ℝ, 0 < ε → A ∈ DTIME enc fun n => 2 ^ ⌈(n : ℝ) ^ ε⌉₊ := by
  simp only [SUBEXP, Set.mem_iInter]

/-- **Nondeterministic subexponential time `NSUBEXP`**:
`⋂_{ε > 0} NTIME enc (fun n => 2 ^ ⌈(n : ℝ) ^ ε⌉₊)` [AroraBarak09]. -/
@[expose] noncomputable def NSUBEXP {α : Type*} (enc : α ↪ List Bool) : Set (Set α) :=
  ⋂ (ε : ℝ), ⋂ (_ : 0 < ε), NTIME enc fun n => 2 ^ ⌈(n : ℝ) ^ ε⌉₊

/-- Membership characterization for `NSUBEXP`. -/
theorem mem_NSUBEXP_iff {α : Type*} {enc : α ↪ List Bool} {A : Set α} :
    A ∈ NSUBEXP enc ↔ ∀ ε : ℝ, 0 < ε → A ∈ NTIME enc fun n => 2 ^ ⌈(n : ℝ) ^ ε⌉₊ := by
  simp only [NSUBEXP, Set.mem_iInter]

/-- Deterministic subexponential time is contained in nondeterministic subexponential time. -/
theorem SUBEXP_subset_NSUBEXP {α : Type*} {enc : α ↪ List Bool} :
    SUBEXP enc ⊆ NSUBEXP enc := fun _ hA =>
  mem_NSUBEXP_iff.2 fun ε hε => DTIME_subset_NTIME (mem_SUBEXP_iff.1 hA ε hε)

end Cslib.Complexity
