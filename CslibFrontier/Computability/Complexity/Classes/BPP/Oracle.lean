/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
public import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic

/-!
# Bounded-Error Probabilistic Polynomial Time with Oracles

Relativized bounded-error probabilistic polynomial time (`BPPWithOracle`) and randomized
polynomial-time Turing reducibility between promise problems (`PromiseBPPWithPromiseOracle`).

A language `L` belongs to `BPPWithOracle A enc` when a polynomial-time oracle algorithm with
access to the word language `A`, reading a polynomial-length random tape, decides `L` with
two-sided error at most `1 / 3`. A promise problem `X` belongs to
`PromiseBPPWithPromiseOracle Q encQ encA` when a single uniform strict polynomial-time oracle
program with a polynomial random-tape length solves `X` with two-sided error at most `1 / 3`
against every oracle language solving `Q`.

## Main definitions

- `Cslib.Complexity.BPPWithOracle`: bounded-error probabilistic polynomial time relative
  to a word oracle language.
- `Cslib.Complexity.PromiseBPPWithPromiseOracle`: bounded-error randomized polynomial-time
  Turing reducibility to a promise oracle.

## Main results

- `Cslib.Complexity.BPP_subset_BPPWithOracle`: unrelativized `BPP` is contained in
  `BPPWithOracle A`.
- `Cslib.Complexity.PWithOracle_subset_BPPWithOracle`: deterministic polynomial time
  relative to `A` is contained in `BPPWithOracle A`.
- `Cslib.Complexity.compl_mem_BPPWithOracle`: `BPPWithOracle A` is closed under
  complement.
- `Cslib.Complexity.BPPWithOracle_eq_BPP`: `BPP` relative to an oracle in `P` equals
  `BPP`.
- `Cslib.Complexity.PromiseBPP_subset_PromiseBPPWithPromiseOracle`: `PromiseBPP` is
  contained in `PromiseBPPWithPromiseOracle Q`.
- `Cslib.Complexity.compl_mem_PromiseBPPWithPromiseOracle`:
  `PromiseBPPWithPromiseOracle Q` is closed under complement.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM Cslib.Complexity

variable {α β : Type}

/-- Bounded-error probabilistic polynomial time relative to a word oracle language `A`: there exist
a polynomial coin-length bound `p` and a verifier `V : α × List Bool → Bool` computable in
polynomial time relative to `A` that decides `L` with two-sided error at most `1 / 3`. -/
@[expose] def BPPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool),
    ComputableInPolyTimeWithOracle A V (encPair enc encBits) encBool ∧
      DecidesWithBoundedError enc p V L}

/-- Bounded-error randomized polynomial-time Turing reducibility between promise problems:
a single strict polynomial-time oracle program reading `p(|encA a|)` random bits solves `X` with
two-sided error at most `1 / 3` against every oracle language solving `Q`. -/
@[expose] def PromiseBPPWithPromiseOracle (Q : PromiseProblem β)
    (encQ : β ↪ List Bool) (encA : α ↪ List Bool) : Set (PromiseProblem α) :=
  {X | ∃ p : Polynomial ℕ,
    PolyTimeOracleProgram (encPair encA encBits) encBool
      (fun A => Q.SolvedBy (fun b => @decide (encQ b ∈ A) (Classical.propDecidable _)))
      (fun V => X.SolvesWithBoundedError encA p V)}

/-- Every language in `BPP` lies in `BPP` relative to any oracle language `A`. -/
theorem BPP_subset_BPPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    BPP enc ⊆ BPPWithOracle A enc := fun _ ⟨p, V, hV, h⟩ =>
  ⟨p, V, hV.computableInPolyTimeWithOracle A, h⟩

/-- Every language decidable in deterministic polynomial time relative to `A` lies in
`BPPWithOracle A`. -/
theorem PWithOracle_subset_BPPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    PWithOracle A enc ⊆ BPPWithOracle A enc := by
  rintro L ⟨f, hf, hL⟩
  refine ⟨0, fun x => f x.1, hf.preprocess (ComputableInPolyTime.fst enc encBits),
    fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · simp [BoundedErrorAt, (hL a).mp ha]
  · have : f a = false := by simpa [hL a] using ha
    simp [BoundedErrorAt, this]

/-- `BPPWithOracle A` is closed under complement. -/
theorem compl_mem_BPPWithOracle {A : Set (List Bool)} {enc : α ↪ List Bool} {L : Set α}
    (hL : L ∈ BPPWithOracle A enc) : Lᶜ ∈ BPPWithOracle A enc := by
  obtain ⟨p, V, hV, h⟩ := hL
  exact ⟨p, fun x => !V x, hV.map ComputableInPolyTime.bool_not, h.compl⟩

/-- `BPP` relative to an oracle language in `P` equals `BPP`. -/
theorem BPPWithOracle_eq_BPP {A : Set (List Bool)} (hA : A ∈ P encBits) (enc : α ↪ List Bool) :
    BPPWithOracle A enc = BPP enc :=
  Set.Subset.antisymm
    (fun _ ⟨p, V, hV, h⟩ => ⟨p, V, hV.computableInPolyTime hA, h⟩)
    (BPP_subset_BPPWithOracle A enc)

/-- Every promise problem in `PromiseBPP` reduces to any promise oracle `Q`. -/
theorem PromiseBPP_subset_PromiseBPPWithPromiseOracle (Q : PromiseProblem β)
    (encQ : β ↪ List Bool) (encA : α ↪ List Bool) :
    PromiseBPP encA ⊆ PromiseBPPWithPromiseOracle Q encQ encA := by
  rintro X ⟨p, V, hV, hX⟩
  exact ⟨p, PolyTimeOracleProgram.of_polyTime hV fun _ _ => hX⟩

/-- `PromiseBPPWithPromiseOracle Q` is closed under complement. -/
theorem compl_mem_PromiseBPPWithPromiseOracle {Q : PromiseProblem β}
    {encQ : β ↪ List Bool} {encA : α ↪ List Bool} {X : PromiseProblem α}
    (hX : X ∈ PromiseBPPWithPromiseOracle Q encQ encA) :
    Xᶜ ∈ PromiseBPPWithPromiseOracle Q encQ encA := by
  obtain ⟨p, prog, hppt, hspec⟩ := hX
  refine ⟨p, fun x => (!·) <$> prog x, ?_, fun A hA => ?_⟩
  · simpa only [Cslib.OracleComp.interpret_map] using hppt.map ComputableInPolyTime.bool_not
  · have heq :
        (fun a => Cslib.OracleComp.interpret (m := Id) (languageOracle A) ((!·) <$> prog a)) =
          fun x => !Cslib.OracleComp.interpret (m := Id) (languageOracle A) (prog x) := by
      funext a
      rw [Cslib.OracleComp.interpret_map]
      rfl
    rw [heq]
    exact (hspec A hA).compl

end Cslib.Complexity
