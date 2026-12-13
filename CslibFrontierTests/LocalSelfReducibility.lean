/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Reduction.LocalSelfReducibility
import CslibFrontier.Computability.Complexity.Reduction.LocalSelfReducibility.Transfer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Equality
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words

/-!
# Local self-reduction clients

A native zero-query singleton and an empty-language self-reduction with a genuinely active
local query. Word tests distinguish ceiling from floor logarithms and reject changed prefixes,
changed lengths, increasing queries, and self-queries.
-/

public section

namespace Cslib.Complexity.LocalSelfReducibilityTest

open Turing.MultiTapeTM

example : LocalSelfReductionQuery [false, true] [false, false] := by decide

-- At length three the ceiling window has two bits, rather than one.
example : LocalSelfReductionQuery [false, true, false] [false, false, true] := by decide

example : ¬ LocalSelfReductionQuery [true, false] [false, false] := by decide
example : ¬ LocalSelfReductionQuery [false, true] [false] := by decide
example : ¬ LocalSelfReductionQuery [false, false] [false, true] := by decide
example : ¬ LocalSelfReductionQuery [false, true] [false, true] := by decide
example : ¬ LocalSelfReductionQuery [] [] := by decide
example : ¬ LocalSelfReductionQuery [true] [false] := by decide

/-- A satisfiable native language instance, including both singleton membership branches. -/
theorem singleton_mem_L : ({true} : Set Bool) ∈ L encBool :=
  ⟨id, ComputableInLogSpace.id, fun a => by simp⟩

example : LogSpaceTruthTableSelfReducible encBool ({true} : Set Bool) :=
  .of_mem_L singleton_mem_L

example : LogSpaceDTTSelfReducible encBool ({true} : Set Bool) :=
  .of_mem_L singleton_mem_L

example : LogSpaceCTTSelfReducible encBool ({true} : Set Bool) :=
  .of_mem_L singleton_mem_L

/-- One active query on `[false, true]`, and zero queries elsewhere.
This uses native equality/branching/count/query/evaluation certificates. -/
theorem empty_active : LogSpaceTruthTableSelfReducible encBits (∅ : Set (List Bool)) := by
  let r : List Bool → ℕ := fun x => if x = [false, true] then 1 else 0
  refine ⟨r, fun _ => [false, false], fun _ => false,
    ⟨⟨?_, ComputableInLogSpace.const _, ComputableInLogSpace.const _⟩, ?_⟩, ?_⟩
  · dsimp only [r]
    fun_prop
  · intro x i hi
    by_cases hx : x = [false, true]
    · subst x
      exact (by decide : LocalSelfReductionQuery [false, true] [false, false])
    · simp [r, hx] at hi
  · intro x
    simp

example (x : List Bool) :
    ¬ LocalSelfReductionQuery x x := fun h => h.ne rfl

example : LogSpaceTruthTableAutoreducible encBool ({true} : Set Bool) :=
  (LogSpaceDTTSelfReducible.of_mem_L singleton_mem_L).logSpaceTruthTableSelfReducible
    |>.logSpaceTruthTableAutoreducible

example : LogSpaceTruthTableAutoreducible encBool ({true} : Set Bool) :=
  (LogSpaceCTTSelfReducible.of_mem_L singleton_mem_L).logSpaceTruthTableSelfReducible
    |>.logSpaceTruthTableAutoreducible

example : truthTableUnaryDependency ({true} : Set Bool) true (fun _ : Unit => 2)
    (fun p => p.2 == 0) (fun p => p.2.headD false) () false = false := by
  simp [truthTableUnaryDependency]

example (a b : Bool) (hb : b = !a) : a = !b :=
  unary_bool_dependency_update Bool.not (by decide) hb

/-! ### Lemma 3.3 transfer clients with active self-query descent -/

/-- A bitstring language `B = {[false, true], [false, false]}` that locally `2-dtt`-self-reduces
`[false, true]` to `[false, false]` and accepts `[false, false]` as a zero-query base leaf. -/
private def twoWordB : Set (List Bool) := {[false, true], [false, false]}

private theorem twoWordB_kDTTSelfReducible :
    LogSpaceKDTTSelfReducible 2 encBits twoWordB := by
  let r : List Bool → ℕ := fun w => if w = [false, true] then 1 else 0
  let q : List Bool × ℕ → List Bool := fun _ => [false, false]
  let base : List Bool → Bool := fun w => decide (w = [false, false])
  refine ⟨r, q, base, ?_, .const _, ?_, ?_, ?_, ?_⟩
  · dsimp only [r]; fun_prop
  · dsimp only [base]; fun_prop
  · intro w; dsimp only [r]; split_ifs <;> omega
  · intro w i hi
    by_cases hw : w = [false, true]
    · subst hw; exact (by decide : LocalSelfReductionQuery [false, true] [false, false])
    · simp [r, hw] at hi
  · intro w
    by_cases hw : w = [false, true]
    · subst hw; simp [twoWordB, r, q]
    · simp [twoWordB, r, base, hw]

/-- Lemma 3.3(1) and (2) applied to `A = {true}` and `B = twoWordB`, where `B ≤_{1-tt}^L A` asks
a genuine self-query on `f true = [false, true]`, forcing descent to `[false, false]`. -/
example : LogSpaceTruthTableAutoreducible encBool ({true} : Set Bool) ∧
    LogSpaceKTruthTableAutoreducible 2 encBool ({true} : Set Bool) := by
  have hAB : LogSpaceReducible encBool encBits ({true} : Set Bool) twoWordB :=
    ⟨fun b => if b then [false, true] else [true, true], .of_finite _, fun b => by
      cases b <;> simp [twoWordB]⟩
  have hBA : LogSpaceKTruthTableReducible 1 encBits encBool twoWordB ({true} : Set Bool) := by
    let rB : List Bool → ℕ := fun w =>
      if w = [false, true] ∨ w = [false, false] then 1 else 0
    let qB : List Bool × ℕ → Bool := fun p => decide (p.1 = [false, true])
    let dB : List Bool × List Bool → Bool := fun p =>
      if p.1 = [false, true] then p.2.headD false
      else if p.1 = [false, false] then !p.2.headD false else false
    refine ⟨rB, qB, dB, ⟨?_, ?_, ?_, fun w => by dsimp only [rB]; split_ifs <;> omega⟩, fun w => ?_⟩
    · dsimp only [rB]
      refine (ComputableInLogSpace.ite
        (ComputableInLogSpace.bool_or
          (ComputableInLogSpace.equal .id (.const [false, true]))
          (ComputableInLogSpace.equal .id (.const [false, false])))
        (.const 1) (.const 0)).congr_fun fun w => by simp
    · dsimp only [qB]; fun_prop
    · dsimp only [dB]; fun_prop
    · by_cases h1 : w = [false, true]
      · subst h1; simp [twoWordB, rB, qB, dB, truthTableAnswers]
      · by_cases h2 : w = [false, false]
        · subst h2; simp [twoWordB, rB, qB, dB, truthTableAnswers]
        · simp [twoWordB, rB, dB, h1, h2]
  have hB2 : LogSpaceKTruthTableSelfReducible 2 encBits twoWordB :=
    twoWordB_kDTTSelfReducible.logSpaceKTruthTableSelfReducible
  exact ⟨hB2.logSpaceTruthTableSelfReducible.logSpaceTruthTableAutoreducible_of_reducible
      hAB hBA.logSpaceBTTReducible.logSpaceTruthTableReducible,
    hB2.logSpaceKTruthTableAutoreducible_of_reducible hAB hBA⟩

/-- Lemma 3.3(3) and (4) and their conjunctive duals applied to `A = {[true], [true, true]}` and
`B = twoWordB`, where `qB ([false, true], 0) = [true]` hits a self-query on `a = [true]`, together
with the sharp singleton and co-singleton obstructions. -/
example : LogSpaceDTTAutoreducible encBits ({[true], [true, true]} : Set (List Bool)) ∧
    LogSpaceKDTTAutoreducible 2 encBits ({[true], [true, true]} : Set (List Bool)) ∧
    LogSpaceCTTAutoreducible encBits ({[true], [true, true]}ᶜ : Set (List Bool)) ∧
    LogSpaceKCTTAutoreducible 2 encBits ({[true], [true, true]}ᶜ : Set (List Bool)) ∧
    ¬ LogSpaceDTTAutoreducible encBool ({true} : Set Bool) ∧
    ¬ LogSpaceCTTAutoreducible encBool ({true}ᶜ : Set Bool) := by
  let A : Set (List Bool) := {[true], [true, true]}
  have hAB : LogSpaceReducible encBits encBits A twoWordB := by
    refine ⟨fun a => if a = [true] ∨ a = [true, true] then [false, true] else [true, true], ?_,
      fun a => ?_⟩
    · refine (ComputableInLogSpace.ite
        (ComputableInLogSpace.bool_or
          (ComputableInLogSpace.equal .id (.const [true]))
          (ComputableInLogSpace.equal .id (.const [true, true])))
        (.const [false, true]) (.const [true, true])).congr_fun fun a => by simp
    · by_cases h : a = [true] ∨ a = [true, true]
      · rcases h with rfl | rfl <;> simp [A, twoWordB]
      · simp [A, twoWordB, h]
  have hBA : LogSpaceKDTTReducible 1 encBits encBits twoWordB A := by
    let rB : List Bool → ℕ := fun w =>
      if w = [false, true] ∨ w = [false, false] then 1 else 0
    let qB : List Bool × ℕ → List Bool := fun p =>
      if p.1 = [false, true] then [true] else [true, true]
    refine ⟨rB, qB, ⟨?_, ?_, fun w => by dsimp only [rB]; split_ifs <;> omega⟩, fun w => ?_⟩
    · dsimp only [rB]
      refine (ComputableInLogSpace.ite
        (ComputableInLogSpace.bool_or
          (ComputableInLogSpace.equal .id (.const [false, true]))
          (ComputableInLogSpace.equal .id (.const [false, false])))
        (.const 1) (.const 0)).congr_fun fun w => by simp
    · dsimp only [qB]; fun_prop
    · by_cases h1 : w = [false, true]
      · subst h1; simp [twoWordB, A, rB, qB]
      · by_cases h2 : w = [false, false]
        · subst h2; simp [twoWordB, A, rB, qB]
        · simp [twoWordB, A, rB, h1, h2]
  have hmem : ∀ a ∈ A, ∃ y ∈ A, y ≠ a := by
    rintro a (rfl | rfl)
    · exact ⟨[true, true], by simp [A], by decide⟩
    · exact ⟨[true], by simp [A], by decide⟩
  have hnotMem : ∀ a ∉ Aᶜ, ∃ n ∉ Aᶜ, n ≠ a := by
    simpa only [Set.mem_compl_iff, not_not] using hmem
  have hB_ctt : LogSpaceKCTTSelfReducible 2 encBits twoWordBᶜ :=
    logSpaceKDTTSelfReducible_iff_logSpaceKCTTSelfReducible_compl.mp twoWordB_kDTTSelfReducible
  have hBA_ctt : LogSpaceKCTTReducible 1 encBits encBits twoWordBᶜ Aᶜ :=
    dttReducibleBy_iff_cttReducibleBy_compl.mp hBA
  exact ⟨twoWordB_kDTTSelfReducible.logSpaceDTTSelfReducible.logSpaceDTTAutoreducible_of_reducible
      hAB hBA.logSpaceDTTReducible hmem,
    twoWordB_kDTTSelfReducible.logSpaceKDTTAutoreducible_of_reducible (by decide) hAB hBA hmem,
    hB_ctt.logSpaceCTTSelfReducible.logSpaceCTTAutoreducible_of_reducible
      hAB.compl (logSpaceDTTReducible_iff_logSpaceCTTReducible_compl.mp hBA.logSpaceDTTReducible)
      hnotMem,
    hB_ctt.logSpaceKCTTAutoreducible_of_reducible (by decide) hAB.compl hBA_ctt hnotMem,
    not_logSpaceDTTAutoreducible_singleton true,
    not_logSpaceCTTAutoreducible_compl_singleton true⟩

end Cslib.Complexity.LocalSelfReducibilityTest
