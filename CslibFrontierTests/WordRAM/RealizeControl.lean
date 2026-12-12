/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Computability.WordRAM.Realization.Client.MemoryStack
import CslibFrontier.DataStructure.ApproximateMembership.WordRAM.QuotientFilter.Cluster
import CslibFrontier.DataStructure.PriorityQueue.Spec
import CslibFrontier.Tactic.Realize

set_option linter.hashCommand false
set_option linter.privateModule false
/-! ## WordRAMRealizeCompound -/

section WordRAMRealizeCompoundSection

/-!
# Compound and named guards in memory clients

The priority-queue predicate supplies an actual named disjunction/conjunction client. Further
fixtures require short-circuit execution to retain the safety and fit conditions only of reached
comparison operands, including operands whose encoded values already contain a host predicate.
-/


namespace CslibFrontierTests.WordRAMRealizeCompound

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure.PriorityQueue

private abbrev word : ℕ ↪ (Fin 1 → ℕ) := WordEncoding.encode
private abbrev pairWords : ℕ × ℕ ↪ (Fin 2 → ℕ) := WordEncoding.encode
private abbrev priorityWords : (ℕ × ℕ) × (ℕ × ℕ) ↪ (Fin 4 → ℕ) := WordEncoding.encode

/-- Select the smaller key, resolving equal-key ties by the smaller raw handle, directly through
the shared indexed-priority predicate. All four input words retain their explicit encoding. -/
theorem priority_choice_realizes : Realizes .exact
    (fun d : (ℕ × ℕ) × (ℕ × ℕ) =>
      if IndexedMinPQ.RawPrioLT d.1 d.2 then pure d.1 else pure d.2)
    (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
    (WordEncoding.encode (α := ℕ × ℕ)) (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

-- Key order takes precedence over handle order.
example : (Memory.spec 4).clientResult (Memory.State.init [])
    (if IndexedMinPQ.RawPrioLT (7, 1) (3, 2) then pure (7, 1) else pure (3, 2) :
      Memory.Prog (ℕ × ℕ)) = (7, 1) := by
  decide

-- Equal keys use the smaller handle; no successor of either key is computed.
example : (Memory.spec 8).clientResult (Memory.State.init [])
    (if IndexedMinPQ.RawPrioLT (7, 255) (3, 255) then pure (7, 255) else pure (3, 255) :
      Memory.Prog (ℕ × ℕ)) = (3, 255) := by
  decide

private def priorityAlias (a b : ℕ × ℕ) : Prop := IndexedMinPQ.RawPrioLT a b
private instance (a b : ℕ × ℕ) : Decidable (priorityAlias a b) :=
  inferInstanceAs (Decidable (IndexedMinPQ.RawPrioLT a b))

private def priorityAliasAgain (a b : ℕ × ℕ) : Prop := priorityAlias a b
private instance (a b : ℕ × ℕ) : Decidable (priorityAliasAgain a b) :=
  inferInstanceAs (Decidable (priorityAlias a b))

-- Transparent aliases compose without a client-written unfolding or nested-if restatement.
example : Realizes .exact
    (fun d : (ℕ × ℕ) × (ℕ × ℕ) =>
      if priorityAliasAgain d.1 d.2 then pure d.1 else pure d.2)
    priorityWords pairWords (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

-- A false first conjunct avoids the undefined quotient at n = 0.
example : Realizes .exact
    (fun n : ℕ => if n ≠ 0 ∧ 0 < n / n then pure n else pure 0) word word
    (fun _ _ _ => True) (fun _ _ => 0) := by
  realize
  omega

-- A true first disjunct likewise avoids that quotient.
example : Realizes .exact
    (fun n : ℕ => if n = 0 ∨ 0 < n / n then pure n else pure 0) word word
    (fun _ _ _ => True) (fun _ _ => 0) := by
  realize
  omega

-- Both short-circuit forms also protect exact subtraction below zero.
example : Realizes .exact
    (fun n : ℕ => if n ≠ 0 ∧ n - 1 < n then pure n else pure 0) word word
    (fun _ _ _ => True) (fun _ _ => 0) := by
  realize
  omega

example : Realizes .exact
    (fun n : ℕ => if n = 0 ∨ n - 1 < n then pure n else pure 0) word word
    (fun _ _ _ => True) (fun _ _ => 0) := by
  realize
  omega

-- The fitting increment is needed only when the first disjunct is false.
example : Realizes .exact
    (fun d : ℕ × ℕ => if d.1 = 0 ∨ d.2 + 1 ≤ d.1 then pure d.1 else pure d.2)
    pairWords word (fun w d _ => d.1 ≠ 0 → Fits w (d.2 + 1)) (fun _ _ => 0) := by
  realize
  exact h (by assumption)

-- The same reached-path condition is retained by conjunction.
example : Realizes .exact
    (fun d : ℕ × ℕ => if d.1 ≠ 0 ∧ d.2 + 1 ≤ d.1 then pure d.1 else pure d.2)
    pairWords word (fun w d _ => d.1 ≠ 0 → Fits w (d.2 + 1)) (fun _ _ => 0) := by
  realize
  exact h (by assumption)

example : True := by
  fail_if_success
    have _ : Realizes .exact
        (fun d : ℕ × ℕ => if d.1 = 0 ∨ d.2 + 1 ≤ d.1 then pure d.1 else pure d.2)
        pairWords word (fun _ _ _ => True) (fun _ _ => 0) := by
      realize
  trivial

-- Here the division by zero is reached, so the compound syntax must not hide its failure.
example : True := by
  fail_if_success
    have _ : Realizes .exact
        (fun n : ℕ => if n = 0 ∧ n / n = 0 then pure 0 else pure n) word word
        (fun _ _ _ => True) (fun _ _ => 0) := by
      realize
      omega
  trivial

-- Formula normalization composes with negation, nonstrict comparisons and returned choices.
example : Realizes .exact
    (fun d : ℕ × ℕ => pure
      (if ¬(d.1 ≤ d.2 ∧ ¬(d.1 = d.2)) ∨ d.1 = d.2 then d.1 else d.2))
    pairWords word (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

example : Realizes .exact
    (fun d : ℕ × ℕ => @ite (Memory.Prog ℕ) (d.1 ≤ d.2 ∧ d.2 ≠ 0)
      (Classical.propDecidable _) (pure d.1) (pure d.2))
    pairWords word (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

private def namedLe (a b : ℕ) : Prop := a ≤ b

-- Only the whole formula supplies decidability; its named leaf needs no separate instance.
example : Realizes .exact
    (fun d : ℕ × ℕ => @ite (Memory.Prog ℕ) (¬namedLe d.1 d.2)
      (Classical.propDecidable _) (pure d.1) (pure d.2))
    pairWords word (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

example : Realizes .exact
    (fun d : ℕ × ℕ => @ite (Memory.Prog ℕ) (namedLe d.1 d.2 ∧ d.2 ≠ 0)
      (Classical.propDecidable _) (pure d.1) (pure d.2))
    pairWords word (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

-- Standard arithmetic remains total on a reached zero-divisor path.
example : Realizes .standard
    (fun n : ℕ => if n = 0 ∧ n / n = 0 then pure 0 else pure n) word word
    (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

example : RealizesBounded .exact
    (fun d : ℕ × ℕ => if d.1 ≤ d.2 ∧ d.2 ≠ 0 then pure d.1 else pure d.2)
    pairWords word (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

private def selectedWords (P : ℕ → Prop) [DecidablePred P] : ℕ ↪ (Fin 2 → ℕ) where
  toFun n := ![if P n then 0 else 1, n]
  inj' := fun _ _ h => congrFun h 1

-- The host predicate inside an already encoded word must stay opaque while guards are expanded.
example (P : ℕ → Prop) [DecidablePred P] : Realizes .exact
    (fun n : ℕ =>
      if ((if P n then 0 else 1) ≤ n ∧ n ≠ 0) ∨
          (n = 0 ∧ (if P n then 0 else 1) = 0) then
        pure (if P n then 0 else 1) else pure n)
    (selectedWords P) word (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

private def wrappedHost (P : ℕ → Prop) (n : ℕ) : Prop := P n
private instance (P : ℕ → Prop) [DecidablePred P] (n : ℕ) : Decidable (wrappedHost P n) :=
  inferInstanceAs (Decidable (P n))

-- Naming an arbitrary runtime predicate does not supply a native comparison certificate.
example (P : ℕ → Prop) [DecidablePred P] : True := by
  fail_if_success
    have _ : Realizes .exact
        (fun n : ℕ => if wrappedHost P n then pure n else pure 0) word word
        (fun _ _ _ => True) (fun _ _ => 0) := by
      realize
  trivial

end CslibFrontierTests.WordRAMRealizeCompound

end WordRAMRealizeCompoundSection

/-! ## WordRAMRealizeGuards -/

section WordRAMRealizeGuardsSection

/-!
# Native branches for nonstrict and negated comparisons

The source guards stay in their ordinary natural-number notation. Nonstrict comparisons must
not require an increment of either operand, and reversing a comparison must retain the safety
conditions of the selected arithmetic path. Arbitrary opaque predicates remain outside the
supported branch grammar.
-/


namespace CslibFrontierTests.WordRAMRealizeGuards

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure.ApproximateMembership.QuotientFilter

private abbrev word : ℕ ↪ (Fin 1 → ℕ) := WordEncoding.encode
private abbrev pairWords : ℕ × ℕ ↪ (Fin 2 → ℕ) := WordEncoding.encode

-- Importing `Cluster` does not leak `memoryCost_bind'` into the global `simp` set.
example {α β : Type} (p : Memory.Prog α) (q : α → Memory.Prog β) (s : Memory.State) :
    memoryCost (p >>= q) s = memoryCost p s +
      memoryCost (q ((Memory.spec 0).clientResult s p)) ((Memory.spec 0).clientState s p) := by
  fail_if_success
    have _ : memoryCost (p >>= q) s = memoryCost p s +
        memoryCost (q ((Memory.spec 0).clientResult s p))
          ((Memory.spec 0).clientState s p) := by
      simp
  exact memoryCost_bind' p q s

private def selectedWords (P : ℕ → Prop) [DecidablePred P] : ℕ ↪ (Fin 2 → ℕ) where
  toFun n := ![if ¬P n then 0 else 1, n]
  inj' := fun _ _ h => congrFun h 1

-- Nonstrict comparisons select live words without an additional fit hypothesis.
/-- A non-strict word comparison requires no successor-fit premise. -/
theorem nonstrict_realizes : Realizes .exact
    (fun d : ℕ × ℕ => if d.1 ≤ d.2 then pure d.1 else pure d.2)
    (WordEncoding.encode (α := ℕ × ℕ)) (WordEncoding.encode (α := ℕ))
    (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

example : Realizes .exact
    (fun d : ℕ × ℕ => if d.1 ≥ d.2 then pure d.1 else pure d.2) pairWords word
    (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

-- Both disequality spellings compile as the opposite equality branch.
example : Realizes .exact
    (fun d : ℕ × ℕ => if d.1 ≠ d.2 then pure d.1 else pure d.2) pairWords word
    (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

example : Realizes .exact
    (fun d : ℕ × ℕ => if ¬(d.1 = d.2) then pure d.1 else pure d.2) pairWords word
    (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

-- Negating a strict comparison and repeated negation do not introduce new arithmetic.
example : Realizes .exact
    (fun d : ℕ × ℕ => if ¬(d.1 < d.2) then pure d.1 else pure d.2) pairWords word
    (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

example : Realizes .exact
    (fun d : ℕ × ℕ => if ¬¬(d.1 ≤ d.2) then pure d.1 else pure d.2) pairWords word
    (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

-- A comparison operand may already be encoded by a word whose host predicate is opaque.
-- Normalizing the guard must preserve that whole operand, including its internal selection.
example (P : ℕ → Prop) [DecidablePred P] : Realizes .exact
    (fun n : ℕ => if (if ¬P n then 0 else 1) ≤ n then
      pure (if ¬P n then 0 else 1) else pure n)
    (selectedWords P) word (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

-- Guard normalization also applies to returned choices inside constructors.
example : Realizes .exact
    (fun d : ℕ × ℕ => pure (d.1, if d.1 ≤ d.2 then d.1 else d.2)) pairWords pairWords
    (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

-- Decidability evidence is not part of the machine's comparison convention.
example : Realizes .exact
    (fun d : ℕ × ℕ => @ite (Memory.Prog ℕ) (d.1 ≤ d.2)
      (Classical.propDecidable _) (pure d.1) (pure d.2)) pairWords word
    (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

-- Equal largest words take the nonstrict branch even though their successors do not fit.
example : Fits 8 255 ∧ ¬Fits 8 (255 + 1) ∧
    (Memory.spec 8).clientResult (Memory.State.init [])
      (if (255 : ℕ) ≤ 255 then pure 7 else pure 9 : Memory.Prog ℕ) = 7 := by
  decide

-- A nonstrict test returning different branch values still charges its result constants.
example : Realizes .exact
    (fun d : ℕ × ℕ => if d.1 ≤ d.2 then pure 0 else pure 1) pairWords word
    (fun w _ _ => Fits w 1) (fun _ _ => 0) := by
  realize
  exact h

-- An actually computed operand must fit, even though the comparison itself needs no successor.
example : Realizes .exact
    (fun d : ℕ × ℕ => if d.1 ≤ d.2 + 1 then pure d.1 else pure d.2) pairWords word
    (fun w d _ => Fits w (d.2 + 1)) (fun _ _ => 0) := by
  realize
  exact h

example : True := by
  fail_if_success
    have _ : Realizes .exact
        (fun d : ℕ × ℕ => if d.1 ≤ d.2 + 1 then pure d.1 else pure d.2) pairWords word
        (fun _ _ _ => True) (fun _ _ => 0) := by
      realize
  trivial

-- The branch condition justifies exact subtraction precisely where that subtraction runs.
example : Realizes .exact
    (fun d : ℕ × ℕ => if d.2 ≤ d.1 then pure (d.1 - d.2) else pure 0) pairWords word
    (fun _ _ _ => True) (fun _ _ => 0) := by
  realize
  omega

example : Realizes .exact
    (fun d : ℕ × ℕ => if d.2 ≠ 0 then pure (d.1 / d.2) else pure 0) pairWords word
    (fun _ _ _ => True) (fun _ _ => 0) := by
  realize
  omega

-- Reversing that subtraction condition cannot make an undefined selected path admissible.
example : True := by
  fail_if_success
    have _ : Realizes .exact
        (fun d : ℕ × ℕ => if d.1 ≤ d.2 then pure (d.1 - d.2) else pure 0) pairWords word
        (fun _ _ _ => True) (fun _ _ => 0) := by
      realize
      omega
  trivial

example : Realizes .standard
    (fun d : ℕ × ℕ => if d.1 ≤ d.2 then pure (d.1 - d.2) else pure d.2) pairWords word
    (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

example : RealizesBounded .exact
    (fun d : ℕ × ℕ => if d.1 ≠ d.2 then pure (d.1, d.2) else pure (d.2, d.1))
    pairWords pairWords (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

-- Both migrated helpers accept a comparison bound at the largest two-bit word.
example : (Memory.spec 2).clientResult (Memory.State.init [])
    (scanStepTargetProg ⟨⟨default, 0, 0, 0, 3, 3⟩, ⟨0, 0, 0, 0, 0, 0, 0⟩, 3, 0⟩) = (1, 1) := by
  decide

example : (Memory.spec 2).clientResult (Memory.State.init [])
    (scanStepQueryProg ⟨⟨default, 0, 0, 0, 0, 3⟩, ⟨0, 0, 0, 0, 0, 0, 0⟩, 3, 0⟩) = 1 := by
  decide

/-- The migrated query really executes at width two with an encoded cutoff of three. The
comparison's former successor premise would fail here; arguments are already installed. -/
theorem maximum_cutoff_executes :
    let n := realizes_scanStepQuery.scratchSize
    let r := 30 + (1 + n + 1)
    let frontier : Fin r := ⟨0, by omega⟩
    let src : Fin 29 → Fin r := fun i => ⟨1 + i.val, by have := i.isLt; omega⟩
    let tmp : Fin (1 + n + 1) → Fin r := fun i => ⟨30 + i.val, by have := i.isLt; omega⟩
    let code := realizes_scanStepQuery.code frontier src tmp
    let C := realizes_scanStepQuery.factor
    let result := tmp 0
    let cutoff := src 19
    let x : Data r := ⟨fun i => if i.val = 20 ∨ i.val = 28 then 3 else 0, fun _ => 0⟩
    ¬code.ReadsWidth ∧ x.Bounded 2 ∧ x.regs cutoff = 3 ∧ x.regs result = 0 ∧
      ∃ y, ExecWithin 2 code x y C ∧ y.regs result = 1 ∧ y.mem = x.mem := by
  let n := realizes_scanStepQuery.scratchSize
  let r := 30 + (1 + n + 1)
  let frontier : Fin r := ⟨0, by omega⟩
  let src : Fin 29 → Fin r := fun i => ⟨1 + i.val, by have := i.isLt; omega⟩
  let tmp : Fin (1 + n + 1) → Fin r := fun i => ⟨30 + i.val, by have := i.isLt; omega⟩
  have hi : Function.Injective tmp := by
    intro i j h
    apply Fin.ext
    have := congrArg Fin.val h
    dsimp only [tmp] at this
    omega
  have hd (i : Fin 29) (j : Fin (1 + n + 1)) : src i ≠ tmp j := by
    intro h
    have := congrArg Fin.val h
    dsimp only [src, tmp] at this
    have := i.isLt
    omega
  have hf (j : Fin (1 + n + 1)) : tmp j ≠ frontier := by
    intro h
    have := congrArg Fin.val h
    dsimp only [tmp, frontier] at this
    omega
  have hs (i : Fin 29) : src i ≠ frontier := by
    intro h
    have := congrArg Fin.val h
    dsimp only [src, frontier] at this
    omega
  -- `runs = 3` (word 27) is compared with `occA1 = 3` (word 19).
  let d : ScanStepCtx := ⟨⟨default, 0, 0, 0, 0, 3⟩, ⟨0, 0, 0, 0, 0, 0, 0⟩, 3, 0⟩
  let x : Data r := ⟨fun i => if i.val = 20 ∨ i.val = 28 then 3 else 0, fun _ => 0⟩
  have hx : x.Bounded 2 := by
    constructor
    · intro i
      change Fits 2 (if i.val = 20 ∨ i.val = 28 then 3 else 0)
      split_ifs <;> decide
    · intro a
      exact fits_zero 2
  have hin : x.regs ∘ src = WordEncoding.encode d := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨hnw, hrun⟩ := realizes_scanStepQuery.code_spec frontier src tmp hi hd hf hs
  obtain ⟨y, hy, hm, ho, _⟩ := hrun 2 d x hx hin (by decide)
    (validHistory_scanStepQuery 2 _ d)
  have hout := ho 0
  change y.regs (tmp 0) = 1 at hout
  refine ⟨hnw, hx, rfl, rfl, y, ?_, hout, congrArg Memory.State.mem hm⟩
  simpa only [memoryCost_scanStepQuery, Nat.zero_add, Nat.add_zero, Nat.mul_one] using hy

-- These are runtime host predicates, rather than one supported comparison between words.
example (P : ℕ → Prop) [DecidablePred P] : True := by
  fail_if_success
    have _ : Realizes .exact
        (fun n : ℕ => if P n then pure 1 else pure 0) word word
        (fun w _ _ => Fits w 1) (fun _ _ => 0) := by
      realize
  trivial

example : Realizes .exact
    (fun d : ℕ × ℕ => if d.1 ≤ d.2 ∧ d.2 ≠ 0 then pure d.1 else pure d.2)
    pairWords word (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

end CslibFrontierTests.WordRAMRealizeGuards

end WordRAMRealizeGuardsSection

/-! ## WordRAMRealizeIterateCapture -/

section WordRAMRealizeIterateCaptureSection

/-!
# Iteration steps retain runtime captures

The explicit loop environment can be `Unit` while the step closes over other live runtime words.
The same source, input encoding, per-step memory query and zero local-work grading are retained.
-/


namespace Cslib.WordRAM.Realization.Tests.IterateCapture

open Cslib.DataStructure

/-- The read address is captured; neither the initial state nor the count selects native code. -/
theorem captured_read : Realizes .exact
    (fun d : Fin 3 → ℕ => iterate (fun _ : Unit × ℕ => Memory.read (d 0)) () (d 1) (d 2))
    (.refl _) (WordEncoding.encode (α := ℕ)) (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

/-- Captures are also adapted when the explicit loop argument is the whole environment. -/
theorem captured_read_whole : Realizes .exact
    (fun d : Fin 3 → ℕ =>
      iterate (fun _ : (Fin 3 → ℕ) × ℕ => Memory.read (d 0)) d (d 1) (d 2))
    (.refl _) (WordEncoding.encode (α := ℕ)) (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

/-- A separately certified call keeps its domain at every reached memory, in the original
captured source's terms rather than an auxiliary environment chosen by the frontend. -/
theorem captured_call (m : ℕ × ℕ → Memory.Prog ℕ)
    (P : ℕ → ℕ × ℕ → Memory.State → Prop)
    (hm : Realizes .exact m (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := ℕ)) P (fun _ _ => 0)) :
    Realizes .exact
      (fun d : Fin 3 → ℕ => iterate (fun _ : Unit × ℕ => do
        let v ← Memory.read (d 0)
        m (d 0, v)) () (d 1) (d 2))
      (.refl _) (WordEncoding.encode (α := ℕ))
      (fun w d s => iterationSafe
        (fun _ : Unit × ℕ => do let v ← Memory.read (d 0); m (d 0, v))
        (fun w _ s => P w (d 0, s.mem (d 0)) s) w () (d 1) (d 2) s)
      (fun _ _ => 0) := by
  realize
  exact h

/-- The same emitted body handles distinct captured addresses and zero/two iterations.
Both executions retain every initial memory cell; the query count remains charged. -/
theorem same_body_distinct_environments :
    let n := captured_read.scratchSize
    let r := 4 + (1 + n + 1)
    let frontier : Fin r := ⟨0, by omega⟩
    let src : Fin 3 → Fin r := fun i => ⟨1 + i.val, by omega⟩
    let tmp : Fin (1 + n + 1) → Fin r := fun i => ⟨4 + i.val, by omega⟩
    let code := captured_read.code frontier src tmp
    let C := captured_read.factor
    let result := tmp 0
    let x₀ : Data r := ⟨fun i => if i.val = 0 then 3 else
      if i.val = 1 then 1 else if i.val = 3 then 5 else 0, fun _ => 7⟩
    let x₁ : Data r := ⟨fun i => if i.val = 0 then 3 else
      if i.val = 1 ∨ i.val = 2 then 2 else 0, fun _ => 7⟩
    ¬code.ReadsWidth ∧ x₀.Bounded 3 ∧ x₁.Bounded 3 ∧
      x₀.regs result = 0 ∧ x₁.regs result = 0 ∧
      (∃ y₀, ExecWithin 3 code x₀ y₀ C ∧ y₀.regs result = 5 ∧ y₀.mem = x₀.mem) ∧
      (∃ y₁, ExecWithin 3 code x₁ y₁ (3 * C) ∧ y₁.regs result = 7 ∧ y₁.mem = x₁.mem) := by
  let n := captured_read.scratchSize
  let r := 4 + (1 + n + 1)
  let frontier : Fin r := ⟨0, by omega⟩
  let src : Fin 3 → Fin r := fun i => ⟨1 + i.val, by omega⟩
  let tmp : Fin (1 + n + 1) → Fin r := fun i => ⟨4 + i.val, by omega⟩
  let result := tmp 0
  have hi : Function.Injective tmp := by
    intro i j h
    apply Fin.ext
    have := congrArg Fin.val h
    dsimp only [tmp] at this
    omega
  have hd (i : Fin 3) (j : Fin (1 + n + 1)) : src i ≠ tmp j := by
    intro h
    have := congrArg Fin.val h
    dsimp only [src, tmp] at this
    have := i.isLt
    omega
  have hf (j : Fin (1 + n + 1)) : tmp j ≠ frontier := by
    intro h
    have := congrArg Fin.val h
    dsimp only [tmp, frontier] at this
    omega
  have hs (i : Fin 3) : src i ≠ frontier := by
    intro h
    have := congrArg Fin.val h
    dsimp only [src, frontier] at this
    omega
  let d₀ : Fin 3 → ℕ := ![1, 0, 5]
  let d₁ : Fin 3 → ℕ := ![2, 2, 0]
  let x₀ : Data r := ⟨fun i => if i.val = 0 then 3 else
    if i.val = 1 then 1 else if i.val = 3 then 5 else 0, fun _ => 7⟩
  let x₁ : Data r := ⟨fun i => if i.val = 0 then 3 else
    if i.val = 1 ∨ i.val = 2 then 2 else 0, fun _ => 7⟩
  have hx₀ : x₀.Bounded 3 := by
    constructor
    · intro i
      change Fits 3 (if i.val = 0 then 3 else
        if i.val = 1 then 1 else if i.val = 3 then 5 else 0)
      split_ifs <;> decide
    · intro a
      change Fits 3 7
      decide
  have hx₁ : x₁.Bounded 3 := by
    constructor
    · intro i
      change Fits 3 (if i.val = 0 then 3 else if i.val = 1 ∨ i.val = 2 then 2 else 0)
      split_ifs <;> decide
    · intro a
      change Fits 3 7
      decide
  have hin₀ : x₀.regs ∘ src = d₀ := by funext i; fin_cases i <;> rfl
  have hin₁ : x₁.regs ∘ src = d₁ := by funext i; fin_cases i <;> rfl
  obtain ⟨hnw, hrun⟩ := captured_read.code_spec frontier src tmp hi hd hf hs
  obtain ⟨y₀, hy₀, hm₀, ho₀, _⟩ := hrun 3 d₀ x₀ hx₀ hin₀ trivial (by trivial)
  obtain ⟨y₁, hy₁, hm₁, ho₁, _⟩ := hrun 3 d₁ x₁ hx₁ hin₁ trivial (by
    change 2 < 3 ∧ 2 < 3 ∧ True
    decide)
  have hc₀ : memoryCost (iterate (fun _ : Unit × ℕ => Memory.read (d₀ 0)) () (d₀ 1)
      (d₀ 2)) (memoryState frontier x₀) = 0 := rfl
  have hc₁ : memoryCost (iterate (fun _ : Unit × ℕ => Memory.read (d₁ 0)) () (d₁ 1)
      (d₁ 2)) (memoryState frontier x₁) = 2 := rfl
  have hy₀' : ExecWithin 3 (captured_read.code frontier src tmp) x₀ y₀ captured_read.factor := by
    simpa only [hc₀, Nat.zero_add, Nat.add_zero, Nat.mul_one]
      using hy₀
  have hy₁' : ExecWithin 3 (captured_read.code frontier src tmp) x₁ y₁
      (3 * captured_read.factor) := by
    simpa only [hc₁, Nat.add_zero, Nat.reduceAdd, Nat.mul_comm]
      using hy₁
  exact ⟨hnw, hx₀, hx₁, rfl, rfl, ⟨y₀, hy₀', ho₀ 0, congrArg Memory.State.mem hm₀⟩,
    ⟨y₁, hy₁', ho₁ 0, congrArg Memory.State.mem hm₁⟩⟩

end Cslib.WordRAM.Realization.Tests.IterateCapture

end WordRAMRealizeIterateCaptureSection

/-! ## WordRAMRealizeSuccessorWhile -/

section WordRAMRealizeSuccessorWhileSection

/-!
# Successor lower bounds in native while guards

A queryful countdown stops at a supplied threshold. Its source writes `n + 1 ≤ k` or
`Nat.succ n ≤ k`; the native comparison must use `n < k` without computing a possibly
overflowing successor. The ghost cutoff still bounds every iteration and is not truncated.
-/


namespace CslibFrontierTests.WordRAMRealizeSuccessorWhile

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

private abbrev word : ℕ ↪ (Fin 1 → ℕ) := WordEncoding.encode
private abbrev pairWords : ℕ × ℕ ↪ (Fin 2 → ℕ) := WordEncoding.encode

private def decrement (d : ℕ × ℕ) : Memory.Prog ℕ := do
  let _ ← Memory.read d.1
  pure (d.2 - 1)

/-- Count down the second word to the first, reading the threshold address on each iteration. -/
def successorCountdown (d : ℕ × ℕ) : Memory.Prog ℕ :=
  boundedWhile (fun n k => n + 1 ≤ k) decrement d.1 d.2 d.2

/-- The successor in the source guard is not an executed addition and needs no fit premise. -/
theorem successor_countdown_realizes : Realizes .exact successorCountdown
    (WordEncoding.encode (α := ℕ × ℕ)) (WordEncoding.encode (α := ℕ))
    (fun _ _ _ => True) (fun _ _ => 0) := by
  realize
  intro hv
  refine whileSafe_of_measure _ _ _ w _ (fun _ _ => True) (fun k _ => k)
    (fun k _ _ hk hg => by omega)
    (fun k t _ hg _ => ⟨by omega, trivial, ?_⟩) trivial le_rfl hv
  change k - 1 < k
  omega

-- Reversed nonstrict notation has the same successor lower bound.
example : Realizes .exact
    (fun d : ℕ × ℕ => boundedWhile (fun n k => k ≥ n + 1) decrement d.1 d.2 d.2)
    pairWords word (fun _ _ _ => True) (fun _ _ => 0) := by
  realize
  intro hv
  refine whileSafe_of_measure _ _ _ w _ (fun _ _ => True) (fun k _ => k)
    (fun k _ _ hk hg => by omega)
    (fun k t _ hg _ => ⟨by omega, trivial, ?_⟩) trivial le_rfl hv
  change k - 1 < k
  omega

-- The constructor spelling of successor has the same source and native domain.
example : Realizes .exact
    (fun d : ℕ × ℕ => boundedWhile (fun n k => Nat.succ n ≤ k) decrement d.1 d.2 d.2)
    pairWords word (fun _ _ _ => True) (fun _ _ => 0) := by
  realize
  intro hv
  refine whileSafe_of_measure _ _ _ w _ (fun _ _ => True) (fun k _ => k)
    (fun k _ _ hk hg => by omega)
    (fun k t _ hg _ => ⟨by omega, trivial, ?_⟩) trivial le_rfl hv
  change k - 1 < k
  omega

private def above (n k : ℕ) : Prop := n + 1 ≤ k
private instance (n k : ℕ) : Decidable (above n k) := inferInstanceAs (Decidable (n + 1 ≤ k))

-- A named guard keeps its original domain and accepts a noncanonical decidability instance.
example : Realizes .exact
    (fun d : ℕ × ℕ => @boundedWhile _ _ above
      (fun _ _ => Classical.propDecidable _) decrement d.1 d.2 d.2)
    pairWords word (fun _ _ _ => True) (fun _ _ => 0) := by
  realize
  intro hv
  refine @whileSafe_of_measure _ _ _ (fun _ _ => Classical.propDecidable _) _ _ w _
    (fun _ _ => True) (fun k _ => k)
    (fun k _ _ hk hg => by dsimp only [above] at hg; omega)
    (fun k t _ hg _ => ⟨?_, trivial, ?_⟩) _ _ _ trivial le_rfl hv
  · dsimp only [above] at hg
    omega
  · change k - 1 < k
    dsimp only [above] at hg
    omega

private abbrev two : ℕ := 2

-- Only the literal's predecessor 1 is installed, so word width one already suffices.
example : Realizes .exact
    (fun k : ℕ => boundedWhile (fun _ k => two ≤ k) decrement 0 k k)
    word word (fun w _ _ => Fits w 1) (fun _ _ => 0) := by
  realize
  · exact h
  · intro hv
    refine whileSafe_of_measure _ _ _ w _ (fun _ _ => True) (fun k _ => k)
      (fun k _ _ hk hg => by dsimp only [two] at hg; omega)
      (fun k t _ hg _ => ⟨by dsimp only [two] at hg; omega, trivial, ?_⟩)
      trivial le_rfl hv
    change k - 1 < k
    dsimp only [two] at hg
    omega

-- Basis selection does not change the comparison or nontruncation requirement.
example : Realizes .standard successorCountdown pairWords word
    (fun _ _ _ => True) (fun _ _ => 0) := by
  realize
  intro hv
  have hkfit : Fits w d.2 := hwords 1
  refine whileSafe_of_measure _ _ _ w _ (fun k _ => k ≤ d.2) (fun k _ => k)
    (fun k _ _ hk hg => by omega)
    (fun k t hi hg _ => ⟨hkfit.of_le (by omega), ?_, ?_⟩) le_rfl le_rfl hv
  · change k - 1 ≤ d.2
    omega
  · change k - 1 < k
    omega

example : RealizesBounded .exact successorCountdown pairWords word
    (fun _ _ _ => True) (fun _ _ => 0) := by
  realize
  intro hv
  refine whileSafe_of_measure _ _ _ w _ (fun _ _ => True) (fun k _ => k)
    (fun k _ _ hk hg => by omega)
    (fun k t _ hg _ => ⟨by omega, trivial, ?_⟩) trivial le_rfl hv
  change k - 1 < k
  omega

-- Normalizing the outer successor does not waive fit for an actually computed predecessor.
example : Realizes .exact
    (fun d : ℕ × ℕ => boundedWhile (fun n k => (n + 1) + 1 ≤ k) decrement d.1 d.2 d.2)
    pairWords word (fun w d _ => Fits w (d.1 + 1)) (fun _ _ => 0) := by
  realize
  · exact h
  · intro hv
    refine whileSafe_of_measure _ _ _ w _ (fun _ _ => True) (fun k _ => k)
      (fun k _ _ hk hg => by omega)
      (fun k t _ hg _ => ⟨by omega, trivial, ?_⟩) trivial le_rfl hv
    change k - 1 < k
    omega

example : True := by
  fail_if_success
    have _ : Realizes .exact
        (fun d : ℕ × ℕ => boundedWhile (fun n k => (n + 1) + 1 ≤ k) decrement d.1 d.2 d.2)
        pairWords word (fun _ _ _ => True) (fun _ _ => 0) := by
      realize
      all_goals
        try
          intro hv
          refine whileSafe_of_measure _ _ _ w _ (fun _ _ => True) (fun k _ => k)
            (fun k _ _ hk hg => by omega)
            (fun k t _ hg _ => ⟨by omega, trivial, ?_⟩) trivial le_rfl hv
          change k - 1 < k
          omega
      all_goals omega
  trivial

-- The source has a fitting nonempty run and stops at the requested threshold.
example : Fits 3 1 ∧ Fits 3 4 ∧
    (Memory.spec 3).clientResult (Memory.State.init [0, 0]) (successorCountdown (1, 4)) = 1 := by
  decide

-- Width zero is also a valid false-guard boundary: no successor fits, and no body runs.
example : Fits 0 0 ∧ ¬Fits 0 (0 + 1) ∧
    (Memory.spec 0).clientResult (Memory.State.init []) (successorCountdown (0, 0)) = 0 ∧
    whileSafe (fun n k => n + 1 ≤ k) decrement (fun _ _ _ => True)
      0 0 0 0 (Memory.State.init []) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change ¬(0 + 1 ≤ 0)
  decide

/-- At a maximal threshold the actual native code exits with no overflow and no memory query,
even though the successor mentioned by the source does not fit the word width. -/
theorem maximal_threshold_executes :
    let n := successor_countdown_realizes.scratchSize
    let r := 3 + (1 + n + 1)
    let frontier : Fin r := ⟨0, by omega⟩
    let src : Fin 2 → Fin r := fun i => ⟨1 + i.val, by have := i.isLt; omega⟩
    let tmp : Fin (1 + n + 1) → Fin r := fun i => ⟨3 + i.val, by have := i.isLt; omega⟩
    let code := successor_countdown_realizes.code frontier src tmp
    let C := successor_countdown_realizes.factor
    let result := tmp 0
    let threshold := src 0
    let x : Data r := ⟨fun i => if i.val = 1 ∨ i.val = 2 then 3 else 0, fun _ => 0⟩
    ¬code.ReadsWidth ∧ x.Bounded 2 ∧ x.regs threshold = 3 ∧ x.regs result = 0 ∧
      ¬Fits 2 (3 + 1) ∧
      ∃ y, ExecWithin 2 code x y C ∧ y.regs result = 3 ∧ y.mem = x.mem := by
  let n := successor_countdown_realizes.scratchSize
  let r := 3 + (1 + n + 1)
  let frontier : Fin r := ⟨0, by omega⟩
  let src : Fin 2 → Fin r := fun i => ⟨1 + i.val, by have := i.isLt; omega⟩
  let tmp : Fin (1 + n + 1) → Fin r := fun i => ⟨3 + i.val, by have := i.isLt; omega⟩
  have hi : Function.Injective tmp := by
    intro i j h
    apply Fin.ext
    have := congrArg Fin.val h
    dsimp only [tmp] at this
    omega
  have hd (i : Fin 2) (j : Fin (1 + n + 1)) : src i ≠ tmp j := by
    intro h
    have := congrArg Fin.val h
    dsimp only [src, tmp] at this
    have := i.isLt
    omega
  have hf (j : Fin (1 + n + 1)) : tmp j ≠ frontier := by
    intro h
    have := congrArg Fin.val h
    dsimp only [tmp, frontier] at this
    omega
  have hs (i : Fin 2) : src i ≠ frontier := by
    intro h
    have := congrArg Fin.val h
    dsimp only [src, frontier] at this
    omega
  let x : Data r := ⟨fun i => if i.val = 1 ∨ i.val = 2 then 3 else 0, fun _ => 0⟩
  have hx : x.Bounded 2 := by
    constructor
    · intro i
      change Fits 2 (if i.val = 1 ∨ i.val = 2 then 3 else 0)
      split_ifs <;> decide
    · intro a
      exact fits_zero 2
  have hin : x.regs ∘ src = WordEncoding.encode (3, 3) := by
    funext i
    fin_cases i <;> rfl
  have hp : successorCountdown (3, 3) = pure 3 := by
    simp [successorCountdown, boundedWhile]
  obtain ⟨hnw, hrun⟩ := successor_countdown_realizes.code_spec frontier src tmp hi hd hf hs
  obtain ⟨y, hy, hm, ho, _⟩ := hrun 2 (3, 3) x hx hin trivial (by
    rw [hp, StateTransitionSpec.clientHistory_pure]
    trivial)
  have hout := ho 0
  change y.regs (tmp 0) = 3 at hout
  refine ⟨hnw, hx, rfl, rfl, by decide, y, ?_, hout, congrArg Memory.State.mem hm⟩
  simpa only [hp, memoryCost_pure, Nat.zero_add, Nat.add_zero, Nat.mul_one] using hy

-- A computed state expression is still rejected during guard parsing, before domain synthesis.
/--
error: realize: a loop guard compares words; the operand
  a + a
depends on the loop state but is not one of its words
-/
#guard_msgs in
example : Realizes .exact
    (fun d : ℕ × ℕ => boundedWhile (fun n k => n + 1 ≤ k + k) decrement d.1 d.2 d.2)
    pairWords word (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

/--
error: realize: a loop guard must be `a = b`, `a < b`, `a > b`, `a ≠ 0` or `a + 1 ≤ b` on words, got
  P a
-/
#guard_msgs in
example (P : ℕ → Prop) [DecidablePred P] : Realizes .exact
    (fun k : ℕ => boundedWhile (fun _ k => P k) decrement 0 k k)
    word word (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

end CslibFrontierTests.WordRAMRealizeSuccessorWhile

end WordRAMRealizeSuccessorWhileSection

/-! ## WordRAMRealizeWhile -/

section WordRAMRealizeWhileSection

/-! `realize` on guarded loops (`boundedWhile`).

Three loop shapes the migrations need, each closed by `realize` and a short discharge of the loop
domain it leaves: a countdown whose body reads memory, the queue's transfer between two array
stacks counted down by the items left, and a sift-shaped descent `i ↦ 2i + 1` with logarithmic
rank. Guards are written in the client's terms (`0 < r`, `r ≠ 0`, `i < n`), with any
decidability instance; `realize` tests them natively and computes the `0` of `0 < r` before the
loop. The cutoff is a ghost bound, never computed. The controls pin the unsupported forms and
show that a truncating cutoff leaves an unsatisfiable domain. -/

namespace CslibFrontierTests.WordRAMRealizeWhile

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization MemoryStack

/-- One word. -/
abbrev word : ℕ ↪ (Fin 1 → ℕ) := (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding

/-- Two words. -/
abbrev pairWords : ℕ × ℕ ↪ (Fin 2 → ℕ) :=
  (word.prodMap word).trans (Fin.appendEquiv 1 1).toEmbedding

/-! ## A countdown whose body reads memory -/

/-- Load the count at `b`, then count it down, reading the cell after `b` on every step. -/
def countdown (b : ℕ) : Memory.Prog ℕ := do
  let n ← Memory.read b
  boundedWhile (fun _ r => 0 < r) (fun (c, r) => do
    let _ ← Memory.read c
    pure (r - 1)) (b + 1) n n

/-- The remaining count is the rank, and the loaded count the cutoff. -/
example : Realizes .exact countdown word word (fun w b _ => Fits w (b + 1)) (fun _ _ => 0) := by
  set_option realize.stageLoopEnv true in realize
  · exact h
  intro hv
  refine whileSafe_of_measure _ _ _ w _ (fun _ _ => True) (fun r _ => r)
    (fun r _ _ hr hg => by omega) (fun r t _ hg _ => ⟨hg, trivial, ?_⟩) trivial le_rfl hv
  change r - 1 < r
  omega

/-- The same countdown with the guard `r ≠ 0` under a classical decidability instance. -/
noncomputable def countdownNe (b : ℕ) : Memory.Prog ℕ := do
  let n ← Memory.read b
  @boundedWhile _ _ (fun _ r => r ≠ 0) (fun _ _ => Classical.propDecidable _) (fun (c, r) => do
    let _ ← Memory.read c
    pure (r - 1)) (b + 1) n n

/-- `r ≠ 0` is tested as `0 < r`, whatever its decidability instance. -/
example : Realizes .exact countdownNe word word (fun w b _ => Fits w (b + 1)) (fun _ _ => 0) := by
  set_option realize.stageLoopEnv true in realize
  · exact h
  intro hv
  refine @whileSafe_of_measure _ _ _ (fun _ _ => Classical.propDecidable _) _ _ w _
    (fun _ _ => True) (fun r _ => r) (fun r _ _ hr hg => hg hr)
    (fun r t _ hg _ => ⟨by omega, trivial, ?_⟩) _ _ _ trivial le_rfl hv
  change r - 1 < r
  omega

/-- Count up to `b`, reading `b` on every step: the guard and the step capture the environment,
and the loop's own environment is `()`. -/
def countUp (b : ℕ) : Memory.Prog ℕ :=
  boundedWhile (fun _ r => r < b) (fun ((_ : Unit), r) => do
    let _ ← Memory.read b
    pure (r + 1)) () b 0

/-- The distance to `b` is the rank. -/
example : Realizes .exact countUp word word (fun w b _ => Fits w (b + 1)) (fun _ _ => 0) := by
  realize
  intro hv
  refine whileSafe_of_measure _ _ _ w _ (fun r _ => r ≤ d) (fun r _ => d - r)
    (fun r _ _ hr hg => by omega) (fun r t hi hg _ => ⟨h.of_le (by omega), ?_, ?_⟩)
    (Nat.zero_le _) (by omega) hv
  · change r + 1 ≤ d
    omega
  · change d - (r + 1) < d - r
    omega

/-! ## The queue's transfer, counted down by the items left -/

/-- Front and rear stack layouts. -/
def queueWords : Stack.Memory.Layout × Stack.Memory.Layout ↪ (Fin 8 → ℕ) :=
  (layoutWords.prodMap layoutWords).trans (Fin.appendEquiv 4 4).toEmbedding

/-- One transfer step: pop the rear; push a popped item on the front and count down, and stop on
an empty rear. -/
def transferStep (F R : Stack.Memory.Layout) (r : ℕ) : Memory.Prog ℕ := do
  match ← Stack.Memory.pop R with
  | none => pure 0
  | some v => do
    Stack.Memory.push F v
    pure (r - 1)

/-- Read the rear's size, then move that many items while some remain. -/
def transfer : Stack.Memory.Layout × Stack.Memory.Layout → Memory.Prog ℕ
  | (F, R) => do
    let n ← Stack.Memory.size R
    boundedWhile (fun _ r => 0 < r) (fun ((F, R), r) => transferStep F R r) (F, R) n n

/-- What one step needs at a reached memory: a nonempty rear's top item and the front's next
slot are addressable, and the front's count can grow. -/
def StepReady (w : ℕ) (F R : Stack.Memory.Layout) (s : Memory.State) : Prop :=
  s.mem R.count.base ≠ 0 → Fits w (R.items.base + (s.mem R.count.base - 1)) ∧
    Fits w (F.items.base + s.mem F.count.base) ∧ Fits w (s.mem F.count.base + 1)

set_option maxHeartbeats 40000 in
-- Performance guard: about 3k heartbeats are needed, side conditions included.
/-- `realize` certifies the size query and the loop, with the pop's `match` and the push in the
body. Each step's domain follows from `StepReady` at the reached memory. What remains,
`whileSafe … StepReady …`, is what a queue migration discharges with its transfer invariant
(`whileSafe_of_measure`, rank `r`). -/
example : Realizes .exact transfer queueWords word
    (fun w (F, R) s => F.count.base ≠ R.count.base ∧
      whileSafe (fun _ r => 0 < r) (fun ((F, R), r) => transferStep F R r)
        (fun w ((F, R), _) s => StepReady w F R s) w (F, R) (s.mem R.count.base)
        (s.mem R.count.base) s)
    (fun _ _ => 0) := by
  realize
  intro _
  refine whileSafe_imp _ _ (fun _ => Iff.rfl) (fun _ => rfl) (fun r t hg hr => ?_) h.2
  by_cases hc : t.mem d.2.count.base = 0
  · simp [hc, Stack.Memory.runClient_pop_of_eq_zero _ t hc, StateTransitionSpec.clientResult]
  · obtain ⟨h₁, h₂, h₃⟩ := hr hc
    simp only [hc, ↓reduceIte, StateTransitionSpec.clientResult, StateTransitionSpec.clientState,
      Stack.Memory.runClient_pop_of_pos _ t hc, optionWords_some, Matrix.cons_val_zero,
      Nat.one_ne_zero, Function.update_of_ne h.1]
    exact ⟨⟨⟨by omega, h₁⟩, by omega, h₃.of_le (by omega)⟩, ⟨h₂, h₃⟩, hg⟩

/-! ## A sift-shaped descent with logarithmic rank -/

/-- Descend from the root of a heap of size `n` at `b` through left children `i ↦ 2i + 1`,
reading each visited item. -/
def descend : ℕ × ℕ → Memory.Prog ℕ
  | (b, n) => boundedWhile (fun (_, n) i => i < n)
      (fun ((b, _), i) => do
        let _ ← Memory.read (b + i)
        pure (i + i + 1)) (b, n) (Nat.log 2 n + 1) 0

/-- The levels left below index `i` in a heap of size `n`. -/
def levels (n i : ℕ) : ℕ := Nat.log 2 n + 1 - Nat.log 2 (i + 1)

/-- A left child within the heap has one level fewer left. -/
theorem levels_child {n i : ℕ} (h : i < n) : levels n (i + i + 1) < levels n i := by
  have hle : Nat.log 2 (i + 1) ≤ Nat.log 2 n := Nat.log_mono_right (by omega)
  have hlog : Nat.log 2 (i + i + 1 + 1) = Nat.log 2 (i + 1) + 1 := by
    rw [show i + i + 1 + 1 = (i + 1) * 2 by ring, Nat.log_mul_base (by norm_num) (by omega)]
  unfold levels
  omega

/-- The rank is the levels left; the cutoff `log₂ n + 1` is a ghost bound. -/
example : Realizes .exact descend pairWords word
    (fun w (b, n) _ => Fits w (b + n) ∧ Fits w (n + n)) (fun _ _ => 0) := by
  realize
  intro hv
  refine whileSafe_of_measure _ _ _ w _ (fun _ _ => True) (fun i _ => levels d.2 i)
    (fun i _ _ hr hg => ?_) (fun i t _ hg _ => ⟨?_, trivial, ?_⟩) trivial (Nat.sub_le _ _) hv
  · have := levels_child (n := d.2) hg
    omega
  · exact ⟨h.1.of_le (by dsimp only at hg ⊢; omega), h.2.of_le (by dsimp only at hg ⊢; omega)⟩
  · exact levels_child hg

/-! ## Controls -/

/-- A truncating cutoff leaves an unsatisfiable domain: at cutoff `0` the guard must be false. -/
example (w : ℕ) (s : Memory.State) :
    ¬whileSafe (fun _ r => 0 < r) (fun ((_ : ℕ), r) => pure (r - 1)) (fun _ _ _ => True)
      w 0 0 1 s :=
  fun h => h Nat.one_pos

/-- A query-free loop keeps a graded charge, which `whileWork_le` bounds by the cutoff. -/
example (n i : ℕ) (s : Memory.State) :
    whileWork (fun n i => i < n) (fun ((_ : ℕ), i) => pure (i + i + 1)) (fun _ _ => 5) n
      (Nat.log 2 n + 1) i s ≤ (Nat.log 2 n + 1) * 6 :=
  whileWork_le _ _ (fun _ _ => le_rfl) n _ i s

/-- A query-free body has no memory charge to pay for its iterations. -/
def halve (a : ℕ) : Memory.Prog ℕ :=
  boundedWhile (fun _ a => 0 < a) (fun ((_ : ℕ), a) => pure (a >>> 1)) a (a + 1) a

/-- The query-free source retains one control-work unit per reached iteration. -/
example : Realizes .exact halve word word (fun _ _ _ => True)
    (fun a s => whileWork (fun _ a => 0 < a)
      (fun ((_ : ℕ), a) => pure (a >>> 1)) (fun _ _ => 0) a (a + 1) a s) := by
  realize
  intro hvalid
  refine whileSafe_of_measure (fun _ a => 0 < a)
    (fun ((_ : ℕ), a) => pure (a >>> 1)) _ w d (fun a _ => Fits w a) (fun a _ => a)
    (fun a _ _ hr hg => by change 0 < a at hg; omega)
    (fun a t ha hg _ => ⟨ha.of_le hg, ?_, ?_⟩)
    (show Fits w d from hwords 0) (Nat.le_succ d) hvalid
  · exact ha.of_le (Nat.shiftRight_le a 1)
  · change a >>> 1 < a
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_self hg (by decide)

/-- A general non-strict comparison is not a native test. -/
def upTo (n : ℕ) : Memory.Prog ℕ :=
  boundedWhile (fun n i => i ≤ n) (fun (_, i) => do let _ ← Memory.read i; pure (i + 1)) n (n + 1) 0

/--
error: realize: a loop guard must be `a = b`, `a < b`, `a > b`, `a ≠ 0` or `a + 1 ≤ b` on words, got
  a ≤ d
-/
#guard_msgs in
example : Realizes .exact upTo word word (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

/-- The guard compares live words; a computed function of the state is not one. -/
def doubling (n : ℕ) : Memory.Prog ℕ :=
  boundedWhile (fun n i => i + i < n) (fun (_, i) => do let _ ← Memory.read i; pure (i + 1)) n n 0

/--
error: realize: a loop guard compares words; the operand
  a + a
depends on the loop state but is not one of its words
-/
#guard_msgs in
example : Realizes .exact doubling word word (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

end CslibFrontierTests.WordRAMRealizeWhile

end WordRAMRealizeWhileSection
