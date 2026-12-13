/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Tactic.PPT
import CslibFrontier.Crypto.Computational.Encryption.EncryptThenMAC

/-!
# `ppt` on oracle goals and shared `ppt`/`polytime` goal preparation

Exercises unfolding hints, local encoding `let`s, structure-field certificates, bounded-growth
oracle iteration, and negative guards rejecting uncharged queries, exponential prefixes, and
raw-only guards.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.OraclePPTTactic

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM

private noncomputable def askUnlessZero (n : ℕ) : FunctionOracleComp Unit (List Bool) :=
  if n = 0 then pure [] else List.take n <$> ProbOracleComp.query ((), [])

example : IsOraclePPTOn encUnary encBits askUnlessZero := by
  fail_if_success ppt
  ppt [askUnlessZero]

example : True := by
  fail_if_success have : IsOraclePPTOn encUnary encBits (fun n => List.take (2 ^ n) <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), [])) := by ppt
  trivial

private noncomputable def askAboutSample (word : List Bool) :
    FunctionOracleComp Bool (List Bool) := do
  let sample ← ProbOracleComp.sample (BitString.sampleList word.length)
  List.take word.length <$> ProbOracleComp.query (true, sample ++ word)

example : IsOraclePPTOn encBits encBits askAboutSample := by
  ppt [askAboutSample]

example : IsOraclePPT encBits (fun n word =>
    List.take n <$> ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
      ((), word)) := by
  ppt

example {f : ℕ × List Bool → List Bool}
    (hf : let E := encProd encUnary encBits; ComputableInPolyTime f E encBits) :
    let E := encProd encUnary encBits
    IsOraclePPTOn E encBits (fun input => List.take input.1 <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), f input)) := by
  intro E
  ppt

example (E : SymmetricCipher) {tagBound : ℕ → ℕ}
    (htagBound : ComputableInPolyTime tagBound encUnary encUnary) :
    IsOraclePPTOn
      (encProd (encProd (encProd encUnary encBits) encBits)
        (encProd (encProd (encFinEnum Unit) encBits) (encFinEnum Unit)))
      (encProd encBits (encFinEnum Unit))
      (fun pair : ((ℕ × List Bool) × List Bool) × ((Unit × List Bool) × Unit) =>
        etmToMACHandler E pair.1.1.1 (tagBound pair.1.1.1) pair.1.2 pair.2.1
          pair.2.2) := by
  ppt [etmToMACHandler]

private structure Sampler where
  run : List Bool → ProbComp (List Bool)
  run_ppt : IsPPTOn encBits encBits run

example (S : Sampler) :
    IsOraclePPTOn (Operation := Unit) encBits encBits
      (fun word => ProbOracleComp.sample (S.run word)) := by
  fail_if_success fun_prop
  ppt

private structure OracleSubroutine where
  run : ℕ → List Bool → FunctionOracleComp Unit Bool
  run_ppt : IsOraclePPT encBool run

example (A : OracleSubroutine) (S : Sampler) :
    IsOraclePPT encBool (fun n word => do
      let b ← A.run (n + 1) word.reverse
      if b then
        let masked ← ProbOracleComp.sample (S.run (b :: word))
        (fun reply => reply == masked) <$>
          (List.take n <$>
            ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
              ((), masked ++ word))
      else
        (fun reply => !reply.isEmpty) <$>
          (List.take 1 <$>
            ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), word))) := by
  fail_if_success fun_prop
  ppt

example {Op : Type} [DecidableEq Op]
    (routine : ℕ → List Bool → FunctionOracleComp Op Bool)
    (hroutine : IsOraclePPT encBool routine) :
    IsOraclePPT encBool (fun n word => do
      let flag ← routine (n + word.length) (word ++ word)
      if word.length < n then
        routine n (flag :: word)
      else
        pure (!flag)) := by
  ppt

example (shared firstOnly secondOnly : ℕ ↪ List Bool)
    (first : (List Bool × ℕ) × List Bool → FunctionOracleComp Unit ℕ)
    (second : List Bool → ℕ → FunctionOracleComp Unit Bool)
    (hfShared : IsOraclePPTOn (encProd (encProd encBits encUnary) encBits) shared first)
    (_hfOther : IsOraclePPTOn (encProd (encProd encBits encUnary) encBits) firstOnly first)
    (hsShared : IsOraclePPTOn (encProd encBits shared) encBool (fun p => second p.1 p.2))
    (_hsOther : IsOraclePPTOn (encProd encBits secondOnly) encBool (fun p => second p.1 p.2)) :
    IsOraclePPTOn encBits encBool (fun word => do
      let k ← first ((word.reverse, word.length), word ++ word)
      second word k) := by
  ppt

example (test : ℕ → List Bool → ProbComp Bool)
    (htest : IsPPTOn (encProd encUnary encBits) encBool (fun p => test p.1 p.2)) :
    IsOraclePPT encBool (fun n word =>
      if word.foldl (fun parity _ => !parity) true then do
        let reply ← List.take n <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), word)
        ProbOracleComp.sample (test n (reply ++ word))
      else
        pure false) := by
  fail_if_success (clear htest; ppt)
  ppt

private abbrev wrappedOracleIterate {Op State : Type}
    (count : ℕ) (step : State → FunctionOracleComp Op State) (initial : State) :
    FunctionOracleComp Op State :=
  OracleComp.iterate count step initial

example (step : List Bool → FunctionOracleComp Unit (List Bool))
    (hstep : IsOraclePPTOn encBits encBits step)
    (hshrink : ∀ state, ∀ next ∈ OracleComp.support (step state),
      next.length ≤ state.length)
    (growth : ℕ)
    (hgrowth : ∀ state, ∀ next ∈ OracleComp.support (step state),
      next.length ≤ state.length + growth)
    (step2 : List Bool → List Bool → FunctionOracleComp Unit (List Bool))
    (hstep2 : IsOraclePPTOn (encProd encBits encBits) encBits (fun pair => step2 pair.1 pair.2))
    (growth2 : List Bool → ℕ) (hpoly2 : PolyBounded List.length growth2)
    (hgrowth2 : ∀ word state, ∀ next ∈ OracleComp.support (step2 word state),
      next.length ≤ state.length + growth2 word) :
    IsOraclePPTOn encBits encBits (fun word => OracleComp.iterate word.length step word) ∧
    IsOraclePPTOn encBits encBits (fun word => wrappedOracleIterate word.length step word) ∧
    IsOraclePPTOn encBits encBits
      (fun word => wrappedOracleIterate word.length (step2 word) word) := by
  refine ⟨?_, ?_, ?_⟩
  · clear growth hgrowth step2 hstep2 growth2 hpoly2 hgrowth2
    fail_if_success (clear hstep; ppt)
    fail_if_success (clear hshrink; ppt)
    ppt
  · clear hshrink step2 hstep2 growth2 hpoly2 hgrowth2
    fail_if_success (clear hgrowth; ppt)
    ppt
  · clear step hstep hshrink growth hgrowth
    fail_if_success (clear hstep2; ppt)
    fail_if_success (clear hpoly2; ppt)
    fail_if_success (clear hgrowth2; ppt)
    ppt

@[irreducible] private def rawOnlyGuard (word : List Bool) : Bool := word.isEmpty

private theorem rawOnlyGuard_plain : ComputableInPolyTime rawOnlyGuard encBits encBool := by
  unfold rawOnlyGuard
  fun_prop

private noncomputable def rawFactor : ℕ :=
  Classical.choose (Internal.NormalForm.polyTime rawOnlyGuard_plain)

private noncomputable def rawDegree : ℕ :=
  Classical.choose (Classical.choose_spec (Internal.NormalForm.polyTime rawOnlyGuard_plain))

private noncomputable def rawBudget (n : ℕ) : ℕ := rawFactor * (n + 1) ^ rawDegree

attribute [local fun_prop] ComputableTidilyInTimeAndSpace

@[fun_prop] private theorem rawOnlyGuard_tidy :
    ComputableTidilyInTimeAndSpace rawOnlyGuard encBits encBool
    (fun a => rawBudget (encBits a).length) (fun a => rawBudget (encBits a).length) := by
  exact Classical.choose_spec (Classical.choose_spec
    (Internal.NormalForm.polyTime rawOnlyGuard_plain))

example : True := by
  fail_if_success have : IsOraclePPTOn encBits encBits (fun word =>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), word)) := by ppt
  fail_if_success have : IsOraclePPTOn encBits encBool (fun word =>
      (fun reply => reply.headD false) <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), word)) := by ppt
  fail_if_success have : IsOraclePPTOn (Operation := Unit) encBits encBool (fun word =>
      if rawOnlyGuard word then pure true else pure false) := by ppt
  trivial

example (E : SymmetricCipher) :
    ComputableInPolyTime (fun input : ℕ × List Bool × List Bool =>
      (E.decrypt input.1 input.2.1 input.2.2).isSome)
      (encProd encUnary (encProd encBits encBits)) encBool := by
  polytime

private def evenLength (word : List Bool) : Bool := word.length % 2 == 0

example : ComputableInPolyTime evenLength encBits encBool := by
  polytime [evenLength]

example : ComputableInPolyTime (fun word : List Bool => word.length) encBits encUnary := by
  fail_if_success polytime [evenLength]
  polytime

end CslibFrontierTests.OraclePPTTactic
