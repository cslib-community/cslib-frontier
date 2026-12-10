/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Basic
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime

/-!
# Source-only probabilistic automation and plain-rule memo scope tests

Exercises `@[program_certificate]` callback obligations, raw-vs-plain search boundaries in `ppt`
and `polytime`, `withPlainRuleMemo` scoping and exception recovery, bounded-growth iteration
dispatch, and local callback scan dispatch.
-/

set_option linter.privateModule false

open Cslib Cslib.Probability Turing.MultiTapeTM Lean Elab Tactic

namespace CslibFrontierTests.PPTPlainSource

private structure Parameters where
  useCallback : Bool

private def run (parameters : Parameters) (callback : List Bool → List Bool)
    (word : List Bool) : ProbComp (List Bool) :=
  pure (if parameters.useCallback then callback word else word)

@[program_certificate hcallback]
private theorem run_ppt (parameters : Parameters) {callback : List Bool → List Bool}
    (hcallback : ComputableInPolyTime callback encBits encBits) :
    IsPPTOn encBits encBits (run parameters callback) := by
  fun_prop [run]

private noncomputable def train (parameters : Parameters) (callback : List Bool → List Bool)
    (word : List Bool) : ProbComp (List Bool) := do
  let bit ← ProbComp.uniform Bool
  run parameters callback (bit :: word)

@[program_certificate hcallback]
private theorem train_ppt (parameters : Parameters) {callback : List Bool → List Bool}
    (hcallback : ComputableInPolyTime callback encBits encBits) :
    IsPPTOn encBits encBits (train parameters callback) := by
  fun_prop [train, run]

example (callback : List Bool → List Bool)
    (hcallback : ComputableInPolyTime callback encBits encBits)
    (condition : List Bool → Bool) (yes no : List Bool → ProbComp (List Bool))
    (hcondition : ComputableInPolyTime condition encBits encBool)
    (hyes : IsPPTOn encBits encBits yes) (hno : IsPPTOn encBits encBits no)
    (propCond : List Bool → Prop) [∀ word, Decidable (propCond word)]
    (hpropCond : ComputableInPolyTime (fun word => decide (propCond word)) encBits encBool) :
    IsPPTOn encBits encBits (run ⟨true⟩ callback) ∧
    IsPPTOn encBits encBits (train ⟨true⟩ callback) ∧
    IsPPTOn encBits encBits (fun word => if condition word then yes word else no word) ∧
    IsPPTOn encBits encBits (fun word => if propCond word then yes word else no word) := by
  refine ⟨?_, ?_, by ppt, by ppt⟩
  · fail_if_success (clear hcallback; ppt)
    ppt
  · fail_if_success (clear hcallback; ppt)
    ppt

@[irreducible] private def consume (callback : List Bool → List Bool) (word : List Bool) :
    ProbComp (List Bool) := pure (callback word)

@[program_certificate hcallback]
private theorem consume_ppt {callback : List Bool → List Bool}
    (hcallback : ComputableInPolyTime callback encBits encBits) :
    IsPPTOn encBits encBits (consume callback) := by
  unfold consume
  exact hcallback.isPPTOn

-- Shared raw-only fixture used across both plain-source and memo-scope regressions.
@[irreducible] private def rawOnlyReverse (word : List Bool) : List Bool := word.reverse

private theorem rawOnlyReverse_plain : ComputableInPolyTime rawOnlyReverse encBits encBits := by
  unfold rawOnlyReverse
  fun_prop

private noncomputable def rawFactor : ℕ :=
  Classical.choose (Internal.NormalForm.polyTime rawOnlyReverse_plain)

private noncomputable def rawDegree : ℕ :=
  Classical.choose (Classical.choose_spec (Internal.NormalForm.polyTime rawOnlyReverse_plain))

private noncomputable def rawBudget (n : ℕ) : ℕ := rawFactor * (n + 1) ^ rawDegree

attribute [local fun_prop] ComputableTidilyInTimeAndSpace

@[fun_prop] private theorem rawOnlyReverse_tidy :
    ComputableTidilyInTimeAndSpace rawOnlyReverse encBits encBits
    (fun a => rawBudget (encBits a).length) (fun a => rawBudget (encBits a).length) := by
  exact Classical.choose_spec (Classical.choose_spec
    (Internal.NormalForm.polyTime rawOnlyReverse_plain))

private abbrev RawAliasFull {α β : Type*} (f : α → β)
    (input : α ↪ List Bool) (output : β ↪ List Bool) : Prop :=
  ComputableTidilyInTimeAndSpace f input output
    (fun a => rawBudget (input a).length) (fun a => rawBudget (input a).length)

@[fun_prop] private theorem rawAlias_toPlain {α β : Type*} {f : α → β}
    {input : α ↪ List Bool} {output : β ↪ List Bool}
    (h : RawAliasFull f input output) : ComputableInPolyTime f input output := by
  refine ⟨rawBudget, rawBudget, ?_, ?_, h.computableInTimeAndSpace⟩ <;>
    unfold rawBudget <;> fun_prop

@[irreducible] private def aliasPure (callback : List Bool → List Bool) (word : List Bool) :
    ProbComp (List Bool) := pure (callback word)

@[fun_prop] private theorem aliasPure_raw {callback : List Bool → List Bool}
    (hcallback : RawAliasFull callback encBits encBits) :
    IsPPTOn encBits encBits (aliasPure callback) := by
  unfold aliasPure
  exact (rawAlias_toPlain hcallback).isPPTOn

@[irreducible] private def PlainContract (callback : List Bool → List Bool) : Prop :=
  ComputableInPolyTime callback encBits encBits

attribute [local fun_prop] PlainContract

@[fun_prop] private theorem PlainContract.computable {callback : List Bool → List Bool}
    (h : PlainContract callback) : ComputableInPolyTime callback encBits encBits := by
  unfold PlainContract at h
  exact h

example (callback : List Bool → List Bool)
    (hplain : ComputableInPolyTime callback encBits encBits)
    (hcontract : PlainContract callback) :
    IsPPTOn encBits encBits (fun word => pure (rawOnlyReverse word)) ∧
    IsPPTOn encBits encBits (fun word => pure (callback word)) ∧
    IsPPTOn encBits encBits (consume rawOnlyReverse) ∧
    IsPPTOn encBits encBits (consume callback) ∧
    IsPPTOn encBits encBits (aliasPure rawOnlyReverse) := by
  refine ⟨?_, by clear hcontract; ppt, ?_, by clear hplain; ppt, ?_⟩
  · fail_if_success (clear hplain hcontract; ppt)
    fun_prop
  · fail_if_success (clear hplain hcontract; ppt)
    exact consume_ppt (rawAlias_toPlain rawOnlyReverse_tidy)
  · fail_if_success (clear hplain hcontract; ppt)
    fun_prop

example : IsPPTOn encBits encBits (aliasPure rawOnlyReverse) := by
  fail_if_success ppt
  exact aliasPure_raw rawOnlyReverse_tidy

example (yes no : List Bool → ProbComp (List Bool))
    (hyes : IsPPTOn encBits encBits yes) (hno : IsPPTOn encBits encBits no) :
    IsPPTOn encBits encBits
      (fun word => if (rawOnlyReverse word).isEmpty then yes word else no word) ∧
    IsPPTOn encBits encBits
      (fun word => if rawOnlyReverse word = [] then yes word else no word) := by
  refine ⟨?_, ?_⟩
  · fail_if_success ppt
    fun_prop
  · fail_if_success ppt
    fun_prop

private abbrev wrappedIterate {State : Type} (count : ℕ) (step : State → ProbComp State)
    (initial : State) : ProbComp State :=
  OracleComp.iterate count step initial

example (step : List Bool → ProbComp (List Bool))
    (hstep : IsPPTOn encBits encBits step)
    (hshrink : ∀ state next, next ∈ (ProbComp.eval (step state)).support →
      next.length ≤ state.length)
    (growth : ℕ)
    (hgrowth : ∀ state next, next ∈ (ProbComp.eval (step state)).support →
      next.length ≤ state.length + growth)
    (step2 : List Bool → List Bool → ProbComp (List Bool))
    (hstep2 : IsPPTOn (encProd encBits encBits) encBits (fun pair => step2 pair.1 pair.2))
    (growth2 : List Bool → ℕ) (hpoly2 : PolyBounded List.length growth2)
    (hgrowth2 : ∀ word state next, next ∈ (ProbComp.eval (step2 word state)).support →
      next.length ≤ state.length + growth2 word) :
    IsPPTOn encBits encBits (fun word => OracleComp.iterate word.length step word) ∧
    IsPPTOn encBits encBits (fun word => OracleComp.iterate word.length step word) ∧
    IsPPTOn encBits encBits (fun word => wrappedIterate word.length step word) ∧
    IsPPTOn encBits encBits (fun word => wrappedIterate word.length step word) ∧
    IsPPTOn encBits encBits (fun word => wrappedIterate word.length (step2 word) word) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · clear growth hgrowth step2 hstep2 growth2 hpoly2 hgrowth2
    fail_if_success (clear hstep; ppt)
    fail_if_success (clear hshrink; ppt)
    ppt
  · clear hshrink step2 hstep2 growth2 hpoly2 hgrowth2
    fail_if_success (clear hgrowth; ppt)
    ppt
  · clear hshrink step2 hstep2 growth2 hpoly2 hgrowth2
    fail_if_success (clear hgrowth; ppt)
    ppt
  · clear growth hgrowth step2 hstep2 growth2 hpoly2 hgrowth2
    fail_if_success (clear hshrink; ppt)
    ppt
  · clear step hstep hshrink growth hgrowth
    fail_if_success (clear hstep2; ppt)
    fail_if_success (clear hpoly2; ppt)
    fail_if_success (clear hgrowth2; ppt)
    ppt

@[irreducible] private def implicationResult (word : List Bool) : ProbComp (List Bool) :=
  pure word

@[program_certificate _h]
private theorem implicationResult_raw (_h : RawAliasFull rawOnlyReverse encBits encBits) :
    IsPPTOn encBits encBits implicationResult := by
  unfold implicationResult
  fun_prop

example : IsPPTOn encBits encBits implicationResult := by
  fail_if_success ppt
  exact implicationResult_raw rawOnlyReverse_tidy

example : IsPPTOn encBits encBits implicationResult := by
  fail_if_success ppt
  fun_prop

example (h : RawAliasFull rawOnlyReverse encBits encBits →
    ComputableInPolyTime rawOnlyReverse encBits encBits) :
    IsPPTOn (encProd encBits encBool) encBits (fun p => consume rawOnlyReverse p.1) := by
  fail_if_success ppt
  exact consume_ppt (h rawOnlyReverse_tidy) |>.preprocess
    (ComputableInPolyTime.fst encBits encBool)

example (h : RawAliasFull rawOnlyReverse encBits encBits →
      IsPPTOn encBits encBits implicationResult)
    (hf : RawAliasFull rawOnlyReverse encBits encBits)
    (family : ℕ → List Bool → List Bool)
    (hfamily : ∀ n, RawAliasFull (family n) encBits encBits) (n : ℕ)
    (callback : List Bool → List Bool) (hcb : RawAliasFull callback encBits encBits) :
    IsPPTOn encBits encBits implicationResult ∧
    IsPPTOn encBits encBits (consume (family n)) ∧
    IsPPTOn (encProd encBits encBool) encBits (fun p => consume callback p.1) ∧
    IsPPTOn (encProd encBits encBool) encBits (fun p => consume (family n) p.1) ∧
    IsPPTOn (encProd encBits encBool) encBits (fun p => consume rawOnlyReverse p.1) := by
  refine ⟨?_, by ppt, by ppt, by ppt, ?_⟩
  · fail_if_success (clear hf; ppt)
    ppt
  · fail_if_success (clear h hf hfamily hcb; ppt)
    exact consume_ppt (rawAlias_toPlain rawOnlyReverse_tidy) |>.preprocess
      (ComputableInPolyTime.fst encBits encBool)

private meta def scanTwoLocalCallbacks : Aesop.RuleTac := fun input => do
  let result ← Cslib.Tactic.applyScanWithLocalCallback ``ComputableInPolyTime
    ``ComputableInPolyTime.anyWithInput input
  unless result.applications.size ≥ 2 do
    throwError "both compatible callback applications must survive"
  return result

example (test : List Bool × Bool × ℕ → Bool) (list : List Bool × Bool → List ℕ)
    (_hu : ComputableInPolyTime test (encProd encBits (encProd encBool encUnary)) encBool)
    (_hb : ComputableInPolyTime test (encProd encBits (encProd encBool encNat)) encBool)
    (_hlu : ComputableInPolyTime list (encProd encBits encBool) (encList encUnary))
    (_hlb : ComputableInPolyTime list (encProd encBits encBool) (encList encNat)) :
    ComputableInPolyTime
      (fun pair : List Bool × Bool => (list pair).any fun i => test (pair.1, pair.2, i))
      (encProd encBits encBool) encBool ∧
    ComputableInPolyTime
      (fun word : List Bool => [false, true].any fun bit => bit && word.isEmpty)
      encBits encBool := by
  refine ⟨?_, ?_⟩
  · run_tac Cslib.Tactic.PolyTime.Internal.withPlainRuleCache do
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        aesop (rule_sets := [-builtin, -default])
          (add unsafe 100% tactic scanTwoLocalCallbacks)))
  · clear test list _hu _hb _hlu _hlb
    polytime

/-! ### Classification memo scope (`withPlainRuleMemo`) -/

@[irreducible] private def localResult (word : List Bool) : List Bool := word

attribute [local aesop safe apply (rule_sets := [PolyTime])] rawOnlyReverse_tidy

example (h : ComputableTidilyInTimeAndSpace rawOnlyReverse encBits encBits
    (fun a => rawBudget (encBits a).length) (fun a => rawBudget (encBits a).length) →
    ComputableInPolyTime localResult encBits encBits) :
    ComputableInPolyTime localResult encBits encBits := by
  run_tac Cslib.Tactic.PolyTime.Internal.withPlainRuleMemo do
    Lean.Elab.Tactic.evalTactic (← `(tactic| fail_if_success polytime))
    Lean.Elab.Tactic.evalTactic (← `(tactic| aesop (rule_sets := [PolyTime])))

example : ComputableInPolyTime rawOnlyReverse encBits encBits := by
  run_tac Cslib.Tactic.PolyTime.Internal.withPlainRuleMemo do
    Lean.Elab.Tactic.evalTactic (← `(tactic| fun_prop))

example (routine : List Bool → List Bool)
    (h : RawAliasFull routine encBits encBits → ComputableInPolyTime localResult encBits encBits)
    (hf : RawAliasFull routine encBits encBits) :
    ComputableInPolyTime localResult encBits encBits := by
  run_tac Cslib.Tactic.PolyTime.Internal.withPlainRuleMemo do
    Lean.Elab.Tactic.evalTactic (← `(tactic| fail_if_success (clear hf; polytime)))
    Lean.Elab.Tactic.evalTactic (← `(tactic| polytime))

example : ComputableInPolyTime rawOnlyReverse encBits encBits := by
  run_tac do
    try
      Cslib.Tactic.PolyTime.Internal.withPlainRuleMemo do
        throwError "expected memo-scope exception"
    catch _ => pure ()
    Lean.Elab.Tactic.evalTactic (← `(tactic| fail_if_success polytime))
    Lean.Elab.Tactic.evalTactic (← `(tactic| fun_prop))

end CslibFrontierTests.PPTPlainSource
