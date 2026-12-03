/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SharpDNF.KarpLubyMadras
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Logics.Propositional.DNF.Encoding
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# The Karp–Luby–Madras estimator runs in probabilistic polynomial time

Formulas in disjunctive normal form over variables numbered by `ℕ` are encoded as lists of terms,
each a list of literals with the variable in binary (`Cslib.Complexity.encDNF`, the same encoding
as `Cslib.Complexity.encCNF` for formulas in conjunctive normal form). On this encoding:

* every deterministic ingredient of a trial is polynomial-time: term widths and consistency, the
  minimum width of a consistent term, the padding of a term (all in unary), and the acceptance
  test, which reads the padding coins and evaluates the formula under the forced assignment;
* one trial (`Cslib.Complexity.KarpLubyMadras.isPPTOn_trial`) is a strict probabilistic
  polynomial-time program: a dyadic index, then a unary number of fair coins;
* the estimator (`Cslib.Complexity.KarpLubyMadras.isPPTOn_estimate`) is a strict probabilistic
  polynomial-time program on the formula and the unary parameters `p` and `t`: it runs
  `dyadicSize m * 3 (t + 1) p ^ 2` trials and writes its estimate in binary.

## Main results

* `Cslib.Complexity.KarpLubyMadras.computableInPolyTime_minWidth`,
  `Cslib.Complexity.KarpLubyMadras.computableInPolyTime_accepts`: the deterministic parts.
* `Cslib.Complexity.KarpLubyMadras.isPPTOn_trial`: one trial.
* `Cslib.Complexity.KarpLubyMadras.isPPTOn_estimate`: the estimator.
-/

@[expose] public section

namespace Cslib.Complexity

open Cslib.Logic.PL Turing.MultiTapeTM

/-- Terms over natural-number variables: lists of literals, a variable in binary and a sign. -/
abbrev encTerm : Term ℕ ↪ List Bool := encTermOver encNat

/-- Formulas in disjunctive normal form over natural-number variables: lists of terms. -/
abbrev encDNF : DNF ℕ ↪ List Bool := encDNFOver encNat

namespace KarpLubyMadras

open Cslib.Probability

/-! ### Forced evaluation -/

/-- The data of a forced assignment: a term, a list of variables and a word. -/
private abbrev Ctx := (Term ℕ × List ℕ) × List Bool

private abbrev encCtx : Ctx ↪ List Bool := encProd (encProd encTerm (encList encNat)) encBits

private def ctxValue (c : Ctx) (v : ℕ) : Bool :=
  c.1.1.force (wordAssignment c.1.2 c.2) v

@[local fun_prop]
private theorem computableInPolyTime_ctxValue : ComputableInPolyTime
    (fun p : Ctx × ℕ => ctxValue p.1 p.2) (encProd encCtx encNat) encBool := by
  have hword : ComputableInPolyTime
      (fun p : Ctx × ℕ => wordAssignment p.1.1.2 p.1.2 p.2) (encProd encCtx encNat) encBool := by
    unfold wordAssignment
    exact ComputableInPolyTime.bitsGetDWithInput (by fun_prop)
      (ComputableInPolyTime.idxOfWithInput (by fun_prop) (by fun_prop)) false
  polytime [ctxValue, Term.force]

private def litValue (c : Ctx) (l : Literal ℕ) : Bool := Literal.eval (ctxValue c) l
private def termValue (c : Ctx) (t : Term ℕ) : Bool := Term.eval (ctxValue c) t
private def dnfValue (c : Ctx) (φ : DNF ℕ) : Bool := DNF.eval (ctxValue c) φ

@[local fun_prop]
private theorem computableInPolyTime_litValue : ComputableInPolyTime
    (fun p : Ctx × Literal ℕ => litValue p.1 p.2) (encProd encCtx (encProd encNat encBool))
    encBool := by
  fun_prop [litValue]

@[local fun_prop]
private theorem computableInPolyTime_termValue : ComputableInPolyTime
    (fun p : Ctx × Term ℕ => termValue p.1 p.2) (encProd encCtx encTerm) encBool :=
  show ComputableInPolyTime (fun p : Ctx × Term ℕ => p.2.all (litValue p.1)) _ _ by fun_prop

@[local fun_prop]
private theorem computableInPolyTime_dnfValue : ComputableInPolyTime
    (fun p : Ctx × DNF ℕ => dnfValue p.1 p.2) (encProd encCtx encDNF) encBool :=
  show ComputableInPolyTime (fun p : Ctx × DNF ℕ => p.2.any (termValue p.1)) _ _ by fun_prop

/-- The context of term `i` of `φ` on the word `w`. -/
private def context (q : DNF ℕ × ℕ × List Bool) : Ctx :=
  ((q.1.getD q.2.1 [], CNF.distinctVars q.1), q.2.2)

@[local fun_prop]
private theorem computableInPolyTime_context : ComputableInPolyTime context
    (encProd encDNF (encProd encUnary encBits)) encCtx := by
  fun_prop [context]

/-- Testing for the first satisfied term is polynomial-time, with the index in unary. -/
@[local fun_prop]
theorem computableInPolyTime_firstHit : ComputableInPolyTime
    (Function.uncurry fun φ : DNF ℕ => Function.uncurry (firstHit φ))
    (encProd encDNF (encProd encUnary encBits)) encBool :=
  show ComputableInPolyTime (fun q : DNF ℕ × ℕ × List Bool =>
      termValue (context q) (q.1.getD q.2.1 []) && !dnfValue (context q) (q.1.take q.2.1)) _ _ by
    fun_prop

/-! ### Widths and padding -/

/-- The width of a term, in unary. -/
@[local fun_prop]
theorem computableInPolyTime_width :
    ComputableInPolyTime (Term.width (V := ℕ)) encTerm encUnary := by
  have h : (Term.width (V := ℕ)) = fun t => CNF.numVars [t] :=
    funext fun t => by simp [Term.width, CNF.numVars, CNF.vars]
  rw [h]
  have := CNF.computableInPolyTime_numVars encNat
  fun_prop

/-- Consistency of a term. -/
@[local fun_prop]
theorem computableInPolyTime_consistent :
    ComputableInPolyTime (Term.consistent (V := ℕ)) encTerm encBool := by
  unfold Term.consistent
  refine ComputableInPolyTime.allWithInput (list := id) (by fun_prop) ?_
  refine ComputableInPolyTime.allWithInput (list := Prod.fst) (by fun_prop) ?_
  exact ComputableInPolyTime.bool_or'
    (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.beq (by fun_prop) (by fun_prop)))
    (ComputableInPolyTime.beq (by fun_prop) (by fun_prop))

private def belowWidths (φ : DNF ℕ) (k : ℕ) : Bool :=
  φ.all fun t => !t.consistent || decide (k < t.width)

@[local fun_prop]
private theorem computableInPolyTime_belowWidths : ComputableInPolyTime
    (fun p : DNF ℕ × ℕ => belowWidths p.1 p.2) (encProd encDNF encUnary) encBool := by
  fun_prop [belowWidths]

/-- The minimum width of a consistent term, in unary. -/
@[local fun_prop]
theorem computableInPolyTime_minWidth :
    ComputableInPolyTime (minWidth (V := ℕ)) encDNF encUnary := by
  have := CNF.computableInPolyTime_numVars encNat
  change ComputableInPolyTime (fun φ => (List.range (CNF.numVars φ)).countP (belowWidths φ)) _ _
  fun_prop

/-- The padding of term `i`, in unary. -/
@[local fun_prop]
theorem computableInPolyTime_padding : ComputableInPolyTime
    (fun p : DNF ℕ × ℕ => padding p.1 p.2) (encProd encDNF encUnary) encUnary := by
  fun_prop [padding]

/-- The acceptance test of one trial, with the index in unary. -/
theorem computableInPolyTime_accepts : ComputableInPolyTime
    (Function.uncurry fun φ : DNF ℕ => Function.uncurry (accepts φ))
    (encProd encDNF (encProd encUnary encBits)) encBool := by
  have hfirst : ComputableInPolyTime (fun q : DNF ℕ × ℕ × List Bool => firstHit q.1 q.2.1 q.2.2)
      (encProd encDNF (encProd encUnary encBits)) encBool := computableInPolyTime_firstHit
  change ComputableInPolyTime (fun q : DNF ℕ × ℕ × List Bool =>
    !(q.2.2.take (padding q.1 q.2.1)).any id &&
      firstHit q.1 q.2.1 (q.2.2.drop (padding q.1 q.2.1))) _ _
  polytime

/-! ### Probabilistic polynomial time -/

private theorem isPPTOn_branch : IsPPTOn (encProd encDNF encUnary) encBool (fun q : DNF ℕ × ℕ =>
    if q.2 < q.1.length then
      accepts q.1 q.2 <$> BitString.sampleList (padding q.1 q.2 + CNF.numVars q.1)
    else pure false) := by
  have h := CNF.computableInPolyTime_numVars encNat
  have hacc : ComputableInPolyTime (fun r : (DNF ℕ × ℕ) × List Bool => accepts r.1.1 r.1.2 r.2)
      (encProd (encProd encDNF encUnary) encBits) encBool :=
    computableInPolyTime_accepts.comp
      (g := fun r : (DNF ℕ × ℕ) × List Bool => (r.1.1, r.1.2, r.2)) (by fun_prop)
  exact IsPPTOn.ite (condition := fun q : DNF ℕ × ℕ => q.2 < q.1.length) (by fun_prop)
    (IsPPTOn.of_seeded (f := fun r : (DNF ℕ × ℕ) × List Bool => accepts r.1.1 r.1.2 r.2)
      (by fun_prop) hacc)
    (ComputableInPolyTime.const false).isPPTOn

/-- **One trial is a strict probabilistic polynomial-time program.** -/
theorem isPPTOn_trial : IsPPTOn encDNF encBool (trial (V := ℕ)) :=
  IsPPTOn.bind_with (first := fun φ : DNF ℕ => ProbComp.sampleDyadicIndex φ.length)
    (second := fun φ i => if i < φ.length then
      accepts φ i <$> BitString.sampleList (padding φ i + CNF.numVars φ) else pure false)
    (isPPTOn_sampleDyadicIndex (by fun_prop)) isPPTOn_branch

/-- The number of trials, in unary. -/
theorem computableInPolyTime_trialBudget : ComputableInPolyTime
    (Function.uncurry fun φ : DNF ℕ => Function.uncurry (trialBudget φ))
    (encProd encDNF (encProd encUnary encUnary)) encUnary := by
  change ComputableInPolyTime (fun x : DNF ℕ × ℕ × ℕ => trialBudget x.1 x.2.1 x.2.2) _ _
  fun_prop [trialBudget]

/-- **The Karp–Luby–Madras estimator is a strict probabilistic polynomial-time program** on the
formula and the unary parameters `p` and `t`, with the estimate written in binary. -/
theorem isPPTOn_estimate : IsPPTOn (encProd encDNF (encProd encUnary encUnary))
    (encProd encNat encNat) (Function.uncurry fun φ : DNF ℕ => Function.uncurry (estimate φ)) := by
  have hnv := CNF.computableInPolyTime_numVars encNat
  exact IsPPTOn.map_with (program := fun x : DNF ℕ × ℕ × ℕ =>
      OracleComp.countTrue (trialBudget x.1 x.2.1 x.2.2) (trial x.1))
    (f := fun x s => (s * 2 ^ (CNF.numVars x.1 - minWidth x.1), 3 * (x.2.2 + 1) * x.2.1 ^ 2))
    (IsPPTOn.countTrue (program := fun x : DNF ℕ × ℕ × ℕ => trial x.1)
      (IsPPTOn.preprocess (program := trial) (prepare := fun x : DNF ℕ × ℕ × ℕ => x.1)
        isPPTOn_trial (by fun_prop)) computableInPolyTime_trialBudget)
    (by fun_prop)

end KarpLubyMadras

end Cslib.Complexity
