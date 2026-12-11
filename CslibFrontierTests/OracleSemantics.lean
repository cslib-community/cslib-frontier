/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Computability.Interactive.Security.Oracle
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Foundations.Control.Monad.Memoize

/-!
# Oracle semantics, universe polymorphism, representation transport, and statistical replacement

Exercises `evalWith`, `supportWith`, `runWith`, `ProbOracleComp` universe separation, noninjective
reply/state transport, and adaptive stateful statistical replacement with uncharged caching.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.OracleSemantics

open Cslib OracleComp Cslib.Interactive Cslib.Probability
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Core oracle semantics -/

private def twoCalls : OracleComp (fun _ : Unit => Bool) Bool := do
  let a ← query ()
  let b ← query ()
  return a && !b

private noncomputable def counter : (q : Unit) → StateT ℕ PMF Bool :=
  fun _ s => PMF.pure (true, s + 1)

example : evalWith (fun _ => PMF.pure true) twoCalls = PMF.pure false ∧
    runWith counter twoCalls 0 = PMF.pure (false, 2) := by
  simp [twoCalls, counter]

example : supportWith (fun _ => {true}) twoCalls = {false} := by
  ext b
  simp [twoCalls, eq_comm]

example : true ∈ (evalWith (fun _ => Probability.PMF.uniformOfFintype Bool) twoCalls).support := by
  rw [support_evalWith]
  simp [twoCalls, PMF.mem_support_iff]

example {result : Bool} {final : ℕ} (h : (result, final) ∈ (runWith counter twoCalls 0).support) :
    result ∈ supportWith (fun _ => {true}) twoCalls :=
  mem_supportWith_of_mem_support_runWith counter
    (fun _ _ _ _ h => by
      simp only [counter, PMF.mem_support_pure_iff, Prod.mk.injEq] at h
      exact h.1) h

private noncomputable def coinThenQuery : ProbOracleComp (fun _ : Unit => Bool) Bool := do
  let coin ← ProbOracleComp.sample (ProbComp.uniform Bool)
  let reply ← ProbOracleComp.query ()
  return coin && reply

example : true ∈ support coinThenQuery := by
  simp [coinThenQuery, PMF.mem_support_iff]

example (s : ℕ) :
    ProbOracleComp.acceptProbWith (fun _ => StateT.lift (PMF.pure false)) coinThenQuery s = 0 := by
  rw [ProbOracleComp.acceptProbWith_lift]
  simp [coinThenQuery, ProbOracleComp.sample_eq_liftLeft, ProbOracleComp.query]

/-! ### Universe-polymorphic regressions -/

universe u v w s

private abbrev lowReplySpec : Unit → Type := fun _ => Bool

private def highReplyProgram : OracleComp lowReplySpec (ULift.{w} Bool) :=
  PFunctor.FreeM.bind (query ()) fun reply => pure (ULift.up reply)

private def highResultProgram : OracleComp lowReplySpec (ULift.{w} Bool) := do
  let reply ← highReplyProgram
  return ULift.up !reply.down

example : evalWith (fun _ => PMF.pure true) highResultProgram = PMF.pure (ULift.up false) := by
  rw [highResultProgram, OracleComp.evalWith_bind]
  simp [highReplyProgram]

private def highClosedSample : ProbComp (ULift.{w} Bool) :=
  PFunctor.FreeM.bind (ProbComp.unifFin 1) fun _ => pure (ULift.up true)

example : ProbComp.eval (do
    let result ← highClosedSample
    return ULift.up !result.down) = PMF.pure (ULift.up false) := by
  rw [ProbComp.eval_bind]
  simp [highClosedSample]

example : (ProbComp.eval highClosedSample).support = {ULift.up true} := by
  rw [ProbComp.support_eval]
  ext result
  simp [highClosedSample]

private abbrev highSpec : OracleSpec.{u + 1, v + 1} (Type u) := fun _ => Type v

private def highProgram : OracleComp highSpec (ULift.{w} Bool) :=
  PFunctor.FreeM.bind (query (spec := highSpec) PUnit) fun _ => pure (ULift.up true)

private noncomputable def highOracle :
    (q : Type u) → Type s → PMF (highSpec q × Type s) :=
  fun _ state => PMF.pure (PUnit, state)

example (state : Type s) :
    runWith highOracle highProgram state = PMF.pure (ULift.up true, state) := by
  rw [show highOracle = (fun _ state => (PMF.pure PUnit).map (·, state)) by
      funext q state
      simp only [highOracle, PMF.pure_map],
    runWith_memoryless]
  simp [highProgram]

private abbrev highQuerySpec : Type u → Type := fun _ => Bool

private def highProbReplyProgram : ProbOracleComp highQuerySpec (ULift.{w} Bool) :=
  PFunctor.FreeM.bind (ProbOracleComp.query PUnit) fun reply => pure (ULift.up reply)

private noncomputable def highProbOracle :
    (q : Type u) → Type s → PMF (highQuerySpec q × Type s) :=
  fun _ state => PMF.pure (true, state)

example (state : Type s) :
    ProbOracleComp.runWith highProbOracle (do
      let reply ← highProbReplyProgram
      return ULift.up !reply.down) state = PMF.pure (ULift.up false, state) := by
  rw [ProbOracleComp.runWith_bind]
  simp [highProbReplyProgram, highProbOracle]

example (state : Type s) :
    ProbOracleComp.runWith highProbOracle
        (ProbOracleComp.sample highClosedSample >>= fun result =>
          (pure (ULift.up !result.down) :
            ProbOracleComp highQuerySpec (ULift.{w} Bool))) state =
      PMF.pure (ULift.up false, state) := by
  rw [ProbOracleComp.runWith_sample_bind]
  simp [highClosedSample]

example (state : Type s) :
    ProbOracleComp.acceptProbWith highProbOracle (do
      let reply ← ProbOracleComp.query (spec := highQuerySpec) PUnit
      return !reply) state = 0 := by
  rw [ProbOracleComp.acceptProbWith_query_bind]
  simp [highProbOracle, ProbOracleComp.acceptProbWith_pure]

private abbrev highTargetQuerySpec : Type v → Type := fun _ => Bool

private def highQueryProgram : ProbOracleComp highQuerySpec Bool :=
  ProbOracleComp.query Bool

private def highQueryHandler (_ : Type u) : ProbOracleComp highTargetQuerySpec Bool :=
  ProbOracleComp.query Bool

private noncomputable def highQueryOracle :
    (q : Type v) → StateT ℕ PMF (highTargetQuerySpec q) :=
  fun _ state => PMF.pure (true, state + 1)

example :
    ProbOracleComp.runWith highQueryOracle
        (ProbOracleComp.simulate highQueryHandler highQueryProgram) 0 =
      PMF.pure (true, 1) := by
  rw [ProbOracleComp.runWith_simulate]
  simp [highQueryProgram, highQueryHandler, highQueryOracle]

example :
    (ProbOracleComp.simulate highQueryHandler highQueryProgram).IsQueryBounded 1 :=
  (ProbOracleComp.IsQueryBounded.query Bool).simulate
    (fun _ => ProbOracleComp.IsQueryBounded.query Bool)

/-! ### Noninjective reply and state transport -/

private noncomputable def source (_ : Bool) : StateT (Bool × Bool) PMF (Bool × Bool) :=
  fun state => PMF.pure (state, (!state.1, !state.2))

private noncomputable def target (_ : Bool) : StateT Bool PMF Bool :=
  fun state => PMF.pure (state, !state)

private theorem run_target (q state : Bool) : (target q).run state = PMF.pure (state, !state) := rfl

private theorem repStep (q : Bool) (state : Bool × Bool) :
    (source q state).map (fun (reply, next) => (reply.1, next.1)) = target q state.1 := by
  simp [source, target]

private def adaptiveRep : OracleComp (fun _ : Bool => Bool) (Bool × Bool) := do
  let first ← query false
  let second ← query first
  return (first, second)

example : (interpret target adaptiveRep).run false = PMF.pure ((false, true), false) := by
  simp [adaptiveRep, run_target]

private noncomputable def randomizedRep :
    ProbOracleComp (fun _ : Bool => Bool) (Bool × Bool × Bool) := do
  let coin ← ProbOracleComp.sample (ProbComp.uniform Bool)
  let first ← ProbOracleComp.query coin
  let second ← ProbOracleComp.query first
  return (coin, first, second)

example :
    (ProbOracleComp.runWith source (interpret
      (sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
        (fun q => Prod.fst <$> ProbOracleComp.query q)) randomizedRep) (false, true)).map
        (fun (result, state) => (result, state.1)) =
      ProbOracleComp.runWith target randomizedRep false :=
  ProbOracleComp.runWith_map_response_state (fun _ => Prod.fst) source target Prod.fst
    repStep randomizedRep (false, true)

private noncomputable def sourceFirst (q : Bool) : StateT (Bool × Bool) PMF Bool :=
  fun state => (source q state).map (fun (reply, next) => (reply.1, next))

example {result : Bool × Bool × Bool} {final : Bool × Bool}
    (h : (result, final) ∈
      (ProbOracleComp.runWith sourceFirst randomizedRep (false, true)).support) :
    final.1 ≠ final.2 :=
  ProbOracleComp.runWith_invariant sourceFirst (fun state => state.1 ≠ state.2)
    (fun _ state hstate _ next hnext => by
      simp only [sourceFirst, source, PMF.pure_map, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at hnext
      obtain ⟨-, rfl⟩ := hnext
      simpa using hstate)
    randomizedRep (false, true) (by decide) result final h

example {α : Type} (program : ProbOracleComp (fun _ : Bool => Bool) α) (st : Bool) {r : α}
    {s' : Bool} (h : (r, s') ∈
      (ProbOracleComp.runWith (fun _ state => PMF.pure (state, state)) program st).support) :
    s' = st := by
  induction program using ProbOracleComp.induction with
  | pure a =>
    rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at h
    exact h.2
  | sample_bind n cont ih =>
    rw [ProbOracleComp.runWith_sample_bind, PMF.mem_support_bind_iff] at h
    obtain ⟨i, -, h⟩ := h
    exact ih i h
  | query_bind q cont ih =>
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.mem_support_bind_iff] at h
    obtain ⟨⟨a, middle⟩, hmiddle, h⟩ := h
    rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hmiddle
    exact ih a (hmiddle.2 ▸ h)

/-! ### Adaptive stateful statistical replacement with uncharged caching -/

private abbrev Store := List (Bool × Bool) × List Bool

private def signingCost : Bool ⊕ Bool → ℕ
  | .inl _ => 1
  | .inr _ => 0

private noncomputable def statHandler (μ : PMF Bool) :
    (q : Bool ⊕ Bool) → StateT Store PMF Bool
  | .inl msg, st => μ.map fun b => (b, (st.1, msg :: st.2))
  | .inr key, st => (memoize (fun b => PMF.pure b) key st.1).map
      fun out => (out.1, (out.2, st.2))

private def adaptiveStat : OracleComp (fun _ : Bool ⊕ Bool => Bool) Bool := do
  let a ← query (.inl false)
  let h ← query (.inr a)
  let h' ← query (.inr a)
  let b ← query (.inl false)
  return a && b && (h == h')

private theorem adaptiveStat_bounded : IsCostBounded signingCost adaptiveStat 2 := by
  unfold adaptiveStat
  refine IsCostBounded.liftBind (cost := signingCost) (Sum.inl false) _ 1 fun a => ?_
  refine IsCostBounded.liftBind (cost := signingCost) (Sum.inr a) _ 1 fun h => ?_
  refine IsCostBounded.liftBind (cost := signingCost) (Sum.inr a) _ 1 fun h' => ?_
  exact IsCostBounded.liftBind (cost := signingCost) (Sum.inl false) _ 0 fun b =>
    IsCostBounded.pure _ 0

example : runWith (statHandler (PMF.pure true)) adaptiveStat ([], []) =
    PMF.pure (true, ([(true, true)], [false, false])) := by
  simp [adaptiveStat, statHandler, memoize]

private noncomputable def biased : PMF Bool :=
  PMF.ofFintype (fun b => cond b (3 / 4) (1 / 4)) (by
    simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false]
    rw [ENNReal.div_add_div_same]
    norm_num
    exact ENNReal.div_self (by norm_num) (by finiteness))

example : CloseTo (runWith (statHandler (PMF.pure true)) adaptiveStat ([], []))
    (runWith (statHandler biased) adaptiveStat ([], [])) (1 / 2) := by
  have hclose : CloseTo (PMF.pure true) biased (1 / 4) := by
    have hd : dist (PMF.pure true) biased ≤ (1 / 4 : ℝ≥0) := by
      norm_num [Cslib.Probability.PMF.dist_eq, Fintype.sum_bool, PMF.pure_apply,
        biased, PMF.ofFintype_apply]
    simpa using closeTo_of_dist_le hd
  have h : CloseTo (runWith (statHandler (PMF.pure true)) adaptiveStat ([], []))
      (runWith (statHandler biased) adaptiveStat ([], [])) (2 * (1 / 4)) := by
    apply adaptiveStat_bounded.closeTo_runWith
    intro q st
    cases q with
    | inl msg =>
      simpa only [statHandler, signingCost, Nat.cast_one, one_mul] using
        hclose.map (fun b => (b, (st.1, msg :: st.2)))
    | inr key =>
      simpa only [statHandler, signingCost, Nat.cast_zero, zero_mul] using
        CloseTo.refl ((statHandler (PMF.pure true)) (.inr key) st)
  convert h using 1
  rw [← ENNReal.coe_ofNat 2, ← ENNReal.coe_ofNat 4, ← ENNReal.coe_one,
    ← ENNReal.coe_div (by norm_num), ← ENNReal.coe_div (by norm_num), ← ENNReal.coe_mul]
  norm_num

-- Zero budget stays zero even at infinite per-unit error; differing state breaks zero distance.
example (st : ℕ) :
    CloseTo
      (runWith (fun (_ : Unit) st => PMF.pure (true, st + 1)) (query ()) st)
      (PMF.pure (true, st + 1)) 0 := by
  have hb := IsCostBounded.query (spec := fun _ : Unit => Bool) (cost := fun _ => 0) ()
  have h := hb.closeTo_runWith (left := fun _ st => PMF.pure (true, st + 1))
      (right := fun _ st => PMF.pure (true, st + 1)) (ε := ⊤) (fun _ _ => by simp) st
  simpa only [Nat.cast_zero, zero_mul, runWith_query] using h

example : ¬ CloseTo (PMF.pure (true, (1 : ℕ))) (PMF.pure (true, (0 : ℕ))) 0 := by
  intro h
  have hs := h {(true, 1)}
  simp [PMF.toOuterMeasure_apply_singleton, PMF.pure_apply] at hs

end CslibFrontierTests.OracleSemantics
