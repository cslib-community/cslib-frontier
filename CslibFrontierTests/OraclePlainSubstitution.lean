/-
Copyright (c) 2026 Samuel Schlesinger, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
import CslibFrontier.Computability.Probabilistic.Oracle.RunState
import CslibFrontier.Computability.Probabilistic.Oracle.Memoize
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Tactic.PolyTime

/-!
# Plain numerical oracle composition and stateful substitution tests

Covers the ordinary-module facade (`assert_not_exists` for removed transitional APIs), plain
`IsOraclePPTOn` combinators (`cond`, `ite`, `finite_cases`, `iterate_spec`, `iterateWith_spec`),
and closed/open stateful oracle substitution (`run_interpret_preprocess`,
`run_interpret_preprocess_open` with memoization, and zero-allowance boundary).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.OraclePlainSubstitution

open Cslib Cslib.Probability Turing Turing.MultiTapeTM

-- Transitional callback and tidy spellings must not appear in the ordinary-module facade.
assert_not_exists Cslib.Probability.IsOraclePPTOn.query_take'
assert_not_exists Cslib.Probability.IsOraclePPTOn.map_with'
assert_not_exists Cslib.Probability.IsOraclePPTOn.iterateWith_spec'
assert_not_exists Cslib.Probability.IsTidyOraclePPTOn
assert_not_exists Turing.MultiTapePTM.Internal.Oracle.IsTidyOraclePPTOn

/-! ### Plain numerical oracle combinators -/

private noncomputable def selectedRequest (word : List Bool) :
    FunctionOracleComp Unit (List Bool) :=
  if word.headD false then List.take 1 <$> ProbOracleComp.query ((), word) else pure []

example : IsOraclePPTOn encBits encBits selectedRequest :=
  IsOraclePPTOn.cond (by fun_prop)
    (IsOraclePPTOn.query_take () ComputableInPolyTime.id' (.const 1))
    (ComputableInPolyTime.const []).isOraclePPTOn

private noncomputable def echoCount (request : Unit × List Bool) : StateT ℕ PMF (List Bool) :=
  fun calls => PMF.pure (request.2, calls + 1)

example : ProbOracleComp.runWith echoCount (selectedRequest []) 0 = PMF.pure ([], 0) ∧
    ProbOracleComp.runWith echoCount (selectedRequest [true, false]) 0 = PMF.pure ([true], 1) := by
  simp [selectedRequest, echoCount]

private noncomputable def askUnlessZero (n : ℕ) : FunctionOracleComp Unit (List Bool) :=
  if n = 0 then pure [] else List.take n <$> ProbOracleComp.query ((), [])

private theorem isOraclePPTOn_ask :
    IsOraclePPTOn encUnary encBits (fun n : ℕ => List.take n <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), [])) :=
  IsOraclePPTOn.query_take () (.const []) ComputableInPolyTime.id'

example : IsOraclePPTOn encUnary encBits askUnlessZero :=
  IsOraclePPTOn.ite (by polytime) (ComputableInPolyTime.const []).isOraclePPTOn isOraclePPTOn_ask

private noncomputable def constantOracle (k : ℕ) (_ : Unit × List Bool) :
    StateT ℕ PMF (List Bool) :=
  fun calls => PMF.pure (List.replicate k true, calls + 1)

private theorem run_constantOracle (k : ℕ) (request : Unit × List Bool) (calls : ℕ) :
    (constantOracle k request).run calls = PMF.pure (List.replicate k true, calls + 1) := rfl

example :
    (OracleComp.interpret
      (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) (constantOracle 5))
        (askUnlessZero 0)).run 0 = PMF.pure ([], 0) ∧
    (OracleComp.interpret
      (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) (constantOracle 5))
        (askUnlessZero 2)).run 0 = PMF.pure ([true, true], 1) := by
  simp [askUnlessZero, run_constantOracle]

private noncomputable def tagBranch (tag : Bool) (n : ℕ) : FunctionOracleComp Unit (List Bool) :=
  if tag then pure [] else List.take n <$> ProbOracleComp.query ((), [])

example : IsOraclePPTOn encUnary encBits (fun n : ℕ => tagBranch (decide (n = 0)) n) := by
  refine IsOraclePPTOn.finite_cases (tagEncoding := encBool) (tag := fun n => decide (n = 0))
    (branch := tagBranch) (by polytime) fun tag => ?_
  unfold tagBranch
  cases tag
  · exact isOraclePPTOn_ask
  · exact (ComputableInPolyTime.const []).isOraclePPTOn

private noncomputable def sampledStep (word : List Bool) (state : Bool) :
    FunctionOracleComp Unit Bool :=
  if word.headD false then ProbOracleComp.sample (ProbComp.uniform Bool) else pure state

example : IsOraclePPTOn encBits encBool
    (fun word => OracleComp.iterate word.length (sampledStep word) false) := by
  have hstep : IsOraclePPTOn (encProd encBits encBool) encBool
      (fun pair => sampledStep pair.1 pair.2) :=
    IsOraclePPTOn.cond (by fun_prop)
      (isPPTOn_uniform_bool (encProd encBits encBool)).isOraclePPTOn
      (ComputableInPolyTime.snd encBits encBool).isOraclePPTOn
  exact (IsOraclePPTOn.iterateWith_spec ComputableInPolyTime.length_bits (.const false) hstep
    (fun word _ state => word.headD false = false → state = false)
    (fun _ _ => rfl) (by
      intro word _ state _ hstate next hnext hfalse
      have hs : sampledStep word state = pure state := by
        unfold sampledStep
        rw [hfalse]
        rfl
      have hnext : next = state := by simpa [hs] using hnext
      subst next
      exact hstate hfalse)
    (size := fun _ => 1) (.const 1) (fun _ _ _ _ _ => by simp)).1

private noncomputable def collectStep (bits : List Bool) : FunctionOracleComp Unit (List Bool) :=
  (bits ++ ·) <$> (List.take 1 <$> ProbOracleComp.query ((), bits))

example : IsOraclePPTOn encUnary encBits (fun n => OracleComp.iterate n collectStep []) := by
  have hstep : IsOraclePPTOn encBits encBits collectStep :=
    (IsOraclePPTOn.query_take () ComputableInPolyTime.id' (.const 1)).map_with (by polytime)
  have hlen : ∀ {bits next : List Bool}, next ∈ OracleComp.support (collectStep bits) →
      next.length ≤ bits.length + 1 := by
    intro bits next h
    obtain ⟨prefix_, hprefix, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp h
    obtain ⟨reply, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hprefix
    simpa only [List.length_append] using Nat.add_le_add_left (List.length_take_le _ _) _
  have hpoly : PolyBounded (fun n : ℕ => (encUnary n).length) id :=
    .of_forall_le 1 1 fun n => by simp [encUnary_apply]
  exact (IsOraclePPTOn.iterate_spec (count := id) (initial := fun _ => [])
    ComputableInPolyTime.id' (.const []) hstep
    (fun _ i bits => bits.length ≤ i) (fun _ => le_rfl)
    (fun _ _ _ _ hbits _ hnext => (hlen hnext).trans (by lia))
    hpoly (fun _ _ _ hi hbits => by simp only [encBits_apply]; exact hbits.trans hi)).1

/-! ### Closed and open stateful oracle substitution -/

private noncomputable def requestHead (_ : List Bool) : FunctionOracleComp Unit (List Bool) :=
  List.take 1 <$> ProbOracleComp.query ((), [])

private theorem requestHead_isOraclePPTOn : IsOraclePPTOn encBits encBits requestHead :=
  IsOraclePPTOn.query_take () (.const []) (.const 1)

private noncomputable def respond (caller : List Bool) (_ : Unit × List Bool)
    (state : List Bool) : ProbComp (List Bool × List Bool) := do
  let bit ← ProbComp.uniform Bool
  return (bit :: caller, bit :: state)

example : IsPPTOn encBits (encProd encBits encBits) (fun word =>
    (OracleComp.interpret
      (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifFin n)) (respond word))
        (requestHead word)).run word) := by
  apply requestHead_isOraclePPTOn.run_interpret_preprocess (operationEncoding := encFinEnum Unit)
    (resources := fun caller _ => caller.length + 1)
    (by fun_prop) (by unfold respond; fun_prop)
    (by fun_prop) (fun caller state => caller.length ≤ state.length)
    (fun _ => le_rfl) (by fun_prop)
  intro caller request state hstate result hresult
  simp only [respond, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hresult
  obtain ⟨bit, _, hresult⟩ := hresult
  simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hresult
  subst result
  simp only [encBits_apply, List.length_cons]
  exact ⟨by lia, le_rfl, by lia⟩

example (word : List Bool) :
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifFin n)) (respond word))
        (requestHead word)).run word) =
      (PMF.uniformOfFintype Bool).map (fun bit => ([bit], bit :: word)) := by
  rw [ProbOracleComp.eval_run_interpret_eq_runWith]
  simp only [requestHead, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
  simp [respond, PMF.map_comp, Function.comp_def]

private noncomputable def memoClient (n : ℕ) : FunctionOracleComp Unit (List Bool) := do
  let first ← List.take n <$> ProbOracleComp.query ((), [])
  let second ← List.take n <$> ProbOracleComp.query ((), first)
  let third ← List.take n <$> ProbOracleComp.query ((), [])
  pure (second ++ third)

private noncomputable def cached (n : ℕ) (request : Unit × List Bool)
    (cache : List (List Bool × List Bool)) :
    FunctionOracleComp Unit (List Bool × List (List Bool × List Bool)) :=
  memoize (fun key => List.take n <$> ProbOracleComp.query ((), key)) request.2 cache

private noncomputable def twoLevel (n : ℕ) :
    FunctionOracleComp Unit (List Bool × List (List Bool × List Bool)) :=
  (OracleComp.interpret
    (OracleComp.sumHandler (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
      (cached n)) (memoClient n)).run []

example : IsOraclePPTOn encUnary (encProd encBits (encList (encProd encBits encBits)))
    twoLevel := by
  have hclient : IsOraclePPTOn encUnary encBits memoClient := by unfold memoClient; fun_prop
  have hcached : IsOraclePPTOn
      (encProd encUnary
        (encProd (encProd (encFinEnum Unit) encBits) (encList (encProd encBits encBits))))
      (encProd encBits (encList (encProd encBits encBits)))
      (fun pair => cached pair.1 pair.2.1 pair.2.2) := by
    unfold cached
    fun_prop
  unfold twoLevel
  apply hclient.run_interpret_preprocess_open
    (resources := fun n request => 4 * request.length + 2 * n + 3)
    (by fun_prop) hcached (.const [])
    (fun n cache => ∀ entry ∈ cache, entry.2.length ≤ n) (by simp) (by fun_prop)
  intro n request cache hcache result hresult
  obtain ⟨hreply, hcache', hgrowth⟩ := ProbOracleComp.memoize_call_size_le encBits encBits
    _ request.2 cache n hcache (fun value hvalue => by
      obtain ⟨reply, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hvalue
      exact List.length_take_le _ _) hresult
  exact ⟨hcache', by simpa only [encBits_apply] using hreply.trans (by lia), by
    simpa only [encBits_apply, Nat.add_assoc] using hgrowth⟩

private noncomputable def firstOnes (_ : Unit × List Bool) : StateT ℕ PMF (List Bool) :=
  fun calls => PMF.pure (List.replicate 5 (decide (calls = 0)), calls + 1)

-- A cache hit makes no external call, keeping the external counter at `2`.
example :
    (OracleComp.interpret
      (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) firstOnes)
        (twoLevel 3)).run 0 =
      PMF.pure (([false, false, false, true, true, true],
        [([true, true, true], [false, false, false]), ([], [true, true, true])]), 2) := by
  rw [← ProbOracleComp.runWith_eq_run_interpret]
  rw [twoLevel, ProbOracleComp.runWith_run_interpret]
  simp [memoClient, cached, memoize, StateT.run, firstOnes, List.lookup]

-- Zero-query boundary: a pure client needs allowance `0`.
example : IsPPTOn encBits (encProd encBits encBits) (fun word =>
    (OracleComp.interpret
      (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifFin n))
        (fun (_ : Unit × List Bool) (state : List Bool) =>
          (pure ([], state) : ProbComp (List Bool × List Bool))))
        (pure word : FunctionOracleComp Unit (List Bool))).run word) := by
  have hp : IsOraclePPTOn encBits encBits
      (fun word => (pure word : FunctionOracleComp Unit (List Bool))) := by fun_prop
  apply hp.run_interpret_preprocess (operationEncoding := encFinEnum Unit)
    (resources := fun _ _ => 0) (by fun_prop) (by fun_prop)
    (by fun_prop) (fun _ _ => True) (fun _ => trivial) (.const 0)
  intro caller request state _ result hresult
  simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hresult
  subst result
  simp only [encBits_apply, List.length_nil, Nat.add_zero]
  exact ⟨trivial, Nat.le_refl 0, le_rfl⟩

end CslibFrontierTests.OraclePlainSubstitution
