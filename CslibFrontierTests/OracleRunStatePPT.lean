/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Probabilistic.Oracle.RunState
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Tactic.PPT

/-!
# Stateful oracle `runState`, bounded-state wrappers, and state-dependent growth substitution

Covers `IsOraclePPTOn.isPPTOn_runState`, `IsOraclePPT.isPPTOn_runState`, the bounded-state and
`run`/`runEmptyOracle` wrappers, and non-degenerate witnesses (plus separation from
state-independent reply allowances) for `run_interpret_preprocess_open_of_bounded_growth`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.OracleRunStatePPT

open Cslib Cslib.Probability Turing Turing.MultiTapeTM

/-! ### `isPPTOn_runState` clients -/

private noncomputable def requestHead (_ : List Bool) : FunctionOracleComp Unit (List Bool) :=
  List.take 1 <$> ProbOracleComp.query ((), [])

private theorem requestHead_isOraclePPTOn : IsOraclePPTOn encBits encBits requestHead := by
  unfold requestHead
  fun_prop

private noncomputable def respond (caller : List Bool) (_ : Unit × List Bool) :
    StateT (List Bool) ProbComp (List Bool) := fun state => do
  let bit ← ProbComp.uniform Bool
  return (bit :: caller, bit :: state)

example : IsPPTOn encBits (encProd encBits encBits)
    (fun word => ((requestHead word).runState (respond word)).run word) := by
  apply requestHead_isOraclePPTOn.isPPTOn_runState (operationEncoding := encFinEnum Unit)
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

private noncomputable def oneTime (caller : ℕ × List Bool) (_ : Unit × List Bool) :
    StateT Bool ProbComp (List Bool) := fun used =>
  pure (if used then [] else caller.2, true)

example : IsPPTOn (encProd encUnary encBits) (encProd encBits encBool)
    (fun caller => ((requestHead caller.2).runState (oneTime caller)).run false) := by
  apply IsOraclePPT.isPPTOn_runState (program := fun _ word => requestHead word)
    (operationEncoding := encFinEnum Unit) (prepare := fun caller => caller)
    (resources := fun caller _ => caller.2.length)
    (by unfold requestHead; fun_prop) (by fun_prop) (by unfold oneTime; fun_prop)
    (by fun_prop) (fun _ _ => True) (fun _ => trivial) (by fun_prop)
  intro caller request used _ result hresult
  simp only [oneTime, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hresult
  subst result
  cases used <;> simp [encBool_apply]

/-! ### Bounded-state, `run`, and empty-oracle wrappers -/

private noncomputable def twoQueries : ℕ → List Bool → FunctionOracleComp Unit Bool :=
    fun n aux => do
      let a ← List.take n <$> ProbOracleComp.query ((), aux)
      let b ← List.take n <$> ProbOracleComp.query ((), a)
      return (a == b)

private theorem isOraclePPT_twoQueries : IsOraclePPT encBool twoQueries := by ppt [twoQueries]

example : IsOraclePPTOn (encProd encUnary encBits) (encProd encBool encBool)
    (fun caller : ℕ × List Bool => (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        fun (req : Unit × List Bool) (used : Bool) =>
          if !used then (·, true) <$> (List.take caller.1 <$> ProbOracleComp.query ((), req.2))
          else pure ([], true)) (twoQueries caller.1 caller.2)).run false) :=
  isOraclePPT_twoQueries.run_interpret_preprocess_open_of_state_le
    (operationEncoding := encFinEnum Unit) (by fun_prop) (by ppt) (.const false)
    (.const 1) fun _ b => by cases b <;> rfl

example : IsPPTOn (encProd encUnary encBits) (encProd encBool encBool)
    (fun caller : ℕ × List Bool => (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        fun (req : Unit × List Bool) (used : Bool) =>
          if !used then (fun b => (b :: req.2, true)) <$> ProbComp.uniform Bool
          else pure ([], true))
      (twoQueries caller.1 caller.2)).run false) :=
  isOraclePPT_twoQueries.run_interpret_preprocess_of_state_le
    (operationEncoding := encFinEnum Unit) (by fun_prop) (by ppt) (.const false)
    (.const 1) fun _ b => by cases b <;> rfl

example :
    IsPPTOn (encProd encUnary encBits) encBool
      (fun c : ℕ × List Bool =>
        (twoQueries c.1 c.2).run fun r => (· :: r.2) <$> ProbComp.uniform Bool) ∧
    IsPPTOn (encProd encUnary encBits) encBool
      (fun c : ℕ × List Bool => (twoQueries c.1 c.2).run fun _ => pure []) :=
  ⟨isOraclePPT_twoQueries.isPPTOn_run (operationEncoding := encFinEnum Unit) (by fun_prop) (by ppt),
    isOraclePPT_twoQueries.on.isPPTOn_runEmptyOracle⟩

/-! ### Open stateful substitution with state-dependent replies and separation witness -/

private noncomputable def echoHandler (_ : ℕ) (request : Unit × List Bool) (state : List Bool) :
    FunctionOracleComp Unit (List Bool × List Bool) := do
  let b ← ProbOracleComp.sample (ProbComp.uniform Bool)
  let ext ← List.take request.2.length <$> ProbOracleComp.query ((), request.2)
  return (state ++ state, state ++ (b :: ext))

private theorem echoHandler_isOraclePPTOn :
    IsOraclePPTOn
      (encHandlerCall encUnary (encFinEnum Unit) encBits)
      (encProd encBits encBits)
      (fun ⟨n, request, state⟩ => echoHandler n request state) := by
  unfold echoHandler
  let EIn := encHandlerCall encUnary (encFinEnum Unit) encBits
  apply (isPPTOn_uniform_bool EIn).isOraclePPTOn.bind_with
  apply IsOraclePPTOn.bind_with (middle := encBits)
  · have hcall : ComputableInPolyTime
        (fun p : (ℕ × (Unit × List Bool) × List Bool) × Bool => p.1.2)
        (encProd EIn encBool) (encProd (encProd (encFinEnum Unit) encBits) encBits) := by
      dsimp only [EIn, encHandlerCall]
      exact (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    let reqFn : (ℕ × (Unit × List Bool) × List Bool) × Bool → List Bool :=
      fun ⟨⟨_, ⟨_, word⟩, _⟩, _⟩ => word
    have hreq : ComputableInPolyTime reqFn (encProd EIn encBool) encBits :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hcall)
    have hlim : ComputableInPolyTime (fun p => (reqFn p).length) (encProd EIn encBool)
        encUnary :=
      ComputableInPolyTime.length_bits.comp hreq
    exact IsOraclePPTOn.query_take () hreq hlim
  · let EStep := encProd (encProd EIn encBool) encBits
    have hcall : ComputableInPolyTime
        (fun q : ((ℕ × (Unit × List Bool) × List Bool) × Bool) × List Bool => q.1.1.2)
        EStep (encProd (encProd (encFinEnum Unit) encBits) encBits) := by
      dsimp only [EStep, EIn, encHandlerCall]
      exact (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    let stFn : ((ℕ × (Unit × List Bool) × List Bool) × Bool) × List Bool → List Bool :=
      fun ⟨⟨⟨_, _, state⟩, _⟩, _⟩ => state
    let coinFn : ((ℕ × (Unit × List Bool) × List Bool) × Bool) × List Bool → Bool :=
      fun ⟨⟨_, coin⟩, _⟩ => coin
    let extFn : ((ℕ × (Unit × List Bool) × List Bool) × Bool) × List Bool → List Bool :=
      fun ⟨_, ext⟩ => ext
    have hst : ComputableInPolyTime stFn EStep encBits :=
      (ComputableInPolyTime.snd _ _).comp hcall
    have hcoinq : ComputableInPolyTime coinFn EStep encBool :=
      (ComputableInPolyTime.snd EIn encBool).comp (ComputableInPolyTime.fst _ _)
    have hextq : ComputableInPolyTime extFn EStep encBits :=
      ComputableInPolyTime.snd _ _
    have hpost : ComputableInPolyTime
        (fun q => (stFn q ++ stFn q, stFn q ++ (coinFn q :: extFn q)))
        EStep (encProd encBits encBits) :=
      (hst.bitsAppend hst).prod (hst.bitsAppend (hcoinq.bitsCons hextq))
    exact hpost.isOraclePPTOn

private theorem echoHandler_preserve {k n : ℕ} (request : Unit × List Bool) (state : List Bool)
    (hstate : k ≤ state.length) (result : List Bool × List Bool)
    (hresult : result ∈ OracleComp.support (echoHandler n request state)) :
    k ≤ result.2.length ∧
      result.2.length ≤ state.length + (request.2.length + 1) := by
  simp only [echoHandler, OracleComp.mem_supportWith_bind_iff,
    OracleComp.mem_supportWith_map_iff] at hresult
  obtain ⟨b, -, ext, hex, rfl⟩ := hresult
  obtain ⟨reply, -, rfl⟩ := hex
  simp only [List.length_append, List.length_cons]
  have htake := List.length_take_le request.2.length reply
  exact ⟨by omega, by omega⟩

private noncomputable def echoClient (m : ℕ) : FunctionOracleComp Unit (List Bool) :=
  OracleComp.iterate m (fun _ => List.take 1 <$> ProbOracleComp.query ((), [true])) []

private theorem echoClient_isOraclePPTOn : IsOraclePPTOn encUnary encBits echoClient := by
  refine IsOraclePPTOn.iterate_of_bounded_growth (count := id) (initial := fun _ => [])
    ComputableInPolyTime.id' (.const []) (by fun_prop) (growth := 1) ?_
  intro _ next hnext
  obtain ⟨reply, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
  simp only [encBits_apply]
  exact (List.length_take_le _ _).trans (Nat.le_add_left _ _)

private noncomputable def echoRun (n : ℕ) : FunctionOracleComp Unit (List Bool × List Bool) :=
  (OracleComp.interpret
    (OracleComp.sumHandler
      (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
      (echoHandler n))
    (echoClient (n + 1))).run (List.replicate n false)

example : IsOraclePPTOn encUnary (encProd encBits encBits) echoRun := by
  unfold echoRun
  refine echoClient_isOraclePPTOn.run_interpret_preprocess_open_of_bounded_growth
    (operationEncoding := encFinEnum Unit)
    (prepare := fun n => n + 1)
    (initial := fun n => List.replicate n false)
    (growth := fun _ w => w.length + 1)
    (by fun_prop) echoHandler_isOraclePPTOn (ComputableInPolyTime.bitsReplicate false)
    (fun n state => n ≤ state.length) (fun n => by simp)
    (PolyBounded.self.mono fun ⟨_, w⟩ => by simp only [length_encProd, encBits_apply]; omega)
    (fun n request state hstate result hresult => by
      simpa only [encBits_apply] using
        echoHandler_preserve (k := n) (n := n) request state hstate result hresult)

private noncomputable def parityOracle (_ : Unit × List Bool) : StateT ℕ PMF (List Bool) :=
  fun c => PMF.pure ([decide (c % 2 = 0)], c + 1)

private theorem run_echoHandler_one (c : ℕ) (state : List Bool) :
    ProbOracleComp.runWith parityOracle (StateT.run (echoHandler 1 ((), [true])) state) c =
      (PMF.uniformOfFintype Bool).map fun coin =>
        ((state ++ state, state ++ [coin, decide (c % 2 = 0)]), c + 1) := by
  simp only [StateT.run, echoHandler, parityOracle, runWith_norm, pmf_norm,
    ProbComp.eval_uniform, List.length_singleton, List.take_succ_cons, List.take_zero]
  rfl

example :
    ProbOracleComp.runWith parityOracle (echoRun 1) 0 =
      (PMF.uniformOfFintype (Bool × Bool)).map fun ⟨b₀, b₁⟩ =>
        (([false], [false, b₀, true, b₁, false]), 2) := by
  rw [echoRun, echoClient, OracleComp.iterate_succ, OracleComp.iterate_succ,
    OracleComp.iterate_zero]
  simp only [runWith_norm, pmf_norm, run_echoHandler_one]
  rw [← PMF.uniformOfFintype_prod Bool Bool]
  simp [pmf_norm]

private noncomputable def varEchoClient (n : ℕ) : FunctionOracleComp Unit (List Bool) :=
  OracleComp.iterate n (fun _ => List.take 1 <$> ProbOracleComp.query ((), List.replicate n true))
    []

example : IsOraclePPTOn encUnary (encProd encBits encBits) (fun n =>
    (OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (echoHandler n))
      (varEchoClient n)).run []) := by
  have hvar : IsOraclePPTOn encUnary encBits varEchoClient := by
    refine IsOraclePPTOn.iterateWith_of_bounded_growth (count := id) (initial := fun _ => [])
      ComputableInPolyTime.id' (.const []) ?_ (growth := fun _ => 1) (.const 1) ?_
    · have hreq : ComputableInPolyTime (fun p : ℕ × List Bool => List.replicate p.1 true)
          (encProd encUnary encBits) encBits :=
        (ComputableInPolyTime.bitsReplicate true).comp (ComputableInPolyTime.fst _ _)
      exact IsOraclePPTOn.query_take () hreq (ComputableInPolyTime.const 1)
    · intro _ _ next hnext
      obtain ⟨reply, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      simp only [encBits_apply]
      exact (List.length_take_le _ _).trans (Nat.le_add_left _ _)
  refine hvar.run_interpret_preprocess_open_of_bounded_growth
    (operationEncoding := encFinEnum Unit)
    (prepare := id) (initial := fun _ => [])
    (growth := fun _ w => w.length + 1)
    ComputableInPolyTime.id' echoHandler_isOraclePPTOn (.const [])
    (fun _ state => 0 ≤ state.length) (fun _ => Nat.zero_le _)
    (PolyBounded.self.mono fun ⟨_, w⟩ => by simp only [length_encProd, encBits_apply]; omega)
    (fun n request state _ result hresult => by
      simpa only [encBits_apply] using
        echoHandler_preserve (k := 0) (n := n) request state (Nat.zero_le _) result hresult)

-- Separation from state-independent reply allowances.
example (invariant : ℕ → List Bool → Prop)
    (hinit : ∀ n, invariant n (List.replicate n false))
    (hpres : ∀ n request state, invariant n state →
      ∀ result ∈ OracleComp.support (echoHandler n request state), invariant n result.2)
    (resources : ℕ → List Bool → ℕ) :
    ¬ (∀ (n : ℕ) (request : Unit × List Bool) (state : List Bool),
        invariant n state →
        ∀ result ∈ OracleComp.support (echoHandler n request state),
          result.1.length ≤ resources n request.2) := by
  have hstep : ∀ state : List Bool,
      (state ++ state, state ++ [true]) ∈ OracleComp.support (echoHandler 0 ((), []) state) := by
    intro state
    simp only [echoHandler, OracleComp.mem_supportWith_bind_iff,
      OracleComp.mem_supportWith_map_iff]
    exact ⟨true, by simp, [], ⟨[], by simp, rfl⟩, rfl⟩
  intro h
  have hreach : ∀ k : ℕ, ∃ state : List Bool, invariant 0 state ∧ k ≤ state.length := by
    intro k
    induction k with
    | zero => exact ⟨[], hinit 0, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨state, hinv, hk⟩ := ih
      refine ⟨state ++ [true], hpres 0 ((), []) state hinv _ (hstep state), ?_⟩
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
  obtain ⟨state, hinv, hk⟩ := hreach (resources 0 [] + 1)
  have hle := h 0 ((), []) state hinv _ (hstep state)
  simp only [List.length_append] at hle
  omega

end CslibFrontierTests.OracleRunStatePPT
