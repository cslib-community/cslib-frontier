/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann, Karn Seth
-/

-- upstream: local-only (tests)

import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Composition
import CslibFrontier.Crypto.Protocols.UC.Functionality.SubmitLatchConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Protocols.UC.SFE
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Tactic.SuppCases

/-!
# UC functionalities and composition tests
-/

/-!
## Tests for Ideal UC Oblivious Transfer and Secure Function Evaluation

Checked witnesses for `CslibFrontier/Crypto/Protocols/UC/ObliviousTransfer.lean` and
`CslibFrontier/Crypto/Protocols/UC/SFE.lean`:
1. `fot` positive delivery, pre-delivery polling (`none`), abort, post-abort `deliver` rejection,
   and repeated-write rejection for both sender `0` and receiver `1`.
2. Sender-hiding (`C = {1}`) and receiver-hiding (`C = {0}`) witnesses, paired with boundary checks
   showing distinguishability when `receiverChoice` is unset (`C = {1}`) or when honest receiver
   `1` is polled post-delivery (`C = {0}`).
3. Self-realization (`Realizes`), lazy multi-session budget and session isolation, and a concrete
   one-message plain-model OT scheme (`trivialPlainOT`) failing `Realizes _ (fot Bool)`.
4. Concrete 2-party (`otSFE`) and 3-party (`xor3SFE`) `fsfe` examples checking honest evaluation,
   abort, repeated-write rejection, early delivery rejection, selective abort, and pre- and
   post-output honest-input privacy.
-/

namespace CslibFrontierTests.Crypto.UCFunctionalities

open Polynomial
open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped NNReal ENNReal

private theorem stateT_map_apply {σ : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    {α β : Type} (f : α → β) (x : StateT σ m α) (s : σ) :
    (f <$> x) s = (fun p => (f p.1, p.2)) <$> x s :=
  StateT.run_map f x s

/-! ### `fot` delivery, abort, and repeated-write rejection -/

/-- Positive delivery on `fot (Fin 4)`: polling before delivery returns `none`, and polling after
delivery returns `some (.delivered 3)` when `b = true`. -/
example :
    (((fot (Fin 4)).toProtocol 0 ∅).run do
      let _ ← ProbOracleComp.query (Sum.inl ((0 : Fin 2), OTInput.send ⟨1, 3⟩))
      let _ ← ProbOracleComp.query (Sum.inl ((1 : Fin 2), OTInput.choose true))
      let pre ← ProbOracleComp.query (Sum.inl ((1 : Fin 2), OTInput.query))
      let st ← ProbOracleComp.query (Sum.inr OTBackdoor.query)
      let _ ← ProbOracleComp.query (Sum.inr OTBackdoor.deliver)
      let post ← ProbOracleComp.query (Sum.inl ((1 : Fin 2), OTInput.query))
      return (pre, st, post)).eval =
      PMF.pure (none, OTBackdoorReply.status ⟨true, true, false, false⟩,
        some (OTOutput.delivered (3 : Fin 4))) := by
  simp [Machine.run, Machine.link, fot, IdealFunctionality.toProtocol, OTState.status,
    OTState.receiverOutput, OTMessages.select, StateT.run, ProbOracleComp.sample_pure]

/-- Honest execution environment `honestOTEnv` succeeds with probability `1`. -/
example (κ : ℕ) (z : List Bool) :
    (exec (fot (Fin 4)).toProtocol (dummyAdversary 2 _ _) ∅
      (honestOTEnv ⟨(1 : Fin 4), 3⟩ false) κ z).eval = PMF.pure true :=
  eval_exec_honestOTEnv ⟨(1 : Fin 4), 3⟩ false κ z

/-- Abort on `fot`: once `.abort` occurs before delivery, receiver `1` sees `some .aborted`, a
subsequent `.deliver` is ignored, and sender `0` polling `.query` still sees `none`. -/
example :
    (((fot (Fin 4)).toProtocol 0 ∅).run do
      let _ ← ProbOracleComp.query (Sum.inl ((0 : Fin 2), OTInput.send ⟨1, 3⟩))
      let _ ← ProbOracleComp.query (Sum.inl ((1 : Fin 2), OTInput.choose true))
      let _ ← ProbOracleComp.query (Sum.inr OTBackdoor.abort)
      let _ ← ProbOracleComp.query (Sum.inr OTBackdoor.deliver)
      let r₁ ← ProbOracleComp.query (Sum.inl ((1 : Fin 2), OTInput.query))
      let r₀ ← ProbOracleComp.query (Sum.inl ((0 : Fin 2), OTInput.query))
      return (r₁, r₀)).eval =
      PMF.pure (some (OTOutput.aborted : OTOutput (Fin 4)),
        (none : Option (OTOutput (Fin 4)))) := by
  simp [Machine.run, Machine.link, fot, IdealFunctionality.toProtocol, OTState.receiverOutput,
    StateT.run, ProbOracleComp.sample_pure]

/-- Abort execution environment `abortOTEnv` succeeds with probability `1`. -/
example (κ : ℕ) (z : List Bool) :
    (exec (fot (Fin 4)).toProtocol (dummyAdversary 2 _ _) ∅
      (abortOTEnv ⟨(1 : Fin 4), 3⟩ true) κ z).eval = PMF.pure true :=
  eval_exec_abortOTEnv ⟨(1 : Fin 4), 3⟩ true κ z

/-- Repeated-write rejection on `fot`: a second `.send` by sender `0` and a second `.choose` by
receiver `1` are both ignored, so the first inputs prevail. -/
example :
    (((fot (Fin 4)).toProtocol 0 ∅).run do
      let _ ← ProbOracleComp.query (Sum.inl ((0 : Fin 2), OTInput.send ⟨0, 1⟩))
      let _ ← ProbOracleComp.query (Sum.inl ((0 : Fin 2), OTInput.send ⟨2, 3⟩))
      let _ ← ProbOracleComp.query (Sum.inl ((1 : Fin 2), OTInput.choose false))
      let _ ← ProbOracleComp.query (Sum.inl ((1 : Fin 2), OTInput.choose true))
      let _ ← ProbOracleComp.query (Sum.inr OTBackdoor.deliver)
      ProbOracleComp.query (Sum.inl ((1 : Fin 2), OTInput.query))).eval =
      PMF.pure (some (OTOutput.delivered (0 : Fin 4))) := by
  simp [Machine.run, Machine.link, fot, IdealFunctionality.toProtocol, OTState.receiverOutput,
    OTMessages.select, StateT.run, ProbOracleComp.sample_pure]

/-! ### Sender-hiding and receiver-hiding witnesses (plus boundary checks) -/

/-- Sender-hiding witness (`C = {1}`): with `b = false` fixed, changing `m₁` from `1` to `3` leaves
every corrupt-receiver + backdoor program identically distributed. -/
theorem sender_hiding_witness (κ : ℕ) :
    let prog : ProbOracleComp
        (protocolSpec 2 (OTInput (Fin 4)) (OTOutput (Fin 4))
          (RoutedNetQ 2 (OTInput (Fin 4)) OTBackdoor)
          (RoutedNetR (OTOutput (Fin 4)) OTBackdoorReply))
        (Option (OTOutput (Fin 4)) × OTBackdoorReply) := do
      let _ ← ProbOracleComp.query (Sum.inr (.inl ((1 : Fin 2), OTInput.choose true)))
      let _ ← ProbOracleComp.query (Sum.inr (.inr OTBackdoor.deliver))
      let st ← ProbOracleComp.query (Sum.inr (.inr OTBackdoor.query))
      let out ← ProbOracleComp.query (Sum.inr (.inl ((1 : Fin 2), OTInput.query)))
      return (match out with | .inl r => r | .inr _ => none,
              match st with | .inr r => r | .inl _ => .ack)
    (Prod.fst <$> Machine.closeProgram
      ((corruptRouter ({1} : Finset (Fin 2)) ((fot (Fin 4)).toProtocol κ {1})).runFrom prog
        { senderMsgs := some ⟨0, 1⟩, receiverChoice := some false })).eval =
      (Prod.fst <$> Machine.closeProgram
        ((corruptRouter ({1} : Finset (Fin 2)) ((fot (Fin 4)).toProtocol κ {1})).runFrom prog
          { senderMsgs := some ⟨0, 3⟩, receiverChoice := some false })).eval :=
  eval_runFrom_fot_corruptReceiver_eq_of_select_eq κ rfl _ false false

/-- Boundary check for sender hiding: when `receiverChoice` is NOT yet fixed (`none`), corrupt
receiver `1` can choose `true` and distinguish `m₁ = 1` from `m₁ = 3`. -/
example :
    let prog : ProbOracleComp
        (protocolSpec 2 (OTInput (Fin 4)) (OTOutput (Fin 4))
          (RoutedNetQ 2 (OTInput (Fin 4)) OTBackdoor)
          (RoutedNetR (OTOutput (Fin 4)) OTBackdoorReply))
        (RoutedNetR (OTOutput (Fin 4)) OTBackdoorReply) := do
      let _ ← ProbOracleComp.query (Sum.inr (.inl ((1 : Fin 2), OTInput.choose true)))
      let _ ← ProbOracleComp.query (Sum.inr (.inr OTBackdoor.deliver))
      ProbOracleComp.query (Sum.inr (.inl ((1 : Fin 2), OTInput.query)))
    (Prod.fst <$> Machine.closeProgram
      ((corruptRouter ({1} : Finset (Fin 2)) ((fot (Fin 4)).toProtocol 0 {1})).runFrom prog
        { senderMsgs := some ⟨0, 1⟩, receiverChoice := none })).eval ≠
      (Prod.fst <$> Machine.closeProgram
        ((corruptRouter ({1} : Finset (Fin 2)) ((fot (Fin 4)).toProtocol 0 {1})).runFrom prog
          { senderMsgs := some ⟨0, 3⟩, receiverChoice := none })).eval := by
  intro prog h
  have h1 : (Prod.fst <$> Machine.closeProgram
      ((corruptRouter ({1} : Finset (Fin 2)) ((fot (Fin 4)).toProtocol 0 {1})).runFrom prog
        { senderMsgs := some ⟨0, 1⟩, receiverChoice := none })).eval =
      PMF.pure (Sum.inl (some (OTOutput.delivered (1 : Fin 4)))) := by
    simp [prog, corruptRouter, IdealFunctionality.toProtocol, fot, OTState.receiverOutput,
      OTMessages.select, StateT.run, stateT_map_apply, ProbOracleComp.sample_pure]
  have h3 : (Prod.fst <$> Machine.closeProgram
      ((corruptRouter ({1} : Finset (Fin 2)) ((fot (Fin 4)).toProtocol 0 {1})).runFrom prog
        { senderMsgs := some ⟨0, 3⟩, receiverChoice := none })).eval =
      PMF.pure (Sum.inl (some (OTOutput.delivered (3 : Fin 4)))) := by
    simp [prog, corruptRouter, IdealFunctionality.toProtocol, fot, OTState.receiverOutput,
      OTMessages.select, StateT.run, stateT_map_apply, ProbOracleComp.sample_pure]
  rw [h1, h3] at h
  have hEq : (Sum.inl (some (OTOutput.delivered (1 : Fin 4))) :
      RoutedNetR (OTOutput (Fin 4)) OTBackdoorReply) =
      Sum.inl (some (OTOutput.delivered (3 : Fin 4))) := by
    have := congrArg (· (Sum.inl (some (OTOutput.delivered (1 : Fin 4))))) h
    simp [PMF.pure_apply] at this
  cases hEq

/-- Receiver-hiding witness (`C = {0}`): across party-`0` and backdoor queries, receiver `1`'s
choice bit `false` vs. `true` induces identical distributions. -/
theorem receiver_hiding_witness (κ : ℕ) :
    let netProg : ProbOracleComp
        (netSpec (RoutedNetQ 2 (OTInput (Fin 4)) OTBackdoor)
          (RoutedNetR (OTOutput (Fin 4)) OTBackdoorReply))
        (OTBackdoorReply × OTBackdoorReply) := do
      let st₀ ← ProbOracleComp.query (Sum.inr OTBackdoor.query)
      let _ ← ProbOracleComp.query (Sum.inl ((0 : Fin 2), OTInput.send ⟨0, 1⟩))
      let _ ← ProbOracleComp.query (Sum.inr OTBackdoor.deliver)
      let st₁ ← ProbOracleComp.query (Sum.inr OTBackdoor.query)
      return (match st₀ with | .inr r => r | .inl _ => .ack,
              match st₁ with | .inr r => r | .inl _ => .ack)
    (Prod.fst <$> Machine.closeProgram
      ((corruptRouter ({0} : Finset (Fin 2)) ((fot (Fin 4)).toProtocol κ {0})).runFrom
        (liftNet netProg) { receiverChoice := some false })).eval =
      (Prod.fst <$> Machine.closeProgram
        ((corruptRouter ({0} : Finset (Fin 2)) ((fot (Fin 4)).toProtocol κ {0})).runFrom
          (liftNet netProg) { receiverChoice := some true })).eval :=
  eval_runFrom_fot_corruptSender_flip κ false _
    { senderMsgs := none, delivered := false, aborted := false }

/-- Boundary check for receiver hiding: if honest receiver `1` is queried on the party port after
delivery (`Sum.inl (1, .query)`), then `b = false` and `b = true` produce distinct outputs when
`m₀ ≠ m₁`. -/
example :
    let prog : ProbOracleComp
        (protocolSpec 2 (OTInput (Fin 4)) (OTOutput (Fin 4))
          (RoutedNetQ 2 (OTInput (Fin 4)) OTBackdoor)
          (RoutedNetR (OTOutput (Fin 4)) OTBackdoorReply))
        (Option (OTOutput (Fin 4))) := do
      let _ ← ProbOracleComp.query (Sum.inr (.inl ((0 : Fin 2), OTInput.send ⟨0, 1⟩)))
      let _ ← ProbOracleComp.query (Sum.inr (.inr OTBackdoor.deliver))
      ProbOracleComp.query (Sum.inl ((1 : Fin 2), OTInput.query))
    (Prod.fst <$> Machine.closeProgram
      ((corruptRouter ({0} : Finset (Fin 2)) ((fot (Fin 4)).toProtocol 0 {0})).runFrom prog
        { receiverChoice := some false })).eval ≠
      (Prod.fst <$> Machine.closeProgram
        ((corruptRouter ({0} : Finset (Fin 2)) ((fot (Fin 4)).toProtocol 0 {0})).runFrom prog
          { receiverChoice := some true })).eval := by
  intro prog h
  have h0 : (Prod.fst <$> Machine.closeProgram
      ((corruptRouter ({0} : Finset (Fin 2)) ((fot (Fin 4)).toProtocol 0 {0})).runFrom prog
        { receiverChoice := some false })).eval =
      PMF.pure (some (OTOutput.delivered (0 : Fin 4))) := by
    simp [prog, corruptRouter, IdealFunctionality.toProtocol, fot, OTState.receiverOutput,
      OTMessages.select, StateT.run, stateT_map_apply, ProbOracleComp.sample_pure]
  have h1 : (Prod.fst <$> Machine.closeProgram
      ((corruptRouter ({0} : Finset (Fin 2)) ((fot (Fin 4)).toProtocol 0 {0})).runFrom prog
        { receiverChoice := some true })).eval =
      PMF.pure (some (OTOutput.delivered (1 : Fin 4))) := by
    simp [prog, corruptRouter, IdealFunctionality.toProtocol, fot, OTState.receiverOutput,
      OTMessages.select, StateT.run, stateT_map_apply, ProbOracleComp.sample_pure]
  rw [h0, h1] at h
  have hEq : (some (OTOutput.delivered (0 : Fin 4)) : Option (OTOutput (Fin 4))) =
      some (OTOutput.delivered (1 : Fin 4)) := by
    have := congrArg (· (some (OTOutput.delivered (0 : Fin 4)))) h
    simp [PMF.pure_apply] at this
  cases hEq

/-! ### Self-realization, multi-session isolation, and plain-model impossibility -/

example : Realizes (fot (Fin 4)).toProtocol (fot (Fin 4)) := Emulates.refl _

/-- Monotonicity check for `fot`: starting with `senderMsgs := some ⟨0, 1⟩`, any reachable
post-execution state locks `senderMsgs` to `some ⟨0, 1⟩`. -/
example (prog : ProbOracleComp
      (protocolSpec 2 (OTInput (Fin 4)) (OTOutput (Fin 4))
        (RoutedNetQ 2 (OTInput (Fin 4)) OTBackdoor)
        (RoutedNetR (OTOutput (Fin 4)) OTBackdoorReply)) Unit)
    {x : Unit × OTState (Fin 4)}
    (hx : x ∈ (Machine.closeEval
      ((corruptRouter ∅ ((fot (Fin 4)).toProtocol 0 ∅)).runFrom prog
        { senderMsgs := some ⟨0, 1⟩ })).support) :
    x.2.senderMsgs = some ⟨0, 1⟩ :=
  (OTState.monotone_of_mem_support_runFrom 0 ∅ prog { senderMsgs := some ⟨0, 1⟩ }
    hx).senderMsgs_lock ⟨0, 1⟩ rfl

example : ((fot Bool).multiSession (Fin 2)).toProtocol.PolyBounded 0 :=
  fot_multiSession_polyBounded Bool (Fin 2)

/-- Lazy multi-session `fot`: delivering session `0` leaves session `1` independent and idle. -/
example :
    ((((fot Bool).multiSession (Fin 2)).toProtocol 0 ∅).run do
      let _ ← ProbOracleComp.query (Sum.inl ((0 : Fin 2), ⟨0, OTInput.send ⟨false, true⟩⟩))
      let _ ← ProbOracleComp.query (Sum.inl ((1 : Fin 2), ⟨0, OTInput.choose true⟩))
      let _ ← ProbOracleComp.query (Sum.inr ⟨0, OTBackdoor.deliver⟩)
      let s₀ ← ProbOracleComp.query (Sum.inl ((1 : Fin 2), ⟨0, OTInput.query⟩))
      let s₁ ← ProbOracleComp.query (Sum.inl ((1 : Fin 2), ⟨1, OTInput.query⟩))
      return (s₀, s₁)).eval =
      PMF.pure (some (OTOutput.delivered true), (none : Option (OTOutput Bool))) := by
  simp [Machine.run, Machine.link, IdealFunctionality.multiSession, IdealFunctionality.toProtocol,
    lazySessionStep, fot, OTState.receiverOutput, OTMessages.select, StateT.run,
    ProbOracleComp.sample_pure, Function.update_self, Function.update_of_ne]

/-- Trivial one-message plain-model OT scheme sending `(m₀, m₁)` in the clear. -/
def trivialPlainOT : PlainSenderOT (Bool × Bool) where
  send _ m₀ m₁ := pure (m₀, m₁)
  recv _ c b := pure (if b then c.2 else c.1)

theorem trivialPlainOT_isPolyBounded : trivialPlainOT.IsPolyBounded 0 0 where
  send κ m₀ m₁ := by
    rw [Polynomial.eval_zero]
    exact OracleComp.IsCostBounded.pure _ 0
  recv κ c b := by
    rw [Polynomial.eval_zero]
    exact OracleComp.IsCostBounded.pure _ 0

theorem trivialPlainOT_acceptProb (κ : ℕ) (b : Bool) :
    trivialPlainOT.acceptProb κ b = 1 := by
  have h : (2 : ℝ≥0∞).toNNReal * (2 : ℝ≥0∞).toNNReal⁻¹ = 1 := by
    rw [mul_inv_cancel₀]
    simp [ENNReal.toNNReal_eq_zero_iff]
  cases b <;>
    simp [PlainSenderOT.acceptProb, PlainSenderOT.acceptGame, trivialPlainOT,
      Game.succProbability, ProbComp.eval_bind, PMF.bind_const, h]

/-- `trivialPlainOT` compiles to a `0`-call-bounded protocol. -/
example : trivialPlainOT.toProtocol.PolyBounded (0 + 0) :=
  trivialPlainOT.toProtocol_polyBounded trivialPlainOT_isPolyBounded

/-- `trivialPlainOT` is perfectly complete, yet cannot UC-realize `fot Bool`. -/
theorem not_realizes_trivialPlainOT : ¬ Realizes trivialPlainOT.toProtocol (fot Bool) := by
  refine not_realizes_fot_of_plainSenderOT (pR := 0) trivialPlainOT_isPolyBounded.recv
    (c := (1 / 2 : ℝ≥0)) (by norm_num) (Filter.Eventually.of_forall fun κ => ?_)
  rw [trivialPlainOT_acceptProb, trivialPlainOT_acceptProb]
  norm_num

/-! ### `fsfe`: 2-party `otSFE` and 3-party `xor3SFE` examples -/

/-- Zero-error UC realization of `fot (Fin 4)` via `otInSFEHybrid` over `otSFE (Fin 4)`. -/
example : Realizes (compose (otInSFEHybrid (Fin 4)) (otSFE (Fin 4)).toProtocol) (fot (Fin 4)) :=
  realizes_fot_of_otInSFEHybrid (Fin 4)

/-- Composition corollary: any protocol realizing `otSFE (Fin 4)` yields `fot (Fin 4)`. -/
example {NQ NR : Type}
    (π : Protocol 2 (SFEInput (OTMessages (Fin 4) ⊕ Bool)) (SFEOutput (Unit ⊕ Fin 4)) NQ NR)
    (hπ : Realizes π (otSFE (Fin 4))) :
    Realizes (compose (otInSFEHybrid (Fin 4)) π) (fot (Fin 4)) :=
  realizes_fot_of_realizes_otSFE hπ

/-- Boundary check for `otInSFEHybrid` simulation (`C = {0}`): when corrupted sender `0` submits a
malformed `.inr` input, `.deliver 1` runs on `otSFE`, and a subsequent `.abort` arrives, both the
real execution and `(fot, otInSFESim)` agree and evaluate to `true` (honest receiver `1` observes
`none`, not `some .aborted`). -/
example (κ : ℕ) (z : List Bool) :
    let env : Environment 2 (OTInput (Fin 4)) (OTOutput (Fin 4))
        (RoutedNetQ 2 (OTInput (Fin 4))
          (Unit ⊕ RoutedNetQ 2 (SFEInput (OTMessages (Fin 4) ⊕ Bool)) (SFEBackdoor 2)))
        (RoutedNetR (OTOutput (Fin 4))
          (Unit ⊕ RoutedNetR (SFEOutput (Unit ⊕ Fin 4)) (SFEBackdoorReply 2))) := fun _ _ => do
      let _ ← ProbOracleComp.query
        (spec := execSpec 2 (OTInput (Fin 4)) (OTOutput (Fin 4)) _ _)
        (Sum.inr (.inr (.inr (.inl ((0 : Fin 2), .input (.inr false))))))
      let _ ← ProbOracleComp.query
        (spec := execSpec 2 (OTInput (Fin 4)) (OTOutput (Fin 4)) _ _)
        (Sum.inl ((1 : Fin 2), .choose true))
      let _ ← ProbOracleComp.query
        (spec := execSpec 2 (OTInput (Fin 4)) (OTOutput (Fin 4)) _ _)
        (Sum.inr (.inr (.inr (.inr (.deliver 1)))))
      let _ ← ProbOracleComp.query
        (spec := execSpec 2 (OTInput (Fin 4)) (OTOutput (Fin 4)) _ _)
        (Sum.inr (.inr (.inr (.inr .abort))))
      let out ← ProbOracleComp.query
        (spec := execSpec 2 (OTInput (Fin 4)) (OTOutput (Fin 4)) _ _)
        (Sum.inl ((1 : Fin 2), .query))
      return decide (out = none)
    exec (compose (otInSFEHybrid (Fin 4)) (otSFE (Fin 4)).toProtocol) (dummyAdversary 2 _ _)
        {0} env κ z =
      exec (fot (Fin 4)).toProtocol (otInSFESim (Fin 4)) {0} env κ z ∧
    (exec (compose (otInSFEHybrid (Fin 4)) (otSFE (Fin 4)).toProtocol) (dummyAdversary 2 _ _)
        {0} env κ z).eval = PMF.pure true := by
  refine ⟨exec_compose_otInSFEHybrid_eq (Fin 4) {0} _ κ z, ?_⟩
  rw [exec_compose_dummy, exec_dummyAdversary]
  simp only [absorbHybrid, Machine.run, Machine.link, routeCorrupt, hybridWrap, otInSFEHybrid,
    corruptRouter, routeNet, liftParty, queryParty, queryAdv, StateT.run_map, StateT.run_lift,
    Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_map,
    ProbOracleComp.sample_pure, pure_bind, bind_pure_comp, Functor.map_map,
    Finset.mem_singleton, ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0)]
  simp [otSFE, IdealFunctionality.toProtocol, fsfe, SFEState.input, SFEState.backdoor, StateT.run,
    ProbOracleComp.sample_pure, SFEState.allSubmitted, SFEState.partyOutput, SFEState.eval?,
    otEvalFn, Fin.forall_fin_two, Function.update_self, Function.update_of_ne]

/-- Semantic difference witness: selective `.deliver 0` followed by `.abort` in `otSFE`. -/
example :
    (((otSFE (Fin 4)).toProtocol 0 ∅).run do
      let _ ← ProbOracleComp.query (Sum.inl ((0 : Fin 2), .input (.inl ⟨1, 3⟩)))
      let _ ← ProbOracleComp.query (Sum.inl ((1 : Fin 2), .input (.inr true)))
      let _ ← ProbOracleComp.query (Sum.inr (SFEBackdoor.deliver 0))
      let r₁Before ← ProbOracleComp.query (Sum.inl ((1 : Fin 2), .query))
      let _ ← ProbOracleComp.query (Sum.inr SFEBackdoor.abort)
      let r₀After ← ProbOracleComp.query (Sum.inl ((0 : Fin 2), .query))
      let r₁After ← ProbOracleComp.query (Sum.inl ((1 : Fin 2), .query))
      return (r₁Before, r₀After, r₁After)).eval =
      PMF.pure (none, some (.output (.inl ())), some .aborted) :=
  otSFE_selective_deliver_zero ⟨(1 : Fin 4), 3⟩ true 0

/-- 3-party Boolean XOR function `x ↦ (x₀ ⊕ x₁ ⊕ x₂)` given to every party. -/
def xor3Fn (x : Fin 3 → Bool) : Fin 3 → Bool := fun _ => x 0 ^^ x 1 ^^ x 2

/-- 3-party SFE for `xor3Fn`: honest evaluation delivers `x 0 ^^ x 1 ^^ x 2` to party `2`. -/
example (x : Fin 3 → Bool) (κ : ℕ) (z : List Bool) :
    (exec (fsfe xor3Fn).toProtocol (dummyAdversary 3 _ _) ∅
      (honestSFEEnv xor3Fn x 2) κ z).eval = PMF.pure true :=
  eval_exec_honestSFEEnv xor3Fn x 2 κ z

/-- 3-party SFE for `xor3Fn`: abort delivers `some .aborted` to party `1`. -/
example (x : Fin 3 → Bool) (κ : ℕ) (z : List Bool) :
    (exec (fsfe xor3Fn).toProtocol (dummyAdversary 3 _ _) ∅
      (abortSFEEnv x 1) κ z).eval = PMF.pure true :=
  eval_exec_abortSFEEnv xor3Fn x 1 κ z

/-- 3-party `fsfe`: early `.deliver 0` before all 3 submit is ignored, and repeated `.input` by
party `1` is rejected (`x = ![true, false, false]`, not `![true, true, false]`). -/
example :
    (((fsfe xor3Fn).toProtocol 0 ∅).run do
      let _ ← ProbOracleComp.query (Sum.inl ((0 : Fin 3), SFEInput.input true))
      let _ ← ProbOracleComp.query (Sum.inl ((1 : Fin 3), SFEInput.input false))
      let _ ← ProbOracleComp.query (Sum.inl ((1 : Fin 3), SFEInput.input true))
      let _ ← ProbOracleComp.query (Sum.inr (SFEBackdoor.deliver 0))
      let early ← ProbOracleComp.query (Sum.inl ((0 : Fin 3), SFEInput.query))
      let _ ← ProbOracleComp.query (Sum.inl ((2 : Fin 3), SFEInput.input false))
      let _ ← ProbOracleComp.query (Sum.inr (SFEBackdoor.deliver 0))
      let final ← ProbOracleComp.query (Sum.inl ((0 : Fin 3), SFEInput.query))
      return (early, final)).eval =
      PMF.pure (none, some (SFEOutput.output true)) := by
  simp [Machine.run, Machine.link, fsfe, SFEState.input, SFEState.backdoor,
    IdealFunctionality.toProtocol, SFEState.allSubmitted, SFEState.partyOutput, SFEState.eval?,
    xor3Fn, StateT.run, ProbOracleComp.sample_pure, Fin.forall_fin_succ, Function.update_self,
    Function.update_of_ne]

/-- 3-party honest-input privacy witness (`C = {0}`): two input vectors `![false, false, true]` and
`![false, true, false]` agreeing on `C = {0}` and having the same XOR `true` produce identical
corrupt-party and backdoor behavior even after `.deliver 0`. -/
theorem xor3_post_output_privacy_witness (κ : ℕ) :
    let x₁ : Fin 3 → Bool := ![false, false, true]
    let x₂ : Fin 3 → Bool := ![false, true, false]
    let netProg : ProbOracleComp
        (netSpec (RoutedNetQ 3 (SFEInput Bool) (SFEBackdoor 3))
          (RoutedNetR (SFEOutput Bool) (SFEBackdoorReply 3)))
        (Option (SFEOutput Bool)) := do
      let _ ← ProbOracleComp.query (Sum.inr (SFEBackdoor.deliver 0))
      let out ← ProbOracleComp.query (Sum.inl ((0 : Fin 3), SFEInput.query))
      return match out with | .inl r => r | .inr _ => none
    (Prod.fst <$> Machine.closeProgram
      ((corruptRouter ({0} : Finset (Fin 3)) ((fsfe xor3Fn).toProtocol κ {0})).runFrom
        (liftNet netProg) { inputs := fun i => some (x₁ i) })).eval =
      (Prod.fst <$> Machine.closeProgram
        ((corruptRouter ({0} : Finset (Fin 3)) ((fsfe xor3Fn).toProtocol κ {0})).runFrom
          (liftNet netProg) { inputs := fun i => some (x₂ i) })).eval := by
  refine eval_runFrom_fsfe_corrupt_inputs_eq ({0} : Finset (Fin 3)) xor3Fn κ
    (fun i hi => by simp only [Finset.mem_singleton] at hi; subst hi; rfl)
    (fun _ => false) false _

/-- 3-party pre-output privacy witness (`C = {0}`): when party `2` has not yet submitted,
honest party `1`'s input (`false` vs. `true`) is completely hidden from `C = {0}` and the
backdoor, even if the adversary attempts `.deliver 0`. -/
theorem xor3_pre_allSubmitted_privacy_witness (κ : ℕ) :
    let s₁ : SFEState 3 Bool := { inputs := ![some false, some false, none] }
    let s₂ : SFEState 3 Bool := { inputs := ![some false, some true, none] }
    let netProg : ProbOracleComp
        (netSpec (RoutedNetQ 3 (SFEInput Bool) (SFEBackdoor 3))
          (RoutedNetR (SFEOutput Bool) (SFEBackdoorReply 3)))
        (Option (SFEOutput Bool)) := do
      let _ ← ProbOracleComp.query (Sum.inr (SFEBackdoor.deliver 0))
      let out ← ProbOracleComp.query (Sum.inl ((0 : Fin 3), SFEInput.query))
      return match out with | .inl r => r | .inr _ => none
    (Prod.fst <$> Machine.closeProgram
      ((corruptRouter ({0} : Finset (Fin 3)) ((fsfe xor3Fn).toProtocol κ {0})).runFrom
        (liftNet netProg) s₁)).eval =
      (Prod.fst <$> Machine.closeProgram
        ((corruptRouter ({0} : Finset (Fin 3)) ((fsfe xor3Fn).toProtocol κ {0})).runFrom
          (liftNet netProg) s₂)).eval := by
  refine eval_runFrom_fsfe_corrupt_preAllSubmitted_eq ({0} : Finset (Fin 3)) xor3Fn κ
    ⟨fun i hi => by simp only [Finset.mem_singleton] at hi; subst hi; rfl,
     fun i => by fin_cases i <;> rfl,
     fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩
    ⟨2, by decide, rfl⟩ _

/-- Monotonicity check for `fsfe`: once party `0` submits `true`, any reachable post-execution state
preserves `inputs 0 = some true`. -/
example (prog : ProbOracleComp
      (protocolSpec 3 (SFEInput Bool) (SFEOutput Bool)
        (RoutedNetQ 3 (SFEInput Bool) (SFEBackdoor 3))
        (RoutedNetR (SFEOutput Bool) (SFEBackdoorReply 3))) Unit)
    {x : Unit × SFEState 3 Bool}
    (hx : x ∈ (Machine.closeEval
      ((corruptRouter ∅ ((fsfe xor3Fn).toProtocol 0 ∅)).runFrom prog
        { inputs := ![some true, none, none] })).support) :
    x.2.inputs 0 = some true :=
  (SFEState.monotone_of_mem_support_runFrom xor3Fn 0 ∅ prog
    { inputs := ![some true, none, none] } hx).inputs_lock 0 true rfl

end CslibFrontierTests.Crypto.UCFunctionalities

/-!
## Tests for subroutine replacement and call-bounded UC composition

The one-party hybrid protocol `relay` answers every input by asking its subroutine. Composed with
the functionality `bitFunc b`, which answers every input with `b`, the environment `askParty` sees
`b` whatever the adversary (`eval_exec_compose_relay`): the composed protocol really runs the
subroutine. Consequently, `relay` composed with `bitFunc true` does not emulate `relay` composed
with `bitFunc false` (`not_emulatesDummyWithin_compose_relay`), so the conclusion of the
call-bounded composition theorem (`UC.Emulates.compose`, #6043) is not trivially true. That theorem
is instantiated on self-emulation, with the explicit simulator budget and error it produces, and the
budgets of the composed protocol and of the absorbed environment are checked on `relay`.
-/

namespace CslibFrontierTests.Crypto.UCComposition

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped NNReal

/-- The one-party functionality answering every input with the bit `b`. -/
def bitFunc (b : Bool) : IdealFunctionality 1 Unit Bool Unit Unit where
  State := Unit
  init _ _ := pure ()
  onInput _ _ := pure (some b)
  onBackdoor _ := pure ()

/-- The one-party hybrid protocol that answers each input by passing it to its subroutine. -/
def relay : HybridProtocol 1 Unit Bool Unit Unit Unit Bool := fun _ _ => {
  State := Unit
  init := pure ()
  handle
    | .inl p => StateT.lift (ProbOracleComp.query (spec := partySpec 1 Unit Bool) p)
    | .inr _ => pure () }

theorem relay_polyBounded : relay.PolyBounded 1 := fun κ C => by
  rw [Polynomial.eval_one]
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q s => ?_⟩
  rcases q with p | q
  · change OracleComp.IsQueryBounded
      ((fun a => (a, s)) <$> ProbOracleComp.query (spec := partySpec 1 Unit Bool) p) 1
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
  · exact OracleComp.IsCostBounded.pure _ _

/-- Ideal functionalities make no calls. -/
theorem bitFunc_polyBounded (b : Bool) : (bitFunc b).toProtocol.PolyBounded 0 := fun κ C =>
  ⟨OracleComp.IsCostBounded.pure _ _, fun q s => by
    rcases q with p | q <;> exact OracleComp.IsCostBounded.pure _ _⟩

/-- Activate party `0` once and output whether it answered `true`. -/
def askParty {AdvQ AdvR : Type} : Environment 1 Unit Bool AdvQ AdvR := fun _ _ => do
  let r ← ProbOracleComp.query (spec := execSpec 1 Unit Bool AdvQ AdvR) (Sum.inl (0, ()))
  return decide (r = some true)

theorem askParty_polyBounded {AdvQ AdvR : Type} :
    (askParty : Environment 1 Unit Bool AdvQ AdvR).PolyBounded 1 := fun κ z => by
  rw [Polynomial.eval_one]
  simp only [askParty, bind_pure_comp, ProbOracleComp.query]
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)

/-- With no corruptions, the environment sees the subroutine's bit through `relay`, whatever the
adversary. -/
theorem eval_exec_compose_relay (b : Bool) {AdvQ AdvR : Type}
    (S : ExecAdversary 1 Unit Bool (Unit ⊕ RoutedNetQ 1 Unit Unit) (Unit ⊕ RoutedNetR Bool Unit)
      AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    (exec (compose relay (bitFunc b).toProtocol) S ∅ askParty κ z).eval = PMF.pure b := by
  simp only [exec, Machine.run, Machine.link, askParty, execMachine, Machine.comp,
    Machine.closeProgram_bind, Machine.closeProgram_map, Machine.closeProgram_sample,
    Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure]
  simp only [liftAdversary, Machine.liftRight, StateT.run, compose, Machine.comp, corruptRouter,
    hybridWrap, relay, bitFunc, IdealFunctionality.toProtocol, interp_norm,
    ProbOracleComp.sample_pure, Finset.notMem_empty, ↓reduceIte, bind_pure_comp, map_pure,
    Fin.isValue, StateT.lift, Machine.runFrom_map, Machine.runFrom_query, Prod.map_apply, id_eq,
    Machine.closeProgram_pure, ProbComp.eval_map, liftParty]
  calc _ = PMF.map (Function.const _ b) _ := by congr 1 with a : 1; cases b <;> rfl
    _ = PMF.pure b := PMF.map_const _ _

/-- The environment `askParty` tells `relay` with `bitFunc true` from `relay` with `bitFunc false`
against every simulator. -/
theorem advantage_compose_relay
    (S : Adversary 1 (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit))
      (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit))) (κ : ℕ) (z : List Bool) :
    advantage (compose relay (bitFunc true).toProtocol) (compose relay (bitFunc false).toProtocol)
      (dummyAdversary 1 _ _) S ∅ askParty κ z = 1 := by
  rw [advantage, eval_exec_compose_relay, eval_exec_compose_relay, Game.advantage_pure_false]
  simp [Game.succProbability, PMF.pure_apply]

/-- The conclusion of the composition theorem is not vacuous: `relay` composed with `bitFunc true`
does not emulate `relay` composed with `bitFunc false`, for any simulator budget and any error
below `1`. -/
theorem not_emulatesDummyWithin_compose_relay (pD : Polynomial ℕ) (ε : Polynomial ℕ → ℕ → ℝ≥0)
    (hε : ε 1 0 < 1) :
    ¬ EmulatesDummyWithin (compose relay (bitFunc true).toProtocol)
      (compose relay (bitFunc false).toProtocol) pD ε := by
  rintro ⟨S, -, hadv⟩
  have := hadv ∅ askParty 1 askParty_polyBounded 0 []
  rw [advantage_compose_relay] at this
  exact absurd hε (not_lt.mpr this)

/-- The dummy adversary simulates itself with zero error. -/
theorem emulatesDummyWithin_refl (b : Bool) :
    EmulatesDummyWithin (bitFunc b).toProtocol (bitFunc b).toProtocol 1 (fun _ _ => 0) :=
  ⟨dummyAdversary 1 _ _, dummyAdversary_polyBounded 1 _ _, fun _ _ _ _ _ _ => by simp⟩

/-- The composition theorem for dummy-adversary simulators, on `relay`: the composed simulator has
budget `1 + 1`, and the error is evaluated at the absorbed environment budget. -/
example (b : Bool) :
    EmulatesDummyWithin (compose relay (bitFunc b).toProtocol)
      (compose relay (bitFunc b).toProtocol) (1 + 1) (fun _ _ => 0) :=
  (emulatesDummyWithin_refl b).compose relay_polyBounded

/-- The concrete composition theorem on `relay`, with its explicit simulator overhead. -/
example (b : Bool) :
    EmulatesWithin (compose relay (bitFunc b).toProtocol) (compose relay (bitFunc b).toProtocol)
      (compSimPoly ((compSimPoly 1).comp (Polynomial.X + 1) + 1)) (fun _ _ _ => 0) :=
  ((emulatesDummyWithin_refl b).emulatesWithin).compose relay_polyBounded

/-- Evaluation check for `eval_compSimPoly` on the composed simulator overhead above. -/
example (κ : ℕ) :
    (compSimPoly ((compSimPoly 1).comp (Polynomial.X + 1) + 1)).eval κ =
      κ * (2 * κ + 5) + (2 * κ + 4) := by
  simp only [eval_compSimPoly, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_X,
    Polynomial.eval_one]
  ring

/-- Signature check for `RealizesWithin.compose_trans` on `relay` and `bitFunc b` with a
hypothetical outer realization `hρG` (not a security claim; non-vacuity of composition is
`not_emulatesDummyWithin_compose_relay`). -/
example {GQ GR : Type} (b : Bool) (G : IdealFunctionality 1 Unit Bool GQ GR)
    (g' : Polynomial ℕ) (ε' : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0)
    (hρG : RealizesWithin (compose relay (bitFunc b).toProtocol) G g' ε') :
    RealizesWithin (compose relay (bitFunc b).toProtocol) G
      (g'.comp (Polynomial.X + compSimPoly ((compSimPoly 1).comp (Polynomial.X + 1) + 1)))
      (fun pA pZ κ => 0 +
        ε' ((compSimPoly ((compSimPoly 1).comp (Polynomial.X + 1) + 1)).comp
          (Polynomial.X + pA)) pZ κ) :=
  RealizesWithin.compose_trans relay_polyBounded
    (show RealizesWithin (bitFunc b).toProtocol (bitFunc b) (compSimPoly 1) (fun _ _ _ => 0) from
      (emulatesDummyWithin_refl b).emulatesWithin) hρG

/-- The asymptotic composition theorem on `relay`. -/
example (b : Bool) :
    Emulates (compose relay (bitFunc b).toProtocol) (compose relay (bitFunc b).toProtocol) :=
  (Emulates.refl _).compose relay_polyBounded

/-- The composed protocol has a polynomial budget, and absorbing `relay` into `askParty` gives an
environment of the subroutine with budget `absorbPoly 1 1`, that is, `1 + 1 + 1 * (1 + 2) = 5`
calls. -/
example (C : Finset (Fin 1)) (b : Bool) :
    (compose relay (bitFunc b).toProtocol).PolyBounded ((1 + 1) * (0 + 1) + 0) ∧
      (absorbHybrid (NQ := Unit) (NR := Unit) C relay askParty).PolyBounded (absorbPoly 1 1) ∧
      ∀ κ, (absorbPoly 1 1).eval κ = 5 :=
  ⟨compose_polyBounded relay_polyBounded (bitFunc_polyBounded b),
    absorbHybrid_polyBounded C relay_polyBounded askParty_polyBounded, fun κ => by simp⟩

end CslibFrontierTests.Crypto.UCComposition

/-!
## Concrete `SubmitLatch` soundness, pre-finalization non-interference, and sharpness checks
-/

namespace CslibFrontierTests.Crypto.ConcreteSubmitLatch

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped NNReal

private theorem closeEval_corruptRouter_queryParty_pure {n : ℕ} {In Out BackQ BackR α : Type}
    (F : IdealFunctionality n In Out BackQ BackR) (κ : ℕ) (C : Finset (Fin n))
    {onIn : Fin n → In → F.State → Option Out × F.State}
    (hIn : ∀ i x s, (F.onInput i x).run s = pure (onIn i x s))
    (i : Fin n) (x : In) (s : F.State)
    (cont : (protocolSpec n In Out (RoutedNetQ n In BackQ) (RoutedNetR Out BackR))
      (Sum.inl (i, x)) → ProbOracleComp (protocolSpec n In Out (RoutedNetQ n In BackQ)
      (RoutedNetR Out BackR)) α) :
    Machine.closeEval ((corruptRouter C (F.toProtocol κ C)).runFrom
      (queryParty i x >>= cont) s) =
      Machine.closeEval ((corruptRouter C (F.toProtocol κ C)).runFrom
        (cont (if i ∈ C then (none, s) else onIn i x s).1)
        (if i ∈ C then (none, s) else onIn i x s).2) :=
  Machine.closeEval_runFrom_query_pure (corruptRouter C (F.toProtocol κ C))
    (Sum.inl (i, x)) s _ _ cont
    (congrArg Machine.closeEval (F.corruptRouter_handle_inl_run_pure κ C hIn i x s))

private theorem closeEval_corruptRouter_queryAdv_inr_pure {n : ℕ} {In Out BackQ BackR α : Type}
    (F : IdealFunctionality n In Out BackQ BackR) (κ : ℕ) (C : Finset (Fin n))
    {onIn : Fin n → In → F.State → Option Out × F.State}
    {onBack : BackQ → F.State → BackR × F.State}
    (hIn : ∀ i x s, (F.onInput i x).run s = pure (onIn i x s))
    (hBack : ∀ q s, (F.onBackdoor q).run s = pure (onBack q s))
    (bq : BackQ) (s : F.State)
    (cont : (protocolSpec n In Out (RoutedNetQ n In BackQ) (RoutedNetR Out BackR))
      (Sum.inr (Sum.inr bq)) → ProbOracleComp (protocolSpec n In Out (RoutedNetQ n In BackQ)
      (RoutedNetR Out BackR)) α) :
    Machine.closeEval ((corruptRouter C (F.toProtocol κ C)).runFrom
      (queryAdv (Sum.inr bq) >>= cont) s) =
      Machine.closeEval ((corruptRouter C (F.toProtocol κ C)).runFrom
        (cont (.inr (onBack bq s).1)) (onBack bq s).2) := by
  refine Machine.closeEval_runFrom_query_pure (corruptRouter C (F.toProtocol κ C))
    (Sum.inr (Sum.inr bq)) s _ _ cont ?_
  rw [F.corruptRouter_handle_inr_run_pure κ C hIn hBack (Sum.inr bq) s]
  exact congrArg (fun p => Machine.closeEval (pure p)) (routedPure_inr C onIn onBack bq s)

private def submitLatchOverwriteEnv {n : ℕ} {M AdvQ AdvR : Type} (submitter : Fin n)
    (m₀ m₁ : M) : Environment n (SubmitLatchInput M) (SubmitLatchOutput M) AdvQ AdvR :=
  fun _ _ => do
    let _ ← queryParty (AdvQ := AdvQ) (AdvR := AdvR) submitter (.submit m₀)
    let _ ← queryParty (AdvQ := AdvQ) (AdvR := AdvR) submitter (.submit m₁)
    pure true

private theorem submitLatchOverwriteEnv_isQueryBounded {n : ℕ} {M AdvQ AdvR : Type}
    (submitter : Fin n) (m₀ m₁ : M) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded
      (submitLatchOverwriteEnv (AdvQ := AdvQ) (AdvR := AdvR) submitter m₀ m₁ κ z) 2 := by
  dsimp only [submitLatchOverwriteEnv, queryParty]
  have h₁ : OracleComp.IsQueryBounded
      (ProbOracleComp.query (spec := execSpec n (SubmitLatchInput M) (SubmitLatchOutput M)
        AdvQ AdvR) (.inl (submitter, .submit m₀))) 1 :=
    OracleComp.IsCostBounded.query _
  have h₂ : OracleComp.IsQueryBounded
      (ProbOracleComp.query (spec := execSpec n (SubmitLatchInput M) (SubmitLatchOutput M)
        AdvQ AdvR) (.inl (submitter, .submit m₁))) 1 :=
    OracleComp.IsCostBounded.query _
  exact (h₁.bind fun _ => h₂.bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by decide)

private theorem succProbability_submitLatchOverwrite_eq_one {n : ℕ} {M AdvQ AdvR : Type}
    [DecidableEq M] (submitter : Fin n) (A : ExecAdversary n (SubmitLatchInput M)
      (SubmitLatchOutput M) (SubmitLatchBackQ M) (SubmitLatchBackR M) AdvQ AdvR)
    {C : Finset (Fin n)} (hs : submitter ∉ C) {m₀ m₁ : M} (hne : m₀ ≠ m₁)
    (κ : ℕ) (z : List Bool) :
    Game.succProbability (submitLatchSoundnessGame n submitter M true A
      ⟨C, submitLatchOverwriteEnv submitter m₀ m₁, z⟩ κ) = 1 := by
  rw [Game.succProbability_eq_one_iff]
  dsimp only [submitLatchSoundnessGame]
  refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun st₀ hst₀ => ?_
  rcases st₀ with ⟨sA, sF⟩
  have hP := (mem_support_execMachine_init hst₀).2
  supp_cases hP [IdealFunctionality.toProtocol, fsubmitLatchGuard]
  have hstep : ∀ (m : M) (sF : SubmitLatchGuardState M)
      (cont : (execSpec n (SubmitLatchInput M) (SubmitLatchOutput M) AdvQ AdvR)
          (Sum.inl (submitter, .submit m)) →
        ProbOracleComp (execSpec n (SubmitLatchInput M) (SubmitLatchOutput M) AdvQ AdvR) Bool),
      Machine.closeEval
          ((execMachine (fsubmitLatchGuard n submitter M true).toProtocol A κ C).runFrom
            (queryParty (AdvQ := AdvQ) (AdvR := AdvR) submitter (.submit m) >>= cont) (sA, sF)) =
        Machine.closeEval
          ((execMachine (fsubmitLatchGuard n submitter M true).toProtocol A κ C).runFrom
            (cont (sF.onInput true submitter submitter (.submit m)).1)
            (sA, (sF.onInput true submitter submitter (.submit m)).2)) := by
    intro m sF cont
    refine Machine.closeEval_runFrom_query_pure
      (execMachine (fsubmitLatchGuard n submitter M true).toProtocol A κ C)
      (Sum.inl (submitter, .submit m)) (sA, sF) _ _ cont ?_
    rw [execMachine_handle_inl_of_notMem (fsubmitLatchGuard n submitter M true).toProtocol A κ C hs
      (.submit m) (sA, sF)]
    uc_norm [IdealFunctionality.toProtocol, fsubmitLatchGuard, StateT.run]
  dsimp only [submitLatchOverwriteEnv]
  simp only [decide_eq_false hs]
  rw [hstep m₀, hstep m₁]
  uc_norm
  refine congrArg PMF.pure ?_
  simp [SubmitLatchGuardState.onInput, SubmitLatchGuardState.badTransition, bne_iff_ne, hne.symm]

private def submitLatchFinalizeDist {n : ℕ} {M : Type} [DecidableEq M] (submitter : Fin n)
    (m₀ m₁ : M) :
    Environment n (SubmitLatchChallengeInput M) (SubmitLatchOutput M)
      (RoutedNetQ n (SubmitLatchChallengeInput M) (SubmitLatchBackQ M))
      (RoutedNetR (SubmitLatchOutput M) (SubmitLatchBackR M)) :=
  fun _ _ => do
    let _ ← queryParty submitter (.submitPair m₀ m₁)
    let _ ← queryAdv (.inr .finalize)
    let r ← queryAdv (.inr .poll)
    pure <| decide (r = .inr (.status true (some (some m₀)) false))

private theorem submitLatchFinalizeDist_isQueryBounded {n : ℕ} {M : Type} [DecidableEq M]
    (submitter : Fin n) (m₀ m₁ : M) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (submitLatchFinalizeDist submitter m₀ m₁ κ z) 3 := by
  dsimp only [submitLatchFinalizeDist, queryParty, queryAdv]
  exact ((OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by decide)

private theorem eval_exec_submitLatchFinalizeDist {n : ℕ} {M : Type} [DecidableEq M]
    (submitter : Fin n) (m₀ m₁ : M) (b : Bool) (C : Finset (Fin n)) (κ : ℕ) (z : List Bool) :
    (exec (fsubmitLatchChallenge n submitter M true b).toProtocol (dummyAdversary n _ _) C
      (submitLatchFinalizeDist submitter m₀ m₁) κ z).eval =
      PMF.pure (decide (submitter ∉ C) && (!b || decide (m₀ = m₁))) := by
  let F := fsubmitLatchChallenge n submitter M true b
  let onIn := fun i x (s : SubmitLatchState M) => s.challengeInput submitter i b x
  let onBack := fun q (s : SubmitLatchState M) => s.onBackdoor q
  let s₀ : F.State := ({ submitterCorrupt := decide (submitter ∈ C) } : SubmitLatchState M)
  rw [exec_dummyAdversary, Machine.eval_run_of_init_pure _ _ (ProbComp.eval_pure s₀)]
  dsimp only [submitLatchFinalizeDist]
  rw [closeEval_corruptRouter_queryParty_pure F κ C (onIn := onIn) (fun _ _ _ => rfl),
    closeEval_corruptRouter_queryAdv_inr_pure F κ C (onIn := onIn) (onBack := onBack)
      (fun _ _ _ => rfl) (fun _ _ => rfl),
    closeEval_corruptRouter_queryAdv_inr_pure F κ C (onIn := onIn) (onBack := onBack)
      (fun _ _ _ => rfl) (fun _ _ => rfl)]
  uc_norm
  by_cases hs : submitter ∈ C <;> cases b <;> by_cases hm : m₀ = m₁ <;>
    simp [s₀, onIn, onBack, SubmitLatchState.challengeInput, SubmitLatchState.onInput,
      SubmitLatchState.onBackdoor, hs, hm, Ne.symm]

private theorem advantage_fsubmitLatchChallenge_eq_one {n : ℕ} {M : Type} [DecidableEq M]
    (submitter : Fin n) {C : Finset (Fin n)} (hs : submitter ∉ C) {m₀ m₁ : M} (hne : m₀ ≠ m₁)
    (κ : ℕ) (z : List Bool) :
    advantage (fsubmitLatchChallenge n submitter M true false).toProtocol
      (fsubmitLatchChallenge n submitter M true true).toProtocol
      (dummyAdversary n _ _) (dummyAdversary n _ _) C
      (submitLatchFinalizeDist submitter m₀ m₁) κ z = 1 := by
  rw [advantage, eval_exec_submitLatchFinalizeDist, eval_exec_submitLatchFinalizeDist]
  simp only [hs, not_false_eq_true, decide_true, Bool.true_and,
    Bool.not_false, Bool.true_or, Bool.not_true, hne, decide_false, Bool.false_or]
  exact Game.advantage_pure_of_ne (by decide)

private def submitLatchOverwritableOnInput {n : ℕ} {M : Type} (submitter i : Fin n)
    (x : SubmitLatchInput M) (s : SubmitLatchState M) :
    Option (SubmitLatchOutput M) × SubmitLatchState M :=
  match x with
  | .submit m =>
    if i = submitter ∧ s.outcome.isNone then (none, { s with submitted := some m })
    else (none, s)
  | .read => s.onInput submitter i .read

private def fsubmitLatchOverwritable (n : ℕ) (submitter : Fin n) (M : Type) :
    IdealFunctionality n (SubmitLatchInput M) (SubmitLatchOutput M)
      (SubmitLatchBackQ M) (SubmitLatchBackR M) where
  State := SubmitLatchState M
  init := (fsubmitLatch n submitter M).init
  onInput i x s := pure (submitLatchOverwritableOnInput submitter i x s)
  onBackdoor := (fsubmitLatch n submitter M).onBackdoor

private def submitLatchResubmitDist {n : ℕ} {M : Type} [DecidableEq M] (submitter : Fin n)
    (m₀ m₁ : M) :
    Environment n (SubmitLatchInput M) (SubmitLatchOutput M)
      (RoutedNetQ n (SubmitLatchInput M) (SubmitLatchBackQ M))
      (RoutedNetR (SubmitLatchOutput M) (SubmitLatchBackR M)) :=
  fun _ _ => do
    let _ ← queryParty submitter (.submit m₀)
    let _ ← queryParty submitter (.submit m₁)
    let _ ← queryAdv (.inr .finalize)
    let r ← queryAdv (.inr .poll)
    pure <| decide (r = .inr (.status true (some (some m₀)) false))

private theorem submitLatchResubmitDist_isQueryBounded {n : ℕ} {M : Type} [DecidableEq M]
    (submitter : Fin n) (m₀ m₁ : M) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (submitLatchResubmitDist submitter m₀ m₁ κ z) 4 := by
  dsimp only [submitLatchResubmitDist, queryParty, queryAdv]
  exact ((OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono (by decide)

private theorem eval_exec_resubmitDist_pure {n : ℕ} {M : Type} [DecidableEq M]
    (F : IdealFunctionality n (SubmitLatchInput M) (SubmitLatchOutput M)
      (SubmitLatchBackQ M) (SubmitLatchBackR M))
    (submitter : Fin n) (m₀ m₁ : M) (C : Finset (Fin n)) (κ : ℕ) (z : List Bool)
    (s₀ : F.State)
    (onIn : Fin n → SubmitLatchInput M → F.State → Option (SubmitLatchOutput M) × F.State)
    (onBack : SubmitLatchBackQ M → F.State → SubmitLatchBackR M × F.State)
    (hInit : F.init κ C = pure s₀)
    (hIn : ∀ i x s, (F.onInput i x).run s = pure (onIn i x s))
    (hBack : ∀ q s, (F.onBackdoor q).run s = pure (onBack q s)) :
    (exec F.toProtocol (dummyAdversary n _ _) C
      (submitLatchResubmitDist submitter m₀ m₁) κ z).eval =
      let s₁ := if submitter ∈ C then s₀ else (onIn submitter (.submit m₀) s₀).2
      let s₂ := if submitter ∈ C then s₁ else (onIn submitter (.submit m₁) s₁).2
      let s₃ := (onBack .finalize s₂).2
      PMF.pure (decide ((onBack .poll s₃).1 = .status true (some (some m₀)) false)) := by
  rw [exec_dummyAdversary, Machine.eval_run_of_init_pure _ _
    (ProbComp.eval_pure s₀ ▸ congrArg ProbComp.eval hInit)]
  dsimp only [submitLatchResubmitDist]
  rw [closeEval_corruptRouter_queryParty_pure F κ C hIn,
    closeEval_corruptRouter_queryParty_pure F κ C hIn,
    closeEval_corruptRouter_queryAdv_inr_pure F κ C hIn hBack,
    closeEval_corruptRouter_queryAdv_inr_pure F κ C hIn hBack]
  uc_norm
  by_cases hs : submitter ∈ C <;> simp [hs]

private theorem eval_exec_fsubmitLatch_resubmitDist {n : ℕ} {M : Type} [DecidableEq M]
    (submitter : Fin n) (m₀ m₁ : M) (C : Finset (Fin n)) (κ : ℕ) (z : List Bool) :
    (exec (fsubmitLatch n submitter M).toProtocol (dummyAdversary n _ _) C
      (submitLatchResubmitDist submitter m₀ m₁) κ z).eval =
      PMF.pure (decide (submitter ∉ C)) := by
  rw [eval_exec_resubmitDist_pure (fsubmitLatch n submitter M) submitter m₀ m₁ C κ z
    { submitterCorrupt := decide (submitter ∈ C) }
    (fun i x s => s.onInput submitter i x) (fun q s => s.onBackdoor q)
    rfl (fun _ _ _ => rfl) (fun _ _ => rfl)]
  by_cases hs : submitter ∈ C <;>
    simp [SubmitLatchState.onInput, SubmitLatchState.onBackdoor, hs]

private theorem eval_exec_fsubmitLatchOverwritable_resubmitDist {n : ℕ} {M : Type} [DecidableEq M]
    (submitter : Fin n) (m₀ m₁ : M) (C : Finset (Fin n)) (κ : ℕ) (z : List Bool) :
    (exec (fsubmitLatchOverwritable n submitter M).toProtocol (dummyAdversary n _ _) C
      (submitLatchResubmitDist submitter m₀ m₁) κ z).eval =
      PMF.pure (decide (submitter ∉ C) && decide (m₁ = m₀)) := by
  rw [eval_exec_resubmitDist_pure (fsubmitLatchOverwritable n submitter M) submitter m₀ m₁ C κ z
    { submitterCorrupt := decide (submitter ∈ C) }
    (submitLatchOverwritableOnInput submitter) (fun q s => s.onBackdoor q)
    rfl (fun _ _ _ => rfl) (fun _ _ => rfl)]
  by_cases hs : submitter ∈ C <;>
    simp [submitLatchOverwritableOnInput, SubmitLatchState.onBackdoor, hs]

private theorem advantage_fsubmitLatch_vs_overwritable_eq_one {n : ℕ} {M : Type} [DecidableEq M]
    (submitter : Fin n) {C : Finset (Fin n)} (hs : submitter ∉ C) {m₀ m₁ : M} (hne : m₀ ≠ m₁)
    (κ : ℕ) (z : List Bool) :
    advantage (fsubmitLatch n submitter M).toProtocol
      (fsubmitLatchOverwritable n submitter M).toProtocol
      (dummyAdversary n _ _) (dummyAdversary n _ _) C
      (submitLatchResubmitDist submitter m₀ m₁) κ z = 1 := by
  rw [advantage, eval_exec_fsubmitLatch_resubmitDist,
    eval_exec_fsubmitLatchOverwritable_resubmitDist]
  simp only [hs, not_false_eq_true, decide_true, Bool.true_and, hne.symm, decide_false]
  exact Game.advantage_pure_of_ne (by decide)

private def fsubmitLatchEarlyRelease (n : ℕ) (submitter : Fin n) (M : Type) :
    IdealFunctionality n (SubmitLatchInput M) (SubmitLatchOutput M)
      (SubmitLatchBackQ M) (SubmitLatchBackR M) where
  State := SubmitLatchState M
  init := (fsubmitLatch n submitter M).init
  onInput := (fsubmitLatch n submitter M).onInput
  onBackdoor q s := pure <| match q with
    | .release => (.ack, { s with released := true })
    | q => s.onBackdoor q

private def submitLatchEarlyReleaseDist (n : ℕ) (M : Type) [DecidableEq M] :
    Environment n (SubmitLatchInput M) (SubmitLatchOutput M)
      (RoutedNetQ n (SubmitLatchInput M) (SubmitLatchBackQ M))
      (RoutedNetR (SubmitLatchOutput M) (SubmitLatchBackR M)) :=
  fun _ _ => do
    let _ ← queryAdv (.inr .release)
    let r ← queryAdv (.inr .poll)
    pure <| decide (r = .inr (.status false none true))

private theorem submitLatchEarlyReleaseDist_isQueryBounded (n : ℕ) (M : Type) [DecidableEq M]
    (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (submitLatchEarlyReleaseDist n M κ z) 2 := by
  dsimp only [submitLatchEarlyReleaseDist, queryAdv]
  exact ((OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by decide)

private theorem eval_exec_earlyReleaseDist_pure {n : ℕ} {M : Type} [DecidableEq M]
    (F : IdealFunctionality n (SubmitLatchInput M) (SubmitLatchOutput M)
      (SubmitLatchBackQ M) (SubmitLatchBackR M))
    (C : Finset (Fin n)) (κ : ℕ) (z : List Bool) (s₀ : F.State)
    (onIn : Fin n → SubmitLatchInput M → F.State → Option (SubmitLatchOutput M) × F.State)
    (onBack : SubmitLatchBackQ M → F.State → SubmitLatchBackR M × F.State)
    (hInit : F.init κ C = pure s₀)
    (hIn : ∀ i x s, (F.onInput i x).run s = pure (onIn i x s))
    (hBack : ∀ q s, (F.onBackdoor q).run s = pure (onBack q s)) :
    (exec F.toProtocol (dummyAdversary n _ _) C
      (submitLatchEarlyReleaseDist n M) κ z).eval =
      PMF.pure (decide ((onBack .poll (onBack .release s₀).2).1 = .status false none true)) := by
  rw [exec_dummyAdversary, Machine.eval_run_of_init_pure _ _
    (ProbComp.eval_pure s₀ ▸ congrArg ProbComp.eval hInit)]
  dsimp only [submitLatchEarlyReleaseDist]
  rw [closeEval_corruptRouter_queryAdv_inr_pure F κ C hIn hBack,
    closeEval_corruptRouter_queryAdv_inr_pure F κ C hIn hBack]
  uc_norm
  simp

private theorem advantage_fsubmitLatch_vs_earlyRelease_eq_one {n : ℕ} {M : Type} [DecidableEq M]
    (submitter : Fin n) (C : Finset (Fin n)) (κ : ℕ) (z : List Bool) :
    advantage (fsubmitLatch n submitter M).toProtocol
      (fsubmitLatchEarlyRelease n submitter M).toProtocol
      (dummyAdversary n _ _) (dummyAdversary n _ _) C
      (submitLatchEarlyReleaseDist n M) κ z = 1 := by
  rw [advantage,
    eval_exec_earlyReleaseDist_pure (fsubmitLatch n submitter M) C κ z
      { submitterCorrupt := decide (submitter ∈ C) }
      (fun i x s => s.onInput submitter i x) (fun q s => s.onBackdoor q)
      rfl (fun _ _ _ => rfl) (fun _ _ => rfl),
    eval_exec_earlyReleaseDist_pure (fsubmitLatchEarlyRelease n submitter M) C κ z
      { submitterCorrupt := decide (submitter ∈ C) }
      (fun i x s => s.onInput submitter i x)
      (fun q s => match q with
        | .release => (.ack, { s with released := true })
        | q => s.onBackdoor q)
      rfl (fun _ _ _ => rfl) (fun _ _ => rfl)]
  simp only [SubmitLatchState.onBackdoor, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    decide_true]
  exact Game.advantage_pure_of_ne (by simp)

/-- Honest liveness: `submit true -> finalize -> release -> read` delivers `some (.latched (some
true))` to party `1` with probability `1`. -/
example (κ : ℕ) (z : List Bool) :
    let env : Environment 2 (SubmitLatchInput Bool) (SubmitLatchOutput Bool)
        (RoutedNetQ 2 (SubmitLatchInput Bool) (SubmitLatchBackQ Bool))
        (RoutedNetR (SubmitLatchOutput Bool) (SubmitLatchBackR Bool)) := fun _ _ => do
      let _ ← queryParty (0 : Fin 2) (.submit true)
      let _ ← queryAdv (.inr .finalize)
      let _ ← queryAdv (.inr .release)
      let out ← queryParty (1 : Fin 2) .read
      pure <| decide (out = some (.latched (some true)))
    (exec (fsubmitLatch 2 0 Bool).toProtocol (dummyAdversary 2 _ _) ∅ env κ z).eval =
      PMF.pure true := by
  intro env
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  dsimp only [env]
  uc_norm [corruptRouter, routeNet, IdealFunctionality.toProtocol, fsubmitLatch, queryParty,
    queryAdv, SubmitLatchState.onInput, SubmitLatchState.onBackdoor, Finset.notMem_empty,
    ↓reduceIte, StateT.run]

/-- `fsubmitLatch_rel_of_mem_support_execMachine` and `fsubmitLatch_honest_read_eq_submitted` on a
stateful non-dummy adversary (`State := ℕ`, `C = {1}`). -/
example (κ : ℕ) (prog : ProbOracleComp
      (execSpec 2 (SubmitLatchInput Bool) (SubmitLatchOutput Bool) Unit Unit) Bool) :
    let countAdv : ExecAdversary 2 (SubmitLatchInput Bool) (SubmitLatchOutput Bool)
        (SubmitLatchBackQ Bool) (SubmitLatchBackR Bool) Unit Unit := fun _ _ =>
      { State := ℕ, init := pure 0, handle := fun _ n => pure ((), n + 1) }
    ∀ {a : Bool} {st₁ : (execMachine (fsubmitLatch 2 0 Bool).toProtocol countAdv κ {1}).State},
      (a, st₁) ∈ (Machine.closeEval
        ((execMachine (fsubmitLatch 2 0 Bool).toProtocol countAdv κ {1}).runFrom prog
          ((0 : ℕ), ({ submitterCorrupt := false } : SubmitLatchState Bool)))).support →
      ∀ {v : Option Bool},
        (st₁.2.onInput (0 : Fin 2) (1 : Fin 2) .read).1 = some (.latched v) →
        st₁.2.submitterCorrupt = false ∧ st₁.2.released = true ∧
          ∃ m, st₁.2.submitted = some m ∧ v = some m := by
  intro countAdv a st₁ hx v hread
  have hs : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have hinit : ((0 : ℕ), ({ submitterCorrupt := false } : SubmitLatchState Bool)) ∈
      (execMachine (fsubmitLatch 2 0 Bool).toProtocol countAdv κ {1}).init.eval.support := by
    dsimp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      IdealFunctionality.toProtocol, fsubmitLatch, countAdv]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, decide_eq_false hs]
    exact (PMF.mem_support_pure_iff _ _).mpr rfl
  exact ⟨(fsubmitLatch_rel_of_mem_support_execMachine 0 countAdv κ {1} prog _ hx).1.honest_iff.mpr
      rfl,
    fsubmitLatch_honest_read_eq_submitted 0 countAdv κ hs prog hinit hx hread⟩

/-- Non-vacuity of all four `SubmitLatchGuardState.badTransition` clauses vs valid transitions. -/
example :
    SubmitLatchGuardState.badTransition
        ({ submitterCorrupt := false, submitted := some false } : SubmitLatchState Bool)
        { submitterCorrupt := false, submitted := some true } = true ∧
      SubmitLatchGuardState.badTransition
        ({ submitterCorrupt := true, outcome := some (some false) } : SubmitLatchState Bool)
        { submitterCorrupt := true, outcome := some (some true) } = true ∧
      SubmitLatchGuardState.badTransition
        ({ submitterCorrupt := false, submitted := some false } : SubmitLatchState Bool)
        { submitterCorrupt := false, submitted := some false, outcome := some (some true) } =
          true ∧
      SubmitLatchGuardState.badTransition
        ({ submitterCorrupt := false } : SubmitLatchState Bool)
        { submitterCorrupt := false, outcome := some none } = true ∧
      SubmitLatchGuardState.badTransition
        ({ submitterCorrupt := false } : SubmitLatchState Bool)
        { submitterCorrupt := false, released := true } = true ∧
      SubmitLatchGuardState.badTransition
        ({ submitterCorrupt := false, submitted := some false } : SubmitLatchState Bool)
        { submitterCorrupt := false, submitted := some false,
          outcome := some (some false) } = false ∧
      SubmitLatchGuardState.badTransition
        ({ submitterCorrupt := false, submitted := some false,
           outcome := some (some false) } : SubmitLatchState Bool)
        { submitterCorrupt := false, submitted := some false,
          outcome := some (some false), released := true } = false := by
  decide

/-- Soundness (`allowOverwrite = false`, `{Resource := ULift ℕ}`, stateful adversary) vs `2`-call
`Game.SuccWithin.not_of_lt` refutation (`allowOverwrite = true`, `C = {1}`). -/
example :
    let countAdv : ExecAdversary 2 (SubmitLatchInput Bool) (SubmitLatchOutput Bool)
        (SubmitLatchBackQ Bool) (SubmitLatchBackR Bool) Unit Unit := fun _ _ =>
      { State := ℕ, init := pure 0, handle := fun _ n => pure ((), n + 1) }
    Game.SuccWithin (submitLatchSoundnessGame 2 0 Bool false countAdv)
        (fun κ (r : ULift ℕ) test => ucWithinCalls κ r.down test) (fun _ _ => 0) ∧
      ¬ Game.SuccWithin (submitLatchSoundnessGame 2 0 Bool true countAdv)
        ucWithinCalls (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro countAdv
  refine ⟨succWithin_submitLatchSoundnessGame (Resource := ULift ℕ) 2 0 Bool countAdv _, ?_⟩
  exact Game.SuccWithin.not_of_lt 0 2 ⟨{1}, submitLatchOverwriteEnv 0 false true, []⟩
    (submitLatchOverwriteEnv_isQueryBounded 0 false true 0 [])
    (lt_of_lt_of_eq (by norm_num)
      (succProbability_submitLatchOverwrite_eq_one 0 countAdv (by decide) (by decide) 0 []).symm)

/-- Pre-finalization non-interference (`{Resource := ULift ℕ}`) vs `3`-call post-finalize
`Game.IndistinguishableWithin.not_of_lt` refutation, plus `submitter ∈ C` / `m₀ = m₁` tightness. -/
example :
    let countAdv : ExecAdversary 2 (SubmitLatchChallengeInput Bool) (SubmitLatchOutput Bool)
        (SubmitLatchBackQ Bool) (SubmitLatchBackR Bool) Unit Unit := fun _ _ =>
      { State := ℕ, init := pure 0, handle := fun _ n => pure ((), n + 1) }
    Game.IndistinguishableWithin
        (ucGame (fsubmitLatchChallenge 2 0 Bool false false).toProtocol countAdv)
        (ucGame (fsubmitLatchChallenge 2 0 Bool false true).toProtocol countAdv)
        (fun κ (r : ULift ℕ) test => ucWithinCalls κ r.down test) (fun _ _ => 0) ∧
      ¬ Game.IndistinguishableWithin
        (ucDummyGame (fsubmitLatchChallenge 2 0 Bool true false).toProtocol)
        (ucDummyGame (fsubmitLatchChallenge 2 0 Bool true true).toProtocol)
        ucWithinCalls (fun _ _ => (3 / 4 : ℝ≥0)) ∧
      advantage (fsubmitLatchChallenge 2 0 Bool true false).toProtocol
        (fsubmitLatchChallenge 2 0 Bool true true).toProtocol
        (dummyAdversary 2 _ _) (dummyAdversary 2 _ _) {0}
        (submitLatchFinalizeDist 0 false true) 0 [] = 0 ∧
      advantage (fsubmitLatchChallenge 2 0 Bool true false).toProtocol
        (fsubmitLatchChallenge 2 0 Bool true true).toProtocol
        (dummyAdversary 2 _ _) (dummyAdversary 2 _ _) ∅
        (submitLatchFinalizeDist 0 false false) 0 [] = 0 := by
  intro countAdv
  refine ⟨indistinguishableWithin_fsubmitLatchChallenge_preFinalize
      (Resource := ULift ℕ) 2 0 Bool countAdv _, ?_, ?_, ?_⟩
  · exact Game.IndistinguishableWithin.not_of_lt 0 3
      ⟨{1}, submitLatchFinalizeDist 0 false true, []⟩
      (submitLatchFinalizeDist_isQueryBounded 0 false true 0 [])
      (lt_of_lt_of_eq (by norm_num)
        (advantage_fsubmitLatchChallenge_eq_one 0 (by decide) (by decide) 0 []).symm)
  · rw [advantage, eval_exec_submitLatchFinalizeDist, eval_exec_submitLatchFinalizeDist]
    simp [Game.advantage]
  · rw [advantage, eval_exec_submitLatchFinalizeDist, eval_exec_submitLatchFinalizeDist]
    simp [Game.advantage]

/-- `4`-call `Overwritable` and `2`-call `EarlyRelease` (`C = ∅`, `C = {0}`) separations, plus
`IsBounded 0` budget composition with a stateful non-dummy adversary. -/
example (κ : ℕ) (C : Finset (Fin 2)) :
    let countAdv : ExecAdversary 2 (SubmitLatchInput Bool) (SubmitLatchOutput Bool)
        (SubmitLatchBackQ Bool) (SubmitLatchBackR Bool) Unit Unit := fun _ _ =>
      { State := ℕ, init := pure 0, handle := fun _ n => pure ((), n + 1) }
    ¬ Game.IndistinguishableWithin
        (ucDummyGame (fsubmitLatch 2 0 Bool).toProtocol)
        (ucDummyGame (fsubmitLatchOverwritable 2 0 Bool).toProtocol)
        ucWithinCalls (fun _ _ => (3 / 4 : ℝ≥0)) ∧
      ¬ Game.IndistinguishableWithin
        (ucDummyGame (fsubmitLatch 2 0 Bool).toProtocol)
        (ucDummyGame (fsubmitLatchEarlyRelease 2 0 Bool).toProtocol)
        ucWithinCalls (fun _ _ => (3 / 4 : ℝ≥0)) ∧
      ¬ Game.IndistinguishableWithin
        (ucDummyGame (fsubmitLatch 2 0 Bool).toProtocol)
        (ucDummyGame (fsubmitLatchEarlyRelease 2 0 Bool).toProtocol)
        ucWithinCalls (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      (execMachine (fsubmitLatch 2 0 Bool).toProtocol countAdv κ C).IsBounded 1 ∧
      (execMachine (fsubmitLatchGuard 2 0 Bool false).toProtocol countAdv κ C).IsBounded 1 := by
  intro countAdv
  have hAdv : (countAdv κ C).IsBounded 0 :=
    ⟨OracleComp.IsCostBounded.pure _ 0, fun _ _ => OracleComp.IsCostBounded.pure _ 0⟩
  have hLift := Machine.isBounded_liftRight
    (partySpec 2 (SubmitLatchInput Bool) (SubmitLatchOutput Bool)) hAdv
  refine ⟨?_, ?_, ?_, hLift.comp (isBounded_routeCorrupt C (fsubmitLatch_isBounded 2 0 Bool κ C)),
    hLift.comp (isBounded_routeCorrupt C (fsubmitLatchGuard_isBounded 2 0 Bool false κ C))⟩
  · exact Game.IndistinguishableWithin.not_of_lt 0 4 ⟨{1}, submitLatchResubmitDist 0 false true, []⟩
      (submitLatchResubmitDist_isQueryBounded 0 false true 0 [])
      (lt_of_lt_of_eq (by norm_num)
        (advantage_fsubmitLatch_vs_overwritable_eq_one 0 (by decide) (by decide) 0 []).symm)
  · refine Game.IndistinguishableWithin.not_of_lt 0 2
      ⟨{0}, submitLatchEarlyReleaseDist 2 Bool, []⟩
      (submitLatchEarlyReleaseDist_isQueryBounded 2 Bool 0 []) ?_
    have hEq := advantage_fsubmitLatch_vs_earlyRelease_eq_one (n := 2) (M := Bool) 0 {0} 0 []
    rw [advantage] at hEq
    dsimp only [ucDummyGame, ucGame]
    exact lt_of_lt_of_eq (by norm_num) hEq.symm
  · refine Game.IndistinguishableWithin.not_of_lt 0 2
      ⟨∅, submitLatchEarlyReleaseDist 2 Bool, []⟩
      (submitLatchEarlyReleaseDist_isQueryBounded 2 Bool 0 []) ?_
    have hEq := advantage_fsubmitLatch_vs_earlyRelease_eq_one (n := 2) (M := Bool) 0 ∅ 0 []
    rw [advantage] at hEq
    dsimp only [ucDummyGame, ucGame]
    exact lt_of_lt_of_eq (by norm_num) hEq.symm

end CslibFrontierTests.Crypto.ConcreteSubmitLatch
