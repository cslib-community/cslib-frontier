/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann, Karn Seth
-/

-- upstream: local-only (tests)

import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Composition
import CslibFrontier.Crypto.Protocols.UC.Functionality.FirstWriteTableConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Protocols.UC.SFE
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm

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
## Concrete UC First-Write-Wins Table Non-Vacuity & Sharpness Checks

Consolidated `private` fixtures and anonymous checks for
`CslibFrontier/Crypto/Protocols/UC/Functionality/FirstWriteTableConcrete.lean`:
commutativity/length bounds, fault/masking clauses, `corruptRouter` table-length tightness
(`1 ≤ 2` vs `2 ≤ 2`) and mixed routing, `fwtBind` `< 1` break, masked/unmasked key isolation,
and sharp `q ≤ 1` vs `q = 2` mode separation.
-/

namespace CslibFrontierTests.Crypto.ConcreteFirstWriteTable

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped NNReal

private def fwtOverwriteBindAttack (n : ℕ) (k v₀ v₁ : List Bool) :
    Environment n FwtQuery FwtReply (RoutedNetQ n FwtQuery FwtQuery)
      (RoutedNetR FwtReply FwtReply) :=
  fun _ _ => do
    let _ ← queryAdv (.inr (.write k v₀))
    let _ ← queryAdv (.inr (.write k v₁))
    pure true

private theorem fwtOverwriteBindAttack_isQueryBounded (n : ℕ) (k v₀ v₁ : List Bool) (κ : ℕ)
    (aux : List Bool) :
    (fwtOverwriteBindAttack n k v₀ v₁ κ aux).IsQueryBounded 2 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

private theorem succProbability_fwtOverwriteBindAttack_eq_one (n : ℕ) (C : Finset (Fin n))
    {k v₀ v₁ : List Bool} (hne : v₀ ≠ v₁) (z : List Bool) (κ : ℕ) :
    Game.succProbability (fwtBindGame n true C (dummyAdversary n _ _) z
      (fwtOverwriteBindAttack n k v₀ v₁) κ) = 1 := by
  let M := execMachine (fwtBind n true).toProtocol (dummyAdversary n _ _) κ C
  let s₀ : M.State := (PUnit.unit, {})
  let s₁ : M.State := (PUnit.unit, (FwtBindState.step true (.write k v₀) {}).2)
  let s₂ : M.State := (PUnit.unit, (FwtBindState.step true (.write k v₁) s₁.2).2)
  have hinit : M.init = pure s₀ := by
    simp [M, s₀, execMachine, Machine.comp, liftAdversary, Machine.liftRight, dummyAdversary,
      Machine.id, corruptRouter, fwtBind, IdealFunctionality.toProtocol]
  have hstep (q : FwtQuery) (s : FwtBindState) :
      (Machine.closeProgram ((M.handle (.inr (.inr q))).run (PUnit.unit, s))).eval =
        PMF.pure (.inr (FwtBindState.step true q s).1,
          (PUnit.unit, (FwtBindState.step true q s).2)) := by
    uc_norm [M, execMachine, Machine.comp, liftAdversary, Machine.liftRight, dummyAdversary,
      Machine.id, corruptRouter, routeNet, fwtBind, IdealFunctionality.toProtocol, StateT.lift,
      StateT.run, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure]
  have hstep0 : (Machine.closeProgram ((M.handle (.inr (.inr (.write k v₀)))).run s₀)).eval =
      PMF.pure (.inr (FwtBindState.step true (.write k v₀) {}).1, s₁) := hstep (.write k v₀) {}
  have hstep1 : (Machine.closeProgram ((M.handle (.inr (.inr (.write k v₁)))).run s₁)).eval =
      PMF.pure (.inr (FwtBindState.step true (.write k v₁) s₁.2).1, s₂) :=
    hstep (.write k v₁) s₁.2
  have hgame : fwtBindGame n true C (dummyAdversary n _ _) z
      (fwtOverwriteBindAttack n k v₀ v₁) κ = PMF.pure true := by
    change ProbComp.eval (do
      let st₀ ← M.init
      let (_, _, sP) ← Machine.closeProgram
        (M.runFrom (fwtOverwriteBindAttack n k v₀ v₁ κ z) st₀)
      pure sP.bad) = PMF.pure true
    uc_norm [hinit, fwtOverwriteBindAttack, queryAdv]
    rw [hstep0, PMF.pure_bind]
    dsimp only
    rw [hstep1, PMF.pure_bind]
    simp [s₁, s₂, FwtBindState.step, insertTableIfAbsent, Ne.symm hne]
  simp [hgame, Game.succProbability]

private def fwtReadKeyAttack (n : ℕ) (kStar v₁ : List Bool) :
    Environment n FwtQuery FwtReply (RoutedNetQ n FwtQuery FwtQuery)
      (RoutedNetR FwtReply FwtReply) :=
  fun _ _ => do
    let r ← queryAdv (.inr (.read kStar))
    pure (decide (r = .inr (.value (some v₁))))

private theorem fwtReadKeyAttack_isQueryBounded (n : ℕ) (kStar v₁ : List Bool) (κ : ℕ)
    (z : List Bool) :
    (fwtReadKeyAttack n kStar v₁ κ z).IsQueryBounded 1 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

private theorem advantage_fwtReadKeyAttack_eq_one (n : ℕ) (C : Finset (Fin n))
    {kStar v₀ v₁ : List Bool} (hne : v₀ ≠ v₁) (z : List Bool) (κ : ℕ) :
    Game.advantage
      (fwtKeyIsoGame false kStar v₀ v₁ false C (dummyAdversary n _ _) z
        (fwtReadKeyAttack n kStar v₁) κ)
      (fwtKeyIsoGame false kStar v₀ v₁ true C (dummyAdversary n _ _) z
        (fwtReadKeyAttack n kStar v₁) κ) = 1 := by
  have heval : ∀ b : Bool,
      fwtKeyIsoGame false kStar v₀ v₁ b C (dummyAdversary n _ _) z
        (fwtReadKeyAttack n kStar v₁) κ = PMF.pure b := by
    intro b
    rw [fwtKeyIsoGame, exec_dummyAdversary, Machine.eval_run_of_init_pure _ _ rfl]
    uc_norm [fwtReadKeyAttack, queryAdv, corruptRouter, routeNet, IdealFunctionality.toProtocol,
      fwtPreloaded, StateT.run, FwtState.step]
    cases b <;> simp [hne]
  rw [heval false, heval true]
  exact Game.advantage_pure_of_ne Bool.false_ne_true

private def fwtOverwriteDistinguishAttack (n : ℕ) (k v₀ v₁ : List Bool) :
    Environment n FwtQuery FwtReply (RoutedNetQ n FwtQuery FwtQuery)
      (RoutedNetR FwtReply FwtReply) :=
  fun _ _ => do
    let _ ← queryAdv (.inr (.write k v₀))
    let r ← queryAdv (.inr (.write k v₁))
    pure (decide (r = .inr (.wrote true)))

private theorem fwtOverwriteDistinguishAttack_isQueryBounded (n : ℕ) (k v₀ v₁ : List Bool) (κ : ℕ)
    (z : List Bool) :
    (fwtOverwriteDistinguishAttack n k v₀ v₁ κ z).IsQueryBounded 2 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

private theorem advantage_fwtOverwriteDistinguishAttack_eq_one (n : ℕ) (C : Finset (Fin n))
    (k v₀ v₁ z : List Bool) (κ : ℕ) :
    Game.advantage
      (fwtModeGame n false C (dummyAdversary n _ _) z
        (fwtOverwriteDistinguishAttack n k v₀ v₁) κ)
      (fwtModeGame n true C (dummyAdversary n _ _) z
        (fwtOverwriteDistinguishAttack n k v₀ v₁) κ) = 1 := by
  have heval : ∀ b : Bool,
      fwtModeGame n b C (dummyAdversary n _ _) z
        (fwtOverwriteDistinguishAttack n k v₀ v₁) κ = PMF.pure b := by
    intro b
    rw [fwtModeGame, exec_dummyAdversary, Machine.eval_run_of_init_pure _ _ rfl]
    uc_norm [fwtOverwriteDistinguishAttack, queryAdv, corruptRouter, routeNet,
      IdealFunctionality.toProtocol, fwt, StateT.run, FwtState.step, insertTableIfAbsent]
    cases b <;> simp
  rw [heval false, heval true]
  exact Game.advantage_pure_of_ne Bool.false_ne_true

-- 1. `insertTableIfAbsent` commutativity and length bound
example :
    let t₁ := insertTableIfAbsent (insertTableIfAbsent [] [false] [true]) [true] [false]
    let t₂ := insertTableIfAbsent (insertTableIfAbsent [] [true] [false]) [false] [true]
    t₁.lookup [false] = t₂.lookup [false] ∧
    (insertTableIfAbsent t₁ [false] []).lookup [true] = some [false] ∧
    t₁.length ≤ 2 := by
  have hne : ([false] : List Bool) ≠ [true] := by decide
  refine ⟨lookup_insertTableIfAbsent_comm_of_ne [] hne [true] [false] [false], ?_, ?_⟩
  · rw [lookup_insertTableIfAbsent_ne _ hne.symm, lookup_insertTableIfAbsent]
    decide
  · exact Nat.le_trans (length_insertTableIfAbsent_le _ _ _)
      (Nat.succ_le_succ (length_insertTableIfAbsent_le _ _ _))

-- 2. Fault clauses, masking, `corruptRouter` tightness, and mixed routing
example :
    (let p₁ := FwtBindState.step true (.write [false] [true]) {}
     let p₂ := FwtBindState.step true (.write [false] [false]) p₁.2
     p₁.2.bad = false ∧ p₂.1 = .wrote true ∧ p₂.2.bad = true) ∧
    (let sTampered : FwtBindState :=
       { table := [([false], [false])], snapshot := [([false], [true])], bad := false }
     let p := FwtBindState.step false (.read [false]) sTampered
     p.1 = .value (some [false]) ∧ p.2.bad = true) ∧
    (let s₀ : FwtState := { table := [([false], [true]), ([true], [false])] }
     (FwtState.maskedStep [false] (.read [false]) s₀).1 = .value none ∧
     (FwtState.maskedStep [false] (.read [true]) s₀).1 = .value (some [false]) ∧
     (FwtState.maskedStep [false] (.write [false] [false]) s₀).1 = .wrote false) := by
  simp [FwtBindState.step, FwtState.maskedStep, FwtState.step, insertTableIfAbsent, List.lookup]

example :
    let runFwt (b : Bool) :=
      Machine.closeEval
        ((corruptRouter ({0} : Finset (Fin 2)) ((fwt 2 b).toProtocol 0 {0})).runFrom
          (fwtOverwriteDistinguishAttack 2 [false] [true] [false] 0 []) {})
    ∃ sFalse sTrue : FwtState,
      (false, sFalse) ∈ (runFwt false).support ∧ sFalse.table.length = 1 ∧
      sFalse.table.length ≤ 2 ∧
      (true, sTrue) ∈ (runFwt true).support ∧ sTrue.table.length = 2 ∧
      sTrue.table.length ≤ 2 := by
  intro runFwt
  have heval (b : Bool) : runFwt b = PMF.pure (b,
      (FwtState.step b (.write [false] [false])
        (FwtState.step b (.write [false] [true]) {}).2).2) := by
    uc_norm [runFwt, fwtOverwriteDistinguishAttack, queryAdv, corruptRouter, routeNet,
      IdealFunctionality.toProtocol, fwt, StateT.run, FwtState.step, insertTableIfAbsent]
    cases b <;> simp
  have hmemF : (false, { table := [([false], [true])] }) ∈ (runFwt false).support :=
    (heval false ▸ (PMF.mem_support_pure_iff _ _).mpr rfl)
  have hmemT : (true, { table := [([false], [false]), ([false], [true])] }) ∈
      (runFwt true).support :=
    (heval true ▸ (PMF.mem_support_pure_iff _ _).mpr rfl)
  have hq := fwtOverwriteDistinguishAttack_isQueryBounded 2 [false] [true] [false] 0 []
  exact ⟨_, _, hmemF, rfl,
    fwt_table_length_le_of_isQueryBounded 2 false 0 ({0} : Finset (Fin 2)) {} hq hmemF,
    hmemT, rfl,
    fwt_table_length_le_of_isQueryBounded 2 true 0 ({0} : Finset (Fin 2)) {} hq hmemT⟩

example :
    let mixedEnv : Environment 2 FwtQuery FwtReply (RoutedNetQ 2 FwtQuery FwtQuery)
        (RoutedNetR FwtReply FwtReply) := fun _ _ => do
      let rHonest ← queryParty 1 (.write [false] [true])
      let rIgnored ← queryAdv (.inl (1, .write [false] [false]))
      let rCorrupt ← queryAdv (.inl (0, .write [false] [false]))
      let rRead ← queryParty 1 (.read [false])
      pure (decide (rHonest = some (.wrote true) ∧ rIgnored = .inl none ∧
        rCorrupt = .inl (some (.wrote false)) ∧ rRead = some (.value (some [true]))))
    (exec (fwt 2 false).toProtocol (dummyAdversary 2 _ _) ({0} : Finset (Fin 2))
      mixedEnv 0 []).eval = PMF.pure true ∧
    fwtBindGame 2 false ({0} : Finset (Fin 2)) (dummyAdversary 2 _ _) [] mixedEnv 0 =
      PMF.pure false := by
  intro mixedEnv
  refine ⟨?_, fwtBindGame_eq_pure_false 2 ({0} : Finset (Fin 2)) (dummyAdversary 2 _ _) [] _ 0⟩
  have hp {σ α : Type} {m : Type → Type} [Monad m] (x : α) (s : σ) :
      (pure x : StateT σ m α) s = pure (x, s) := rfl
  rw [exec_dummyAdversary, Machine.eval_run_of_init_pure _ _ rfl]
  uc_norm [mixedEnv, queryParty, queryAdv, corruptRouter, routeNet, IdealFunctionality.toProtocol,
    fwt, StateT.run, FwtState.step, insertTableIfAbsent,
    (by decide : (0 : Fin 2) ∈ ({0} : Finset (Fin 2))),
    (by decide : (1 : Fin 2) ∉ ({0} : Finset (Fin 2))), ite_true, ite_false, hp,
    CslibFrontierTests.Crypto.UCFunctionalities.stateT_map_apply]

-- 3. Binding immutability vs. mutable overwrite break
example {ε : ℝ≥0} (hε : ε < 1) :
    Game.SuccWithin (fwtBindGame 2 false ({0} : Finset (Fin 2)) (dummyAdversary 2 _ _) [])
      Game.WithinQueries (fun _ _ => 0) ∧
    ¬ Game.SuccWithin (fwtBindGame 2 true ({0} : Finset (Fin 2)) (dummyAdversary 2 _ _) [])
      Game.WithinQueries (fun _ _ => ε) :=
  ⟨fwtBind_succWithin 2 ({0} : Finset (Fin 2)) (dummyAdversary 2 _ _) [] _,
   Game.SuccWithin.not_of_lt 0 2 (fwtOverwriteBindAttack 2 [false] [true] [false])
     (fwtOverwriteBindAttack_isQueryBounded 2 [false] [true] [false] 0 [])
     (lt_of_lt_of_eq hε
       (succProbability_fwtOverwriteBindAttack_eq_one 2 ({0} : Finset (Fin 2))
         (by decide) [] 0).symm)⟩

-- 4. Key isolation (`masked = true`) vs. unmasked `1`-query break (`masked = false`)
example {Resource : Type*} {ε : ℝ≥0} (hε : ε < 1)
    (Within : ℕ → Resource →
      Environment 2 FwtQuery FwtReply (RoutedNetQ 2 FwtQuery FwtQuery)
        (RoutedNetR FwtReply FwtReply) → Prop)
    (r : Resource) (hw : Within 0 r (fwtReadKeyAttack 2 [false] [false])) :
    fwtKeyIsoGame true [false] [true] [false] false ({0} : Finset (Fin 2))
      (dummyAdversary 2 _ _) [] (fwtReadKeyAttack 2 [false] [false]) 0 = PMF.pure false ∧
    fwtKeyIsoGame true [false] [true] [false] true ({0} : Finset (Fin 2))
      (dummyAdversary 2 _ _) [] (fwtReadKeyAttack 2 [false] [false]) 0 = PMF.pure false ∧
    Game.IndistinguishableWithin
      (fwtKeyIsoGame true [false] [true] [false] false ({0} : Finset (Fin 2))
        (dummyAdversary 2 _ _) [])
      (fwtKeyIsoGame true [false] [true] [false] true ({0} : Finset (Fin 2))
        (dummyAdversary 2 _ _) [])
      Within (fun _ _ => 0) ∧
    ¬ Game.IndistinguishableWithin
      (fwtKeyIsoGame false [false] [true] [false] false ({0} : Finset (Fin 2))
        (dummyAdversary 2 _ _) [])
      (fwtKeyIsoGame false [false] [true] [false] true ({0} : Finset (Fin 2))
        (dummyAdversary 2 _ _) [])
      Game.WithinQueries (fun _ _ => ε) ∧
    ¬ Game.IndistinguishableWithin
      (fwtKeyIsoGame false [false] [true] [false] false ({0} : Finset (Fin 2))
        (dummyAdversary 2 _ _) [])
      (fwtKeyIsoGame false [false] [true] [false] true ({0} : Finset (Fin 2))
        (dummyAdversary 2 _ _) [])
      Within (fun _ _ => ε) := by
  have heval0 : fwtKeyIsoGame true [false] [true] [false] false ({0} : Finset (Fin 2))
      (dummyAdversary 2 _ _) [] (fwtReadKeyAttack 2 [false] [false]) 0 = PMF.pure false := by
    rw [fwtKeyIsoGame, exec_dummyAdversary, Machine.eval_run_of_init_pure _ _ rfl]
    uc_norm [fwtReadKeyAttack, queryAdv, corruptRouter, routeNet, IdealFunctionality.toProtocol,
      fwtPreloaded, StateT.run, FwtState.maskedStep]
  have hadv := lt_of_lt_of_eq hε
    (@advantage_fwtReadKeyAttack_eq_one 2 ({0} : Finset (Fin 2)) [false] [true] [false]
      (by decide) [] 0).symm
  exact ⟨heval0, (fwtKeyIsoGame_eq [false] [true] [false] ({0} : Finset (Fin 2))
      (dummyAdversary 2 _ _) [] (fwtReadKeyAttack 2 [false] [false]) 0).symm.trans heval0,
    fwtKeyIso_indistinguishableWithin [false] [true] [false] _ _ [] Within,
    Game.IndistinguishableWithin.not_of_lt 0 1 (fwtReadKeyAttack 2 [false] [false])
      (fwtReadKeyAttack_isQueryBounded 2 [false] [false] 0 []) hadv,
    Game.IndistinguishableWithin.not_of_lt 0 r (fwtReadKeyAttack 2 [false] [false]) hw hadv⟩

-- 5. Sharp `q ≤ 1` vs. `q = 2` mode threshold
example {Resource : Type*} {ε : ℝ≥0} (hε : ε < 1)
    (Within : ℕ → Resource →
      Environment 2 FwtQuery FwtReply (RoutedNetQ 2 FwtQuery FwtQuery)
        (RoutedNetR FwtReply FwtReply) → Prop)
    (r : Resource) (hw : Within 0 r (fwtOverwriteDistinguishAttack 2 [false] [true] [true])) :
    let oneWriteEnv : Environment 2 FwtQuery FwtReply (RoutedNetQ 2 FwtQuery FwtQuery)
        (RoutedNetR FwtReply FwtReply) := fun _ _ => do
      let r ← queryAdv (.inr (.write [false] [true]))
      pure (decide (r = .inr (.wrote true)))
    fwtModeGame 2 false ({0} : Finset (Fin 2)) (dummyAdversary 2 _ _) [] oneWriteEnv 0 =
      PMF.pure true ∧
    fwtModeGame 2 true ({0} : Finset (Fin 2)) (dummyAdversary 2 _ _) [] oneWriteEnv 0 =
      PMF.pure true ∧
    Game.IndistinguishableWithin
      (fwtModeGame 2 false ({0} : Finset (Fin 2)) (dummyAdversary 2 _ _) [])
      (fwtModeGame 2 true ({0} : Finset (Fin 2)) (dummyAdversary 2 _ _) [])
      (fun κ (q : ULift.{1} ℕ) Z => q.down ≤ 1 ∧ (Z κ []).IsQueryBounded q.down)
      (fun _ _ => 0) ∧
    ¬ Game.IndistinguishableWithin
      (fwtModeGame 2 false ({0} : Finset (Fin 2)) (dummyAdversary 2 _ _) [])
      (fwtModeGame 2 true ({0} : Finset (Fin 2)) (dummyAdversary 2 _ _) [])
      Within (fun _ _ => ε) := by
  intro oneWriteEnv
  have hq : (oneWriteEnv 0 []).IsQueryBounded 1 :=
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0
  have hevalF : fwtModeGame 2 false ({0} : Finset (Fin 2)) (dummyAdversary 2 _ _) [] oneWriteEnv 0 =
      PMF.pure true := by
    rw [fwtModeGame, exec_dummyAdversary, Machine.eval_run_of_init_pure _ _ rfl]
    uc_norm [oneWriteEnv, queryAdv, corruptRouter, routeNet, IdealFunctionality.toProtocol, fwt,
      StateT.run, FwtState.step]
  exact ⟨hevalF, (fwtModeGame_oneQuery_eq 2 ({0} : Finset (Fin 2)) [] oneWriteEnv 0 hq).symm.trans
    hevalF, fwtMode_oneQuery_indistinguishableWithin 2 ({0} : Finset (Fin 2)) [] _
      fun _ _ _ h => h.2.mono h.1,
    Game.IndistinguishableWithin.not_of_lt 0 r
      (fwtOverwriteDistinguishAttack 2 [false] [true] [true]) hw
      (lt_of_lt_of_eq hε
        (advantage_fwtOverwriteDistinguishAttack_eq_one 2 ({0} : Finset (Fin 2))
          [false] [true] [true] [] 0).symm)⟩

end CslibFrontierTests.Crypto.ConcreteFirstWriteTable
