/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann, Karn Seth
-/

-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Composition
import CslibFrontier.Crypto.Protocols.UC.CompositionConcrete
import CslibFrontier.Crypto.Protocols.UC.SFE
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import Mathlib.Tactic.NormNum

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

/-!
### Concrete UC composition and sharpness witnesses
-/

section ConcreteComposition

private abbrev NQ₁ := RoutedNetQ 1 Unit Unit
private abbrev NR₁ := RoutedNetR Bool Unit
private abbrev NQ₂ := RoutedNetQ 1 Unit (Unit ⊕ NQ₁)
private abbrev NR₂ := RoutedNetR Bool (Unit ⊕ NR₁)

private theorem dummy₁_isBounded (κ : ℕ) (C : Finset (Fin 1)) :
    (dummyAdversary 1 NQ₁ NR₁ κ C).IsBounded 1 :=
  Machine.isBounded_id _

private theorem dummy₂_isBounded (κ : ℕ) (C : Finset (Fin 1)) :
    (dummyAdversary 1 NQ₂ NR₂ κ C).IsBounded 1 :=
  Machine.isBounded_id _

/-- At `k = 2` and `L = 5`, `compose_indistinguishableWithin` certifies a simulator of call
budget `ucCompSimBound (1 + 1) 1 = 5` and, for one outer call, the error
`ucAbsorbBound (ucAbsorbBound 1 1) 2 / 2 ^ 5 = 23 / 32 < 1`. The exact advantage against that
simulator is `1 - (1 - 1 / 32) ^ 2 = 63 / 1024`, above the single-call subroutine error `1 / 32`
and below the certified bound. -/
example (κ : ℕ) :
    let S := compSim (hybridSim (dummyAdversary 1 NQ₁ NR₁)) (dummyAdversary 1 NQ₂ NR₂)
    let adv := Game.advantage
      (ucDummyGame (compose (orRepeatHybrid 2) (bernStepProto 5)) ⟨∅, askOnceEnv, []⟩ κ)
      (ucGame (compose (orRepeatHybrid 2) falseStepProto) S ⟨∅, askOnceEnv, []⟩ κ)
    (S κ ∅).IsBounded 5 ∧ adv ≤ (23 : ℝ≥0) / 32 ∧ (23 : ℝ≥0) / 32 < 1 ∧
      adv = (63 : ℝ≥0) / 1024 ∧ (1 : ℝ≥0) / 32 < adv := by
  intro S adv
  have hSub : Game.IndistinguishableWithin (ucDummyGame (bernStepProto 5))
      (ucGame falseStepProto (dummyAdversary 1 NQ₁ NR₁)) ucWithinCalls
      (fun _ qZ => (qZ : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ 5)) :=
    bernStepProto_dummy_indistinguishableWithin 5
  have hComp := compose_indistinguishableWithin (orRepeatHybrid_isBounded 2) dummy₁_isBounded
    hSub (dummyAdversary 1 NQ₂ NR₂) dummy₂_isBounded
  have hexact : adv = (63 : ℝ≥0) / 1024 := by
    rw [show adv = _ from advantage_compose_bernStep_eq 2 5 S κ, ← NNReal.coe_inj,
      NNReal.coe_sub (pow_le_one₀ zero_le tsub_le_self), NNReal.coe_pow,
      NNReal.coe_sub (div_le_self zero_le_one (one_le_pow₀ one_le_two))]
    norm_num
  have hbound : adv ≤ (23 : ℝ≥0) / 32 := by
    have h := hComp.2 κ 1 ⟨∅, askOnceEnv, []⟩ (askOnceEnv_withinCalls κ)
    rw [← ucDummyGame] at h
    dsimp only [adv, S, NQ₁, NR₁, NQ₂, NR₂] at h ⊢
    exact h.trans_eq (by norm_num [ucAbsorbBound])
  exact ⟨hComp.1 κ ∅, hbound, by norm_num, hexact, by
    rw [hexact]
    norm_num⟩

/-- The transfers for an arbitrary admission predicate, with a resource `Bool × ℕ` that is not a
call count and an admission that requires an empty corruption set in addition to a call budget.
The corruption condition passes through both absorbed tests unchanged, and the call budget
through `ucWithinCalls_ucAbsorbTest` and `ucWithinCalls_ucAbsorbHybridTest`. -/
example :
    Game.IndistinguishableWithin
      (ucGame (compose (orRepeatHybrid 2) (bernStepProto 5)) (dummyAdversary 1 NQ₂ NR₂))
      (ucGame (compose (orRepeatHybrid 2) falseStepProto)
        (compSim (hybridSim (dummyAdversary 1 NQ₁ NR₁)) (dummyAdversary 1 NQ₂ NR₂)))
      (fun κ (r : Bool × ℕ) test => test.corrupted = ∅ ∧ ucWithinCalls κ r.2 test)
      (fun _ r => ((ucAbsorbBound (ucAbsorbBound r.2 1) 2 : ℕ) : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ 5)) := by
  have hSub : Game.IndistinguishableWithin (ucDummyGame (bernStepProto 5))
      (ucGame falseStepProto (dummyAdversary 1 NQ₁ NR₁))
      (fun κ (q : ℕ) test => test.corrupted = ∅ ∧ ucWithinCalls κ q test)
      (fun _ qZ => (qZ : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ 5)) :=
    fun κ q test h => bernStepProto_dummy_indistinguishableWithin 5 κ q test h.2
  have htr : ∀ κ (r : Bool × ℕ) (test : UCTest 1 Unit Bool NQ₂ NR₂),
      (test.corrupted = ∅ ∧ ucWithinCalls κ r.2 test) →
      ((ucAbsorbHybridTest (orRepeatHybrid 2)
          (ucAbsorbTest (dummyAdversary 1 NQ₂ NR₂) test)).corrupted = ∅ ∧
        ucWithinCalls κ (ucAbsorbBound (ucAbsorbBound r.2 1) 2)
          (ucAbsorbHybridTest (orRepeatHybrid 2)
            (ucAbsorbTest (dummyAdversary 1 NQ₂ NR₂) test))) := by
    intro κ r test h
    refine ⟨h.1, ?_⟩
    have h1 := ucWithinCalls_ucAbsorbTest (A := dummyAdversary 1 NQ₂ NR₂) (test := test)
        (dummy₂_isBounded κ _) h.2
    exact ucWithinCalls_ucAbsorbHybridTest (ρ := orRepeatHybrid 2)
      (orRepeatHybrid_isBounded 2 κ _) h1
  exact compose_indistinguishableWithin_of_transfer (ρ := orRepeatHybrid 2)
    (WithinOut := fun κ (r : Bool × ℕ) test => test.corrupted = ∅ ∧ ucWithinCalls κ r.2 test)
    (WithinSub := fun κ (q : ℕ) test => test.corrupted = ∅ ∧ ucWithinCalls κ q test)
    (mapRes := fun _ r => ucAbsorbBound (ucAbsorbBound r.2 1) 2)
    (ε := fun _ qZ => (qZ : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ 5))
    (dummyAdversary 1 NQ₂ NR₂) htr hSub

/-- A two-hop chain through three distinct protocols: `bernStepProto 5` to `bernStepProto 6`
(error `qZ / 32 + qZ / 64`, through `falseStepProto`) and `bernStepProto 6` to `falseStepProto`
(error `qZ / 64`). Chaining `compSim_indistinguishableWithin` with
`Game.IndistinguishableWithin.trans` for the dummy adversary gives a simulator of call budget
`ucCompSimBound 1 (ucCompSimBound 1 1) = 7`. For one call the first error is charged at
`ucAbsorbBound 1 1 = 5` calls and the second at the intermediate simulator's
`ucAbsorbBound 1 3 = 9` calls, for a total of `5 / 32 + 5 / 64 + 9 / 64 = 3 / 8 < 1`. -/
example (κ : ℕ) :
    let S := compSim (dummyAdversary 1 NQ₁ NR₁)
      (compSim (dummyAdversary 1 NQ₁ NR₁) (dummyAdversary 1 NQ₁ NR₁))
    (S κ ∅).IsBounded 7 ∧
      Game.advantage
        (ucGame (bernStepProto 5) (dummyAdversary 1 NQ₁ NR₁) ⟨∅, askOnceEnv, []⟩ κ)
        (ucGame falseStepProto S ⟨∅, askOnceEnv, []⟩ κ) ≤ (3 : ℝ≥0) / 8 := by
  intro S
  have h₁₂ : Game.IndistinguishableWithin (ucDummyGame (bernStepProto 5))
      (ucGame (bernStepProto 6) (dummyAdversary 1 NQ₁ NR₁)) ucWithinCalls
      (fun _ qZ => (qZ : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ 5) + (qZ : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ 6)) :=
    (bernStepProto_dummy_indistinguishableWithin 5).trans
      (bernStepProto_dummy_indistinguishableWithin 6).symm
  have ⟨hB₁, hG₁⟩ := compSim_indistinguishableWithin dummy₁_isBounded h₁₂
    (dummyAdversary 1 NQ₁ NR₁) dummy₁_isBounded
  have ⟨hB₂, hG₂⟩ := compSim_indistinguishableWithin dummy₁_isBounded
    (bernStepProto_dummy_indistinguishableWithin 6) _ hB₁
  refine ⟨hB₂ κ ∅, ?_⟩
  exact ((hG₁.trans hG₂) κ 1 ⟨∅, askOnceEnv, []⟩ (askOnceEnv_withinCalls κ)).trans_eq
    (by norm_num [ucAbsorbBound, ucCompSimBound])

/-- At `k = 2` and `L = 1` the exact advantage of one outer call is
`1 - (1 - 1 / 2) ^ 2 = 3 / 4` against every simulator `S`: strictly above the single-call
subroutine error `1 / 2`, so the factor `1` fails, and strictly below the union bound
`2 * (1 / 2) = 1`. By `not_compose_factor_lt`, no composition bound with factor `3 / 2` in place
of `2` holds for all coin parameters `L`, whatever simulators are used. -/
example (S : ExecAdversary 1 Unit Bool (Unit ⊕ NQ₁) (Unit ⊕ NR₁) NQ₂ NR₂) (κ : ℕ) :
    let adv := Game.advantage
      (ucDummyGame (compose (orRepeatHybrid 2) (bernStepProto 1)) ⟨∅, askOnceEnv, []⟩ κ)
      (ucGame (compose (orRepeatHybrid 2) falseStepProto) S ⟨∅, askOnceEnv, []⟩ κ)
    adv = (3 : ℝ≥0) / 4 ∧ (1 : ℝ≥0) / 2 ^ 1 < adv ∧ adv < 2 * ((1 : ℝ≥0) / 2 ^ 1) ∧
      ¬ ∀ L : ℕ, ∃ S' : ExecAdversary 1 Unit Bool (Unit ⊕ NQ₁) (Unit ⊕ NR₁) NQ₂ NR₂,
        Game.IndistinguishableWithin
          (ucDummyGame (compose (orRepeatHybrid 2) (bernStepProto L)))
          (ucGame (compose (orRepeatHybrid 2) falseStepProto) S') ucWithinCalls
          (fun _ qZ => (qZ : ℝ≥0) * ((3 / 2 : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ L))) := by
  intro adv
  have hexact : adv = (3 : ℝ≥0) / 4 := by
    rw [show adv = _ from advantage_compose_bernStep_eq 2 1 S κ, ← NNReal.coe_inj,
      NNReal.coe_sub (pow_le_one₀ zero_le tsub_le_self), NNReal.coe_pow,
      NNReal.coe_sub (div_le_self zero_le_one (one_le_pow₀ one_le_two))]
    norm_num
  refine ⟨hexact, by
      rw [hexact]
      norm_num,
    by
      rw [hexact]
      norm_num,
    fun hall => ?_⟩
  obtain ⟨L, -, hno⟩ := not_compose_factor_lt 2 (c := 3 / 2) (by norm_num)
  obtain ⟨S', hS'⟩ := hall L
  exact hno S' _ (by simp) hS'

/-- `thresholdProto 2` has error `0` against `falseCountProto` for one call
(`if qZ < 2 then 0 else 1` at `qZ = 1`). Composed with `orRepeatHybrid 2`, that error function
used without absorbing the hybrid fails for every simulator `S`. By contrast, for
`thresholdProto 8` (above the absorbed budget `ucAbsorbBound 1 2 = 7`),
`compose_dummy_indistinguishableWithin` certifies error `0 < 1` at one outer call. -/
example (S : ExecAdversary 1 Unit Bool (Unit ⊕ NQ₁) (Unit ⊕ NR₁) NQ₂ NR₂) :
    (¬ Game.IndistinguishableWithin
        (ucDummyGame (compose (orRepeatHybrid 2) (thresholdProto 2)))
        (ucGame (compose (orRepeatHybrid 2) falseCountProto) S)
        ucWithinCalls (fun _ qZ => if qZ < 2 then 0 else 1)) ∧
      ((if ucAbsorbBound 1 2 < 8 then (0 : ℝ≥0) else 1) < 1 ∧
        Game.IndistinguishableWithin
          (ucDummyGame (compose (orRepeatHybrid 2) (thresholdProto 8)))
          (ucGame (compose (orRepeatHybrid 2) falseCountProto)
            (hybridSim (dummyAdversary 1 NQ₁ NR₁)))
          ucWithinCalls (fun _ qZ => if ucAbsorbBound qZ 2 < 8 then 0 else 1)) :=
  ⟨not_compose_threshold_of_budget_lt (qSub := fun qZ _ => qZ) (by decide) S,
    ⟨by norm_num [ucAbsorbBound],
      compose_dummy_indistinguishableWithin (orRepeatHybrid_isBounded 2)
        (thresholdProto_dummy_indistinguishableWithin 8)⟩⟩

end ConcreteComposition

end CslibFrontierTests.Crypto.UCComposition
