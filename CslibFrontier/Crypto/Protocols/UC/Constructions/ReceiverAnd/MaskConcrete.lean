/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Constructions.ReceiverAnd.Certificates
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind

/-!
# Concrete quantitative UC bounds and boundary counterexample for receiver-output AND

Quantitative call-bounded and `Game.IndistinguishableWithin` counterparts to
`Cslib.Crypto.Protocols.UC.ReceiverAnd.realizes_receiverAnd`, `realizes_of_realizes_fot`, and
`strictSimulation`:

1. **Exact concrete UC realizations (`0` error, `1`-call simulator):**
   Establishes `emulatesDummyWithin_receiverAnd` (`EmulatesDummyWithin` at budget `1`, error `0`),
   public `realizesWithin_receiverAnd` (`RealizesWithin` with call overhead `compSimPoly 1`), and
   concrete OT composition `realizesWithin_of_realizesWithin_fot` via
   `RealizesWithin.compose_trans`.
2. **Arbitrary-resource `Game.IndistinguishableWithin` security:**
   Lifts `exec_inOT_eq` to `receiverAnd_indistinguishableWithin` (`0` error against any
   `{Resource}`, `Within`, adversary `A`, corruption set `C`, and sampler `draw`).
3. **Necessity of receiver choice masking (`inOTNoRecvMask`):**
   If receiver `1` omits the local `first.getD false && bit` mask (`inOTNoRecvMask`), a `4`-query
   deterministic environment `noRecvMaskSepEnv` at `C = {0}` (corrupted sender submitting
   `⟨true, false⟩` to `fot Bool`, honest receiver inputting `false`) achieves real acceptance `1`
   and ideal acceptance `0` against every simulator, separating `compose inOTNoRecvMask (fot Bool)`
   from `ReceiverAnd.functionality` with exact concrete advantage `1` in `4` external queries.

## Main definitions

* `Cslib.Crypto.Protocols.UC.ReceiverAnd.receiverAndRealGame`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.receiverAndIdealGame`: execution games for
  `Game.IndistinguishableWithin`.
* `Cslib.Crypto.Protocols.UC.ReceiverAnd.inOTNoRecvMask`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.noRecvMaskSepEnv`: unmasked-receiver boundary protocol
  and deterministic `4`-query distinguishing environment.

## Main results

* `Cslib.Crypto.Protocols.UC.ReceiverAnd.emulatesDummyWithin_receiverAnd`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.realizesWithin_receiverAnd`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.realizesWithin_of_realizesWithin_fot`: exact `0`-error
  concrete call-bounded UC realizations and OT composition.
* `Cslib.Crypto.Protocols.UC.ReceiverAnd.receiverAnd_indistinguishableWithin`: `0`-error
  `Game.IndistinguishableWithin` security bound.
* `Cslib.Crypto.Protocols.UC.ReceiverAnd.noRecvMaskSepEnv_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.noRecvMaskSepEnv_polyBounded`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.eval_exec_noRecvMaskSepEnv_real`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.eval_exec_noRecvMaskSepEnv_ideal`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.advantage_noRecvMask_eq_one`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.not_realizesWithin_inOTNoRecvMask`: concrete necessity of
  the receiver mask (`4`-query advantage `1`, composable directly with
  `Game.IndistinguishableWithin.not_of_lt`).

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6,
  Sections 23.5.3 (p. 1043–1044) and 23.5.7 (p. 1056).
-/

public section

namespace Cslib.Crypto.Protocols.UC.ReceiverAnd

open Cslib.Crypto Probability
open scoped NNReal

/-! ### Exact `0`-error concrete UC realizations and OT composition -/

/-- One ideal bit OT realizes `ReceiverAnd.functionality` against the dummy adversary with a
`1`-call simulator (`simulator`) and exact zero distinguishing advantage. -/
theorem emulatesDummyWithin_receiverAnd :
    EmulatesDummyWithin (compose inOT (fot Bool).toProtocol) functionality.toProtocol 1
      (fun _ _ => 0) :=
  ⟨simulator, simulator_polyBounded, fun C Z _ _ κ z => by
    rw [advantage, exec_inOT_eq]
    simp⟩

/-- Concrete `RealizesWithin` realization of `ReceiverAnd.functionality` from `inOT` and `fot Bool`
with simulator call overhead `compSimPoly 1` and exact zero distinguishing error. -/
theorem realizesWithin_receiverAnd :
    RealizesWithin (compose inOT (fot Bool).toProtocol) functionality (compSimPoly 1)
      (fun _ _ _ => 0) :=
  emulatesDummyWithin_receiverAnd.emulatesBlackBoxWithin.emulatesWithin

/-- Concrete OT composition: substituting any protocol `π` concretely realizing `fot Bool` with
overhead `g` and error `ε` yields concrete realization of `ReceiverAnd.functionality`. -/
theorem realizesWithin_of_realizesWithin_fot {NQ NR : Type}
    {π : Protocol 2 (OTInput Bool) (OTOutput Bool) NQ NR}
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (hπ : RealizesWithin π (fot Bool) g ε) :
    RealizesWithin (compose inOT π) functionality
      ((compSimPoly 1).comp (Polynomial.X + compSimPoly (g.comp (Polynomial.X + 1) + 1)))
      (fun pA pZ κ => ε 1 (absorbPoly (absorbPoly pZ pA) 1) κ) :=
  (RealizesWithin.compose_trans inOT_polyBounded hπ realizesWithin_receiverAnd).mono
    fun _ _ _ => by simp only [add_zero, le_rfl]

/-! ### Arbitrary-resource `Game.IndistinguishableWithin` bound -/

/-- Real `ReceiverAnd` execution game indexed by distinguishing environments, under adversary `A`,
corruption set `C`, and auxiliary sampler `draw`. -/
@[expose] noncomputable def receiverAndRealGame {Q R : Type}
    (A : Adversary 2 Q R NetQ NetR) (C : Finset (Fin 2)) (draw : Computational.Sampler)
    (Z : Environment 2 (SFEInput Bool) (SFEOutput Bool) Q R) (κ : ℕ) : Game :=
  Computational.sampled (exec (compose inOT (fot Bool).toProtocol) A C Z) draw κ

/-- Ideal `ReceiverAnd` execution game indexed by distinguishing environments, under simulator `S`,
corruption set `C`, and auxiliary sampler `draw`. -/
@[expose] noncomputable def receiverAndIdealGame {Q R : Type}
    (S : ExecAdversary 2 (SFEInput Bool) (SFEOutput Bool) OTBackdoor OTBackdoorReply Q R)
    (C : Finset (Fin 2)) (draw : Computational.Sampler)
    (Z : Environment 2 (SFEInput Bool) (SFEOutput Bool) Q R) (κ : ℕ) : Game :=
  Computational.sampled (exec functionality.toProtocol S C Z) draw κ

/-- Exact `0`-error `Game.IndistinguishableWithin` bound for `ReceiverAnd` against arbitrary
`{Resource}`, `Within`, adversary `A`, corruption set `C`, and sampler `draw`. -/
theorem receiverAnd_indistinguishableWithin {Resource : Type*} {Q R : Type}
    (Within : ℕ → Resource → Environment 2 (SFEInput Bool) (SFEOutput Bool) Q R → Prop)
    (A : Adversary 2 Q R NetQ NetR) (C : Finset (Fin 2)) (draw : Computational.Sampler) :
    Game.IndistinguishableWithin (receiverAndRealGame A C draw)
      (receiverAndIdealGame (compSim simulator A) C draw) Within (fun _ _ => 0) := by
  intro κ _ Z _
  have heq :
      receiverAndRealGame A C draw Z κ = receiverAndIdealGame (compSim simulator A) C draw Z κ := by
    simp only [receiverAndRealGame, receiverAndIdealGame, Computational.sampled]
    congr 1
    funext z
    rw [exec_eq_exec_dummy (compose inOT (fot Bool).toProtocol) A, exec_compSim, exec_inOT_eq]
  rw [heq, Game.advantage_self]

/-! ### Unmasked-receiver concrete counterexample (`4`-query advantage `1` at `C = {0}`) -/

/-- Counterexample hybrid protocol omitting receiver `1`'s local `first.getD false && bit` mask:
honest party `1` forwards the delivered OT bit directly. -/
@[expose] def inOTNoRecvMask :
    HybridProtocol 2 (SFEInput Bool) (SFEOutput Bool) Unit Unit (OTInput Bool) (OTOutput Bool) :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle q _ := match q with
      | .inl (0, .input a) => do
        let _ ← ProbOracleComp.query (spec := partySpec 2 (OTInput Bool) (OTOutput Bool))
          (0, .send ⟨false, a⟩)
        return (none, ())
      | .inl (1, .input b) => do
        let _ ← ProbOracleComp.query (spec := partySpec 2 (OTInput Bool) (OTOutput Bool))
          (1, .choose b)
        return (none, ())
      | .inl (1, .query) => do
        let o ← ProbOracleComp.query (spec := partySpec 2 (OTInput Bool) (OTOutput Bool))
          (1, .query)
        let answer := o.map fun
          | .delivered bit => SFEOutput.output bit
          | .aborted => .aborted
        return (answer, ())
      | .inl _ => pure (none, ())
      | .inr () => pure ((), ()) }

/-- Deterministic `4`-query distinguishing environment at `C = {0}`: corrupted sender submits
`⟨true, false⟩` to `fot Bool`, honest receiver inputs `false`, OT is delivered, and the receiver is
polled (`true` iff output is `some (.output true)`). -/
def noRecvMaskSepEnv : Environment 2 (SFEInput Bool) (SFEOutput Bool) NetQ NetR :=
  fun _ _ => do
    let _ ← ProbOracleComp.query
      (spec := execSpec 2 (SFEInput Bool) (SFEOutput Bool) NetQ NetR)
      (.inr (.inr (.inr (.inl (0, .send ⟨true, false⟩)))))
    let _ ← ProbOracleComp.query
      (spec := execSpec 2 (SFEInput Bool) (SFEOutput Bool) NetQ NetR) (.inl (1, .input false))
    let _ ← ProbOracleComp.query
      (spec := execSpec 2 (SFEInput Bool) (SFEOutput Bool) NetQ NetR)
      (.inr (.inr (.inr (.inr .deliver))))
    let out ← ProbOracleComp.query
      (spec := execSpec 2 (SFEInput Bool) (SFEOutput Bool) NetQ NetR) (.inl (1, .query))
    return decide (out = some (.output true))

/-- `noRecvMaskSepEnv` makes at most `4` oracle queries (`Polynomial.C 4`) at every parameter. -/
theorem noRecvMaskSepEnv_polyBounded :
    noRecvMaskSepEnv.PolyBounded (Polynomial.C 4) := fun _ _ => by
  rw [Polynomial.eval_C]
  exact ((OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono (by decide)

/-- `noRecvMaskSepEnv` makes at most `4` external oracle queries (`ProbOracleComp.IsQueryBounded`)
at every security parameter. -/
theorem noRecvMaskSepEnv_isQueryBounded (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (noRecvMaskSepEnv κ z) 4 :=
  OracleComp.IsCostBounded.of_le (by simpa using noRecvMaskSepEnv_polyBounded κ z) fun q => by
    cases q
    · simp
    · simp

private theorem noRecvMask_net_step (κ : ℕ) (q : RoutedNetQ 2 (OTInput Bool) OTBackdoor)
    (s : OTState Bool) {r} {s' : OTState Bool}
    (hq : ((corruptRouter ({0} : Finset (Fin 2))
      ((fot Bool).toProtocol κ {0})).handle (.inr q)).run s =
      ProbOracleComp.sample (pure (r, s'))) :
    ((corruptRouter ({0} : Finset (Fin 2))
      (compose inOTNoRecvMask (fot Bool).toProtocol κ {0})).handle
        (.inr (.inr (.inr q)))).run ((), s) =
      pure (.inr (.inr r), ((), s')) := by
  rw [corruptRouter_handle_inr_inr]
  erw [StateT.run_map]
  dsimp only [compose, hybridWrap, Machine.comp, routeNet, queryAdv, queryNet, StateT.run,
    StateT.lift]
  erw [Machine.runFrom_bind, Machine.runFrom_map, Machine.runFrom_query, hq]
  erw [ProbOracleComp.sample_pure, map_pure, pure_bind]
  rfl

private theorem noRecvMask_party1_step (κ : ℕ) (x : SFEInput Bool) (s : OTState Bool)
    {q : OTInput Bool} {f : Option (OTOutput Bool) → Option (SFEOutput Bool)}
    {r' : Option (OTOutput Bool)} {s' : OTState Bool}
    (hlocal : (inOTNoRecvMask κ {0}).handle (.inl (1, x)) () =
      (do
        let o ← ProbOracleComp.query (spec := partySpec 2 (OTInput Bool) (OTOutput Bool)) (1, q)
        return (f o, ())))
    (hfot : ((fot Bool).onInput 1 q).run s = pure (r', s')) :
    ((corruptRouter ({0} : Finset (Fin 2))
      (compose inOTNoRecvMask (fot Bool).toProtocol κ {0})).handle (.inl (1, x))).run ((), s) =
      pure (f r', ((), s')) := by
  have h1n : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [corruptRouter_handle_inl_of_notMem _ _ h1n]
  dsimp only [compose, hybridWrap, Machine.comp, StateT.run]
  rw [hlocal]
  erw [Machine.runFrom_bind, Machine.runFrom_query, corruptRouter_handle_inl_of_notMem _ _ h1n]
  dsimp only [IdealFunctionality.toProtocol, corruptRouter, StateT.run]
  have hfot' : (fot Bool).onInput 1 q s = pure (r', s') := hfot
  rw [hfot']
  simp only [PFunctor.FreeM.bind_eq_bind, pure_bind, PFunctor.FreeM.liftM_pure,
    Machine.runFrom_pure]
  rfl

/-- Against `compose inOTNoRecvMask (fot Bool).toProtocol` with the dummy adversary at `C = {0}`,
`noRecvMaskSepEnv` returns `true` with probability `1`. -/
theorem eval_exec_noRecvMaskSepEnv_real (κ : ℕ) (z : List Bool) :
    (exec (compose inOTNoRecvMask (fot Bool).toProtocol) (dummyAdversary 2 _ _) {0}
      noRecvMaskSepEnv κ z).eval = PMF.pure true := by
  rw [exec_dummyAdversary]
  let R := corruptRouter ({0} : Finset (Fin 2)) (compose inOTNoRecvMask (fot Bool).toProtocol κ {0})
  change Machine.closeEval (R.link (noRecvMaskSepEnv κ z)) = PMF.pure true
  dsimp only [Machine.link, noRecvMaskSepEnv]
  have hinit : R.init = pure (((), ({} : OTState Bool)) : R.State) := rfl
  rw [Machine.closeEval_bind, Machine.closeEval_sample, hinit]
  erw [ProbComp.eval_pure, PMF.pure_bind]
  rw [Machine.closeEval_map]
  have h1 := noRecvMask_net_step κ (.inl (0, .send ⟨true, false⟩)) ({} : OTState Bool)
    (r := .inl none) (s' := { senderMsgs := some ⟨true, false⟩ }) rfl
  have h2 := noRecvMask_party1_step κ (.input false) { senderMsgs := some ⟨true, false⟩ }
    (q := .choose false) (f := fun _ => none) (r' := none)
    (s' := { senderMsgs := some ⟨true, false⟩, receiverChoice := some false }) rfl rfl
  have h3 := noRecvMask_net_step κ (.inr .deliver)
    ({ senderMsgs := some ⟨true, false⟩, receiverChoice := some false } : OTState Bool)
    (r := .inr .ack) (s' := ⟨some ⟨true, false⟩, some false, true, false⟩) rfl
  have h4 := noRecvMask_party1_step κ .query
    (⟨some ⟨true, false⟩, some false, true, false⟩ : OTState Bool)
    (q := .query) (r' := some (.delivered true))
    (s' := ⟨some ⟨true, false⟩, some false, true, false⟩) rfl (by
      dsimp only [fot, OTState.receiverOutput, OTMessages.select, StateT.run]
      simp)
  erw [Machine.runFrom_bind, Machine.runFrom_query, h1, pure_bind,
    Machine.runFrom_bind, Machine.runFrom_query, h2, pure_bind,
    Machine.runFrom_bind, Machine.runFrom_query, h3, pure_bind,
    Machine.runFrom_bind, Machine.runFrom_query, h4, pure_bind,
    Machine.runFrom_pure, Machine.closeEval_pure]
  simp

private def receiverFalseInv (s : SFEState 2 Bool) : Prop :=
  s.inputs 1 = some false ∨ (s.inputs 1 = none ∧ s.delivered 1 = false)

private theorem receiverFalseInv_corruptRouter_step (κ : ℕ)
    (q : RoutedNetQ 2 (SFEInput Bool) OTBackdoor) {s : SFEState 2 Bool}
    {y : RoutedNetR (SFEOutput Bool) OTBackdoorReply × SFEState 2 Bool}
    (hinv : receiverFalseInv s)
    (hy : y ∈ (Machine.closeEval
      (((corruptRouter ({0} : Finset (Fin 2)) (functionality.toProtocol κ {0})).handle
        (.inr q)).run s)).support) :
    receiverFalseInv y.2 := by
  rcases q with ⟨i, x⟩ | bq
  · by_cases hi : i ∈ ({0} : Finset (Fin 2))
    · erw [closeEval_corruptRouter_inr_inl_mem ({0} : Finset (Fin 2)) _ hi] at hy
      obtain ⟨⟨r, s'⟩, hy', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
      have hi0 : i = 0 := Finset.mem_singleton.mp hi
      subst hi0
      dsimp only [IdealFunctionality.toProtocol, StateT.run] at hy'
      rw [Machine.closeEval_sample] at hy'
      cases x with
      | input a =>
        dsimp only [functionality, fsfe, SFEState.input, StateT.run] at hy'
        split_ifs at hy' <;> erw [ProbComp.eval_pure, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hy' <;> rcases hy' with ⟨_, rfl⟩
        · simp only [receiverFalseInv, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
          exact hinv
        · exact hinv
      | query =>
        dsimp only [functionality, StateT.run] at hy'
        simp only [↓reduceIte] at hy'
        erw [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hy'
        rcases hy' with ⟨_, rfl⟩
        exact hinv
    · erw [closeEval_corruptRouter_inr_inl_notMem ({0} : Finset (Fin 2)) _ hi,
        PMF.mem_support_pure_iff] at hy
      rcases hy with ⟨_, rfl⟩
      exact hinv
  · erw [closeEval_corruptRouter_inr_inr] at hy
    obtain ⟨⟨r, s'⟩, hy', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    dsimp only [IdealFunctionality.toProtocol, StateT.run] at hy'
    rw [Machine.closeEval_sample] at hy'
    cases bq with
    | query =>
      dsimp only [functionality, StateT.run] at hy'
      erw [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hy'
      rcases hy' with ⟨_, rfl⟩
      exact hinv
    | deliver =>
      dsimp only [functionality, fsfe, SFEState.backdoor, StateT.run] at hy'
      simp only [bind_pure_comp, map_pure] at hy'
      split_ifs at hy' with hdel <;>
        erw [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hy' <;>
        rcases hy' with ⟨_, rfl⟩
      · rcases hinv with h1 | ⟨h1, _⟩
        · exact Or.inl h1
        · have hall : (s.allSubmitted : Bool) = false := by
            simp only [SFEState.allSubmitted, decide_eq_false_iff_not, not_forall]
            exact ⟨1, by simp [h1]⟩
          simp [hall] at hdel
      · exact hinv
    | abort =>
      dsimp only [functionality, fsfe, SFEState.backdoor, StateT.run] at hy'
      split_ifs at hy'
      · erw [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hy'
        rcases hy' with ⟨_, rfl⟩
        exact hinv
      · simp only [bind_pure_comp, map_pure] at hy'
        erw [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hy'
        rcases hy' with ⟨_, rfl⟩
        exact hinv

private theorem receiverFalseInv_party1_false (s : SFEState 2 Bool) (hinv : receiverFalseInv s) :
    (∃ s', (functionality.onInput 1 (.input false)).run s = pure (none, s') ∧
      s'.inputs 1 = some false) ∧
    (∃ r, (functionality.onInput 1 .query).run s = pure (r, s) ∧ r ≠ some (.output true)) := by
  constructor
  · dsimp only [functionality, fsfe, SFEState.input, StateT.run]
    split_ifs
    · refine ⟨_, rfl, ?_⟩
      simp
    · refine ⟨_, rfl, ?_⟩
      rcases hinv with h1 | ⟨h1, _⟩
      · exact h1
      · simp_all
  · refine ⟨_, rfl, ?_⟩
    rcases hinv with h1 | ⟨_, h2⟩
    · simp only [SFEState.partyOutput, SFEState.eval?]
      split_ifs <;> simp [h1]
    · simp [SFEState.partyOutput, h2]

private theorem receiverFalseInv_adv_step
    (S : ExecAdversary 2 (SFEInput Bool) (SFEOutput Bool) OTBackdoor OTBackdoorReply NetQ NetR)
    (κ : ℕ) (prog : NetQ) (sS : (S κ {0}).State) (s : SFEState 2 Bool)
    {x : _ × ((S κ {0}).State × SFEState 2 Bool)}
    (hinv : receiverFalseInv s)
    (hx : x ∈ (Machine.closeEval
      (((execMachine functionality.toProtocol S κ {0}).handle (.inr prog)).run
        (sS, s))).support) :
    receiverFalseInv x.2.2 := by
  erw [execMachine_handle_inr, StateT.run, Machine.closeEval_map] at hx
  obtain ⟨⟨⟨r, sA'⟩, sP'⟩, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
  rw [closeEval_runFrom_liftNet] at hy
  exact ProbOracleComp.runWith_invariant
    (fun q t => Machine.closeEval
      (((corruptRouter ({0} : Finset (Fin 2)) (functionality.toProtocol κ {0})).handle
        (.inr q)).run t))
    receiverFalseInv (fun q s' hs' _ _ hstep => receiverFalseInv_corruptRouter_step κ q hs' hstep)
    (((S κ {0}).handle prog).run sS) s hinv (r, sA') sP' hy

/-- Against `ReceiverAnd.functionality` and **every** simulator `S` at `C = {0}`,
`noRecvMaskSepEnv` returns `true` with probability `0`. -/
theorem eval_exec_noRecvMaskSepEnv_ideal
    (S : ExecAdversary 2 (SFEInput Bool) (SFEOutput Bool) OTBackdoor OTBackdoorReply NetQ NetR)
    (κ : ℕ) (z : List Bool) :
    (exec functionality.toProtocol S {0} noRecvMaskSepEnv κ z).eval = PMF.pure false := by
  let M := execMachine functionality.toProtocol S κ {0}
  change Machine.closeEval (M.link (noRecvMaskSepEnv κ z)) = PMF.pure false
  dsimp only [Machine.link, noRecvMaskSepEnv]
  have hinit : M.init =
      (S κ {0}).init >>= fun sS => pure ((sS, ({} : SFEState 2 Bool)) : M.State) := rfl
  rw [Machine.closeEval_bind, Machine.closeEval_sample, hinit]
  erw [ProbComp.eval_bind, PMF.bind_bind]
  refine (PMF.bind_congr_on_support _ _ _ fun sS _ => ?_).trans (PMF.bind_const _ _)
  erw [ProbComp.eval_pure, PMF.pure_bind]
  rw [Machine.closeEval_map]
  have h0 : receiverFalseInv ({} : SFEState 2 Bool) := Or.inr ⟨rfl, rfl⟩
  have h1n : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  have hparty1 : ∀ (x : SFEInput Bool) {r} {s s' : SFEState 2 Bool},
      (functionality.onInput 1 x).run s = pure (r, s') →
      ∀ sS' : (S κ {0}).State, (M.handle (.inl (1, x))).run (sS', s) = pure (r, (sS', s')) := by
    intro x r s s' hx sS'
    erw [execMachine_handle_inl_of_notMem _ _ _ _ h1n]
    dsimp only [IdealFunctionality.toProtocol]
    change (fun p => (p.1, (sS', p.2))) <$>
      ProbOracleComp.sample ((functionality.onInput 1 x).run s) = _
    erw [hx, ProbOracleComp.sample_pure, map_pure]
    rfl
  erw [Machine.runFrom_bind, Machine.runFrom_query]
  rw [Machine.closeEval_bind, PMF.map_bind]
  refine (PMF.bind_congr_on_support _ _ _ fun x1 hx1 => ?_).trans (PMF.bind_const _ _)
  have hinv1 := receiverFalseInv_adv_step S κ _ sS {} h0 hx1
  obtain ⟨s1', hs1', hs1_val⟩ := (receiverFalseInv_party1_false x1.2.2 hinv1).1
  erw [Machine.runFrom_bind, Machine.runFrom_query, hparty1 _ hs1' x1.2.1, pure_bind]
  erw [Machine.runFrom_bind, Machine.runFrom_query]
  rw [Machine.closeEval_bind, PMF.map_bind]
  refine (PMF.bind_congr_on_support _ _ _ fun x2 hx2 => ?_).trans (PMF.bind_const _ _)
  have hinv2 := receiverFalseInv_adv_step S κ _ x1.2.1 _ (Or.inl hs1_val) hx2
  obtain ⟨r2, hr2, hr2_ne⟩ := (receiverFalseInv_party1_false x2.2.2 hinv2).2
  erw [Machine.runFrom_bind, Machine.runFrom_query, hparty1 _ hr2 x2.2.1, pure_bind]
  rw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  simp [hr2_ne]

/-- Exact concrete distinguishing advantage `1` separating `compose inOTNoRecvMask (fot Bool)` from
`ReceiverAnd.functionality` against every simulator `S` in `4` deterministic queries. -/
theorem advantage_noRecvMask_eq_one
    (S : ExecAdversary 2 (SFEInput Bool) (SFEOutput Bool) OTBackdoor OTBackdoorReply NetQ NetR)
    (κ : ℕ) (z : List Bool) :
    advantage (compose inOTNoRecvMask (fot Bool).toProtocol) functionality.toProtocol
      (dummyAdversary 2 _ _) S {0} noRecvMaskSepEnv κ z = 1 := by
  rw [advantage, eval_exec_noRecvMaskSepEnv_real, eval_exec_noRecvMaskSepEnv_ideal]
  simp [Game.advantage, Game.succProbability, PMF.pure_apply]

/-- Concrete impossibility: `compose inOTNoRecvMask (fot Bool).toProtocol` cannot concretely
realize `ReceiverAnd.functionality` with any error satisfying `ε 1 (Polynomial.C 4) κ < 1`. -/
theorem not_realizesWithin_inOTNoRecvMask (g : Polynomial ℕ)
    (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ) (hε : ε 1 (Polynomial.C 4) κ < 1) :
    ¬ RealizesWithin (compose inOTNoRecvMask (fot Bool).toProtocol) functionality g ε := by
  intro h
  obtain ⟨S, _, _, _, hadv⟩ := h _ _ (dummyAdversary 2 _ _) 1 (dummyAdversary_polyBounded 2 _ _)
  have h1 := hadv {0} noRecvMaskSepEnv (Polynomial.C 4) noRecvMaskSepEnv_polyBounded κ []
  rw [advantage_noRecvMask_eq_one] at h1
  exact absurd h1 (not_le_of_gt hε)

end Cslib.Crypto.Protocols.UC.ReceiverAnd
