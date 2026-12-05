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
import CslibFrontier.Probability.PMF.Bind

/-!
# Concrete quantitative UC bounds and boundary counterexample for receiver-output AND

Quantitative call-bounded and `Game.IndistinguishableWithin` counterparts to
`Cslib.Crypto.Protocols.UC.ReceiverAnd.realizes_receiverAnd`, `realizes_of_realizes_fot`, and
`strictSimulation`:

1. **Exact concrete UC realizations (`0` error, `1`-call simulator):**
   Establishes `emulatesDummyWithin_receiverAnd` and `emulatesBlackBoxWithin_receiverAnd`
   (`EmulatesDummyWithin` / `EmulatesBlackBoxWithin` at budget `1`, error `0`), together with
   concrete OT composition `realizesWithin_of_realizesWithin_fot`.
2. **Arbitrary-resource `Game.IndistinguishableWithin` and strict-PPT security:**
   Lifts `exec_inOT_eq` and `strictSimulation` to `receiverAnd_indistinguishableWithin`
   (`0` error against any `{Resource}`, `Within`, adversary `A`, corruption set `C`, and sampler
   `draw`) and `receiverAnd_ppt_indistinguishableWithin` (preserving `IsPPT` across freely chosen
   word ports).
3. **Necessity of receiver choice masking (`inOTNoRecvMask`):**
   If receiver `1` omits the local `first.getD false && bit` mask (`inOTNoRecvMask`), a `4`-query
   deterministic environment `noRecvMaskSepEnv` at `C = {0}` (corrupted sender submitting
   `⟨true, false⟩` to `fot Bool`, honest receiver inputting `false`) achieves real acceptance `1`
   and ideal acceptance `0` against every simulator, separating `compose inOTNoRecvMask (fot Bool)`
   from `ReceiverAnd.functionality` with exact concrete advantage `1`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.ReceiverAnd.receiverAndRealGame`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.receiverAndIdealGame`: execution games for
  `Game.IndistinguishableWithin`.
* `Cslib.Crypto.Protocols.UC.ReceiverAnd.inOTNoRecvMask`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.noRecvMaskSepEnv`: unmasked-receiver boundary protocol
  and deterministic `4`-query distinguishing environment.

## Main results

* `Cslib.Crypto.Protocols.UC.ReceiverAnd.emulatesDummyWithin_receiverAnd`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.emulatesBlackBoxWithin_receiverAnd`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.realizesWithin_of_realizesWithin_fot`: exact `0`-error
  concrete call-bounded UC realizations and OT composition.
* `Cslib.Crypto.Protocols.UC.ReceiverAnd.receiverAnd_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.receiverAnd_ppt_indistinguishableWithin`: `0`-error
  `Game.IndistinguishableWithin` and strict-PPT word security bounds.
* `Cslib.Crypto.Protocols.UC.ReceiverAnd.advantage_noRecvMask_eq_one`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.not_realizesWithin_inOTNoRecvMask`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.not_indistinguishableWithin_inOTNoRecvMask`: concrete
  necessity of the receiver mask (`4`-query advantage `1`).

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
  ⟨simulator, simulator_polyBounded, fun C Z _ _ κ z => by rw [advantage, exec_inOT_eq]; simp⟩

/-- Black-box `0`-error concrete emulation for `ReceiverAnd` with `1`-call core simulator. -/
theorem emulatesBlackBoxWithin_receiverAnd :
    EmulatesBlackBoxWithin (compose inOT (fot Bool).toProtocol) functionality.toProtocol 1
      (fun _ _ _ => 0) :=
  emulatesDummyWithin_receiverAnd.emulatesBlackBoxWithin

/-- Concrete `RealizesWithin` realization of `ReceiverAnd.functionality` from `inOT` and `fot Bool`
with simulator call overhead `compSimPoly 1` and exact zero distinguishing error. -/
private theorem realizesWithin_receiverAnd :
    RealizesWithin (compose inOT (fot Bool).toProtocol) functionality (compSimPoly 1)
      (fun _ _ _ => 0) :=
  emulatesBlackBoxWithin_receiverAnd.emulatesWithin

/-- Concrete OT composition: substituting any protocol `π` concretely realizing `fot Bool` with
overhead `g` and error `ε` yields concrete realization of `ReceiverAnd.functionality`. -/
theorem realizesWithin_of_realizesWithin_fot {NQ NR : Type}
    {π : Protocol 2 (OTInput Bool) (OTOutput Bool) NQ NR}
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (hπ : RealizesWithin π (fot Bool) g ε) :
    RealizesWithin (compose inOT π) functionality
      ((compSimPoly 1).comp (Polynomial.X + compSimPoly (g.comp (Polynomial.X + 1) + 1)))
      (fun pA pZ κ => ε 1 (absorbPoly (absorbPoly pZ pA) 1) κ) := by
  intro AdvQ AdvR A pA hA
  obtain ⟨S₂, pS₂, hS₂, hS₂g, hadv₁₂⟩ :=
    (EmulatesWithin.compose inOT_polyBounded hπ) AdvQ AdvR A pA hA
  obtain ⟨S₃, pS₃, hS₃, hS₃g, hadv₂₃⟩ :=
    realizesWithin_receiverAnd AdvQ AdvR S₂ pS₂ hS₂
  refine ⟨S₃, pS₃, hS₃, hS₂g.trans hS₃g, fun C Z pZ hZ κ z => ?_⟩
  have h1 := (advantage_triangle _ _ _ _ _ _ C Z κ z).trans
    (add_le_add (hadv₁₂ C Z pZ hZ κ z) (hadv₂₃ C Z pZ hZ κ z))
  simpa only [add_zero] using h1

/-! ### Arbitrary-resource `Game.IndistinguishableWithin` and strict-PPT bounds -/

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
    congr 1; funext z
    rw [exec_eq_exec_dummy (compose inOT (fot Bool).toProtocol) A, exec_compSim, exec_inOT_eq]
  rw [heq, Game.advantage_self]

/-- Strict-PPT concrete `Game.IndistinguishableWithin`: for every strict-PPT real adversary `A`,
`compSim simulator A` is strict PPT and achieves exact `0`-error concrete indistinguishability over
every resource predicate `Within`. -/
theorem receiverAnd_ppt_indistinguishableWithin {Resource Q R : Type}
    (ideal : WordPort (RoutedNetQ 2 (SFEInput Bool) OTBackdoor)
      (RoutedNetR (SFEOutput Bool) OTBackdoorReply))
    (real : WordPort NetQ NetR) (ctl : WordPort Q R)
    (Within : ℕ → Resource → Environment 2 (SFEInput Bool) (SFEOutput Bool) Q R → Prop)
    {A : Adversary 2 Q R NetQ NetR} (hA : A.IsPPT real ctl)
    (C : Finset (Fin 2)) (draw : Computational.Sampler) :
    (compSim simulator A).IsPPT ideal ctl ∧
      Game.IndistinguishableWithin (receiverAndRealGame A C draw)
        (receiverAndIdealGame (compSim simulator A) C draw) Within (fun _ _ => 0) :=
  ⟨(strictSimulation ideal real ctl hA).1, receiverAnd_indistinguishableWithin Within A C draw⟩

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
@[expose] def noRecvMaskSepEnv : Environment 2 (SFEInput Bool) (SFEOutput Bool) NetQ NetR :=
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
  have h1 : (R.handle (.inr (.inr (.inr (.inl (0, .send ⟨true, false⟩)))))).run ((), {}) =
      pure (.inr (.inr (.inl none)), ((), { senderMsgs := some ⟨true, false⟩ })) := by
    rw [corruptRouter_handle_inr_inr]; erw [StateT.run_map]
    dsimp only [R, compose, hybridWrap, Machine.comp, routeNet, queryAdv, queryNet, StateT.run,
      StateT.lift]
    erw [Machine.runFrom_bind, Machine.runFrom_map, Machine.runFrom_query, StateT.run_map]
    dsimp only [IdealFunctionality.toProtocol, fot, StateT.run]
    erw [ProbOracleComp.sample_pure, map_pure, pure_bind]
    rfl
  have h2 : (R.handle (.inl (1, .input false))).run ((), { senderMsgs := some ⟨true, false⟩ }) =
      pure (none, ((), { senderMsgs := some ⟨true, false⟩, receiverChoice := some false })) := by
    have h1n : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    rw [corruptRouter_handle_inl_of_notMem _ _ h1n]
    dsimp only [R, compose, hybridWrap, inOTNoRecvMask, Machine.comp, StateT.run]
    erw [Machine.runFrom_bind, Machine.runFrom_query, corruptRouter_handle_inl_of_notMem _ _ h1n]
    dsimp only [IdealFunctionality.toProtocol, fot, corruptRouter, StateT.run]
    simp only [h10, ↓reduceIte, PFunctor.FreeM.bind_eq_bind, pure_bind,
      PFunctor.FreeM.liftM_pure, Machine.runFrom_pure]
    rfl
  have h3 : (R.handle (.inr (.inr (.inr (.inr .deliver))))).run
      ((), ({ senderMsgs := some ⟨true, false⟩, receiverChoice := some false } : OTState Bool)) =
      pure (.inr (.inr (.inr .ack)),
        ((), (⟨some ⟨true, false⟩, some false, true, false⟩ : OTState Bool))) := by
    rw [corruptRouter_handle_inr_inr]; erw [StateT.run_map]
    dsimp only [R, compose, hybridWrap, Machine.comp, routeNet, queryAdv, queryNet, StateT.run,
      StateT.lift]
    erw [Machine.runFrom_bind, Machine.runFrom_map, Machine.runFrom_query, StateT.run_map]
    dsimp only [IdealFunctionality.toProtocol, fot, StateT.run]
    erw [ProbOracleComp.sample_pure, map_pure, pure_bind]
    rfl
  have h4 : (R.handle (.inl (1, .query))).run
      ((), (⟨some ⟨true, false⟩, some false, true, false⟩ : OTState Bool)) =
      pure (some (.output true),
        ((), (⟨some ⟨true, false⟩, some false, true, false⟩ : OTState Bool))) := by
    have h1n : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    rw [corruptRouter_handle_inl_of_notMem _ _ h1n]
    dsimp only [R, compose, hybridWrap, inOTNoRecvMask, Machine.comp, StateT.run]
    erw [Machine.runFrom_bind, Machine.runFrom_query, corruptRouter_handle_inl_of_notMem _ _ h1n]
    dsimp only [IdealFunctionality.toProtocol, fot, corruptRouter, StateT.run]
    simp only [h10, ↓reduceIte, ProbOracleComp.sample_pure, PFunctor.FreeM.bind_eq_bind,
      pure_bind, PFunctor.FreeM.liftM_pure, Machine.runFrom_pure, map_pure]
    rfl
  erw [Machine.runFrom_bind, Machine.runFrom_query, h1, pure_bind,
    Machine.runFrom_bind, Machine.runFrom_query, h2, pure_bind,
    Machine.runFrom_bind, Machine.runFrom_query, h3, pure_bind,
    Machine.runFrom_bind, Machine.runFrom_query, h4, pure_bind,
    Machine.runFrom_pure, Machine.closeEval_pure]
  simp

private def receiverFalseInv (s : SFEState 2 Bool) : Prop :=
  s.inputs 1 = some false ∨ (s.inputs 1 = none ∧ s.delivered 1 = false)

private theorem receiverFalseInv_corruptRouter_inr_inl (κ : ℕ)
    (i : Fin 2) (x : SFEInput Bool) {s : SFEState 2 Bool}
    {y : RoutedNetR (SFEOutput Bool) OTBackdoorReply × SFEState 2 Bool}
    (hinv : receiverFalseInv s)
    (hy : y ∈ (Machine.closeEval
      (((corruptRouter ({0} : Finset (Fin 2)) (functionality.toProtocol κ {0})).handle
        (.inr (.inl (i, x)))).run s)).support) :
    receiverFalseInv y.2 := by
  by_cases hi : i ∈ ({0} : Finset (Fin 2))
  · rw [corruptRouter_handle_inr_inl_of_mem _ _ hi] at hy
    erw [StateT.run_map, Machine.closeEval_map] at hy
    obtain ⟨⟨r, s'⟩, hy', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    have hi0 : i = 0 := Finset.mem_singleton.mp hi
    subst hi0
    dsimp only [IdealFunctionality.toProtocol, StateT.run] at hy'
    erw [Machine.closeEval_sample] at hy'
    cases x with
    | input a =>
      dsimp only [functionality, fsfe, SFEState.input, StateT.run] at hy'
      split_ifs at hy'
      · erw [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hy'
        rcases hy' with ⟨_, rfl⟩
        simp only [receiverFalseInv, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
        exact hinv
      · erw [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hy'
        rcases hy' with ⟨_, rfl⟩
        exact hinv
    | query =>
      dsimp only [functionality, StateT.run] at hy'
      simp only [↓reduceIte] at hy'
      erw [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hy'
      rcases hy' with ⟨_, rfl⟩
      exact hinv
  · rw [corruptRouter_handle_inr_inl_of_notMem _ _ hi] at hy
    erw [StateT.run_pure, Machine.closeEval_pure, PMF.mem_support_pure_iff] at hy
    rcases hy with ⟨_, rfl⟩
    exact hinv

private theorem receiverFalseInv_corruptRouter_inr_inr (κ : ℕ)
    (bq : OTBackdoor) {s : SFEState 2 Bool}
    {y : RoutedNetR (SFEOutput Bool) OTBackdoorReply × SFEState 2 Bool}
    (hinv : receiverFalseInv s)
    (hy : y ∈ (Machine.closeEval
      (((corruptRouter ({0} : Finset (Fin 2)) (functionality.toProtocol κ {0})).handle
        (.inr (.inr bq))).run s)).support) :
    receiverFalseInv y.2 := by
  rw [corruptRouter_handle_inr_inr] at hy
  erw [StateT.run_map, Machine.closeEval_map] at hy
  obtain ⟨⟨r, s'⟩, hy', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
  dsimp only [IdealFunctionality.toProtocol, StateT.run] at hy'
  erw [Machine.closeEval_sample] at hy'
  cases bq with
  | query =>
    dsimp only [functionality, StateT.run] at hy'
    erw [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hy'
    rcases hy' with ⟨_, rfl⟩
    exact hinv
  | deliver =>
    dsimp only [functionality, fsfe, SFEState.backdoor, StateT.run] at hy'
    simp only [bind_pure_comp, map_pure] at hy'
    split_ifs at hy' with hdel
    · erw [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hy'
      rcases hy' with ⟨_, rfl⟩
      rcases hinv with h1 | ⟨h1, _⟩
      · exact Or.inl h1
      · have hall : (s.allSubmitted : Bool) = false := by
          simp only [SFEState.allSubmitted, decide_eq_false_iff_not, not_forall]
          exact ⟨1, by simp [h1]⟩
        simp [hall] at hdel
    · erw [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hy'
      rcases hy' with ⟨_, rfl⟩
      exact hinv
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

private theorem receiverFalseInv_corruptRouter_step (κ : ℕ)
    (q : RoutedNetQ 2 (SFEInput Bool) OTBackdoor) {s : SFEState 2 Bool}
    {y : RoutedNetR (SFEOutput Bool) OTBackdoorReply × SFEState 2 Bool}
    (hinv : receiverFalseInv s)
    (hy : y ∈ (Machine.closeEval
      (((corruptRouter ({0} : Finset (Fin 2)) (functionality.toProtocol κ {0})).handle
        (.inr q)).run s)).support) :
    receiverFalseInv y.2 := by
  rcases q with ⟨i, x⟩ | bq
  · exact receiverFalseInv_corruptRouter_inr_inl κ i x hinv hy
  · exact receiverFalseInv_corruptRouter_inr_inr κ bq hinv hy

private theorem receiverFalseInv_party1_false (s : SFEState 2 Bool) (hinv : receiverFalseInv s) :
    (∃ s', (functionality.onInput 1 (.input false)).run s = pure (none, s') ∧
      s'.inputs 1 = some false) ∧
    (∃ r, (functionality.onInput 1 .query).run s = pure (r, s) ∧ r ≠ some (.output true)) := by
  constructor
  · dsimp only [functionality, fsfe, SFEState.input, StateT.run]
    split_ifs <;> refine ⟨_, rfl, ?_⟩
    · simp
    · rcases hinv with h1 | ⟨h1, _⟩ <;> simp_all
  · refine ⟨_, rfl, ?_⟩
    rcases hinv with h1 | ⟨h1, h2⟩
    · simp only [SFEState.partyOutput, SFEState.eval?]
      split_ifs <;> simp [h1]
    · simp [SFEState.partyOutput, h2]

private theorem queriesSatisfy_liftRightProgram {ιL ιR α : Type}
    {L : ιL → Type} {R : ιR → Type} (p : ProbOracleComp R α) :
    OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True) (Sum.elim (fun _ => False) (fun _ => True)))
      (Machine.liftRightProgram L p) := by
  induction p using OracleComp.induction with
  | pure a => rw [Machine.liftRightProgram_pure]; exact OracleComp.QueriesSatisfy.pure _
  | query_bind q cont ih =>
    dsimp only [Machine.liftRightProgram]
    rw [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind, OracleComp.interpret_query]
    rcases q with k | q <;>
      exact (OracleComp.QueriesSatisfy.query trivial).bind fun a => ih a

private theorem receiverFalseInv_adv_step
    (S : ExecAdversary 2 (SFEInput Bool) (SFEOutput Bool) OTBackdoor OTBackdoorReply NetQ NetR)
    (κ : ℕ) (prog : NetQ) (sS : (S κ {0}).State) (s : SFEState 2 Bool)
    {x : _ × ((S κ {0}).State × SFEState 2 Bool)}
    (hinv : receiverFalseInv s)
    (hx : x ∈ (Machine.closeEval
      (((execMachine functionality.toProtocol S κ {0}).handle (.inr prog)).run
        (sS, s))).support) :
    receiverFalseInv x.2.2 := by
  erw [execMachine_handle_inr] at hx
  dsimp only [StateT.run] at hx
  rw [Machine.closeEval_map] at hx
  obtain ⟨⟨⟨r, sA'⟩, sP'⟩, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
  have hqs : OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True) (Sum.elim (fun _ => False) (fun _ => True)))
      (liftNet (((S κ {0}).handle prog).run sS)) :=
    queriesSatisfy_liftRightProgram (L := partySpec 2 (SFEInput Bool) (SFEOutput Bool))
      (((S κ {0}).handle prog).run sS)
  have hrel := Machine.mem_support_closeEval_runFrom_invariant
    (corruptRouter ({0} : Finset (Fin 2)) (functionality.toProtocol κ {0}))
    (Sum.elim (fun _ => False) (fun _ => True))
    (fun a b => receiverFalseInv a → receiverFalseInv b)
    (fun _ h => h) (fun h1 h2 h => h2 (h1 h))
    (liftNet (((S κ {0}).handle prog).run sS)) hqs s hy (fun q s' {y} hq hy' => ?_)
  · exact hrel hinv
  · rcases q with _ | q
    · cases hq
    · exact fun hs' => receiverFalseInv_corruptRouter_step κ q hs' hy'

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
  erw [Machine.runFrom_bind, Machine.runFrom_query]
  rw [Machine.closeEval_bind, PMF.map_bind]
  refine (PMF.bind_congr_on_support _ _ _ fun x1 hx1 => ?_).trans (PMF.bind_const _ _)
  have hinv1 := receiverFalseInv_adv_step S κ _ sS {} h0 hx1
  obtain ⟨s1', hs1', hs1_val⟩ := (receiverFalseInv_party1_false x1.2.2 hinv1).1
  erw [Machine.runFrom_bind, Machine.runFrom_query]
  have hp1 : (M.handle (.inl (1, .input false))).run x1.2 =
      pure (none, ((x1.2.1, s1') : M.State)) := by
    rw [execMachine_handle_inl_of_notMem _ _ _ _ h1n]
    dsimp only [IdealFunctionality.toProtocol]
    change (fun p => (p.1, (x1.2.1, p.2))) <$>
      ProbOracleComp.sample ((functionality.onInput 1 (.input false)).run x1.2.2) = _
    rw [hs1', ProbOracleComp.sample_pure, map_pure]
    rfl
  erw [hp1, pure_bind]
  erw [Machine.runFrom_bind, Machine.runFrom_query]
  rw [Machine.closeEval_bind, PMF.map_bind]
  refine (PMF.bind_congr_on_support _ _ _ fun x2 hx2 => ?_).trans (PMF.bind_const _ _)
  have hinv2 := receiverFalseInv_adv_step S κ _ x1.2.1 _ (Or.inl hs1_val) hx2
  obtain ⟨r2, hr2, hr2_ne⟩ := (receiverFalseInv_party1_false x2.2.2 hinv2).2
  erw [Machine.runFrom_bind, Machine.runFrom_query]
  have hp2 : (M.handle (.inl (1, .query))).run x2.2 =
      pure (r2, ((x2.2.1, x2.2.2) : M.State)) := by
    rw [execMachine_handle_inl_of_notMem _ _ _ _ h1n]
    dsimp only [IdealFunctionality.toProtocol]
    change (fun p => (p.1, (x2.2.1, p.2))) <$>
      ProbOracleComp.sample ((functionality.onInput 1 .query).run x2.2.2) = _
    rw [hr2]
    erw [ProbOracleComp.sample_pure, map_pure]
    rfl
  erw [hp2, pure_bind]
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

/-- Concrete `Game.IndistinguishableWithin` impossibility for `inOTNoRecvMask`: no simulator `S`
achieves concrete error `ε κ q < 1` against `4`-query environments (`Game.WithinQueries`). -/
theorem not_indistinguishableWithin_inOTNoRecvMask
    (S : ExecAdversary 2 (SFEInput Bool) (SFEOutput Bool) OTBackdoor OTBackdoorReply NetQ NetR)
    (ε : ℕ → ℕ → ℝ≥0) {q : ℕ} (κ : ℕ) (hq : 4 ≤ q) (hε : ε κ q < 1) :
    ¬ Game.IndistinguishableWithin
      (fun Z k => (exec (compose inOTNoRecvMask (fot Bool).toProtocol) (dummyAdversary 2 _ _)
        {0} Z k []).eval)
      (fun Z k => (exec functionality.toProtocol S {0} Z k []).eval)
      Game.WithinQueries ε := by
  intro h
  have hb := noRecvMaskSepEnv_polyBounded κ []
  rw [Polynomial.eval_C] at hb
  have hq' : Game.WithinQueries κ q noRecvMaskSepEnv :=
    OracleComp.IsCostBounded.of_le (hb.mono hq) fun x => by cases x <;> simp
  have h1 := h κ q noRecvMaskSepEnv hq'
  rw [← advantage, advantage_noRecvMask_eq_one] at h1
  exact absurd h1 (not_le_of_gt hε)

end Cslib.Crypto.Protocols.UC.ReceiverAnd
