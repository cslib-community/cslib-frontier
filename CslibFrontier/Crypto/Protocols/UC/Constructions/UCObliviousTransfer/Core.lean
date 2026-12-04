/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.DualMode
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Protocol
public import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Shifted-Key Dual-Mode DDH 1-out-of-2 OT Core: Fixed-CRS and Pre-Sampling Plumbing

Publicly re-exports `DualMode` and `Protocol` for the shifted-key variant of the dual-mode DDH
cryptosystem of [PeikertVaikuntanathanWaters2008] (Sections 3–5), confines internal step
evaluators, exact-uniform ideal-sampler hops, and generic write-once pre-sampling lemmas to
`Cslib.Crypto.Protocols.UC.PVWOTInternal`, and supplies the fixed-CRS reduction
`eval_exec_pvwOTProtocol_eq_fixedCRS` in the single-session local
$\mathcal{F}_{\mathrm{crs}}$-hybrid UC port model (#8377 / #5293).

## Main definitions

* `Cslib.Crypto.Protocols.UC.PVWOTInternal.paramInitMachine`: closed machine sampling a read-only
  parameter once at initialization.
* `Cslib.Crypto.Protocols.UC.PVWOTInternal.evalFotSimProg`: closed evaluator for simulator programs
  against `corruptRouter C (fot Bool)`.
* `Cslib.Crypto.Protocols.UC.PVWOTInternal.pvwOTSimAtIdeal`,
  `Cslib.Crypto.Protocols.UC.PVWOTInternal.pvwOTSimIdeal`,
  `Cslib.Crypto.Protocols.UC.PVWOTInternal.pvwFixedCRSMachineIdeal`: exact-uniform internal
  counterparts of `pvwOTSim` and `pvwFixedCRSMachine`.
* `Cslib.Crypto.Protocols.UC.PVWOTInternal.pvwIdealFromInit`,
  `Cslib.Crypto.Protocols.UC.PVWOTInternal.pvwIdealFromInitWith`: ideal machines initialized at a
  fixed simulator state.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_pvwOTProtocol_eq_fixedCRS`: equates running `pvwOTProtocol`
  with `dummyAdversary` to sampling `crs` from `pvwRealCRS` and running `pvwFixedCRSMachine`.
* `Cslib.Crypto.Protocols.UC.PVWOTInternal.runWith_writeOnce_eq_bind`: generic write-once
  pre-sampling lemma for stateful PMF handlers.
* `Cslib.Crypto.Protocols.UC.PVWOTInternal.advantage_pvwFixedCRSMachine_ideal_le`,
  `Cslib.Crypto.Protocols.UC.PVWOTInternal.advantage_pvwIdealFromInit_ideal_le`: statistical
  bridges from `PrimeOrderGroupFamily.sampleExp` to exact-uniform `pvwUnifExp`.

## References

* [C. Peikert, V. Vaikuntanathan, B. Waters, *A Framework for Efficient and Composable Oblivious
  Transfer*][PeikertVaikuntanathanWaters2008]: Sections 3–5 (dual-mode cryptosystems, generic UC
  OT protocol, and DDH instantiation).
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: local CRS
  functionality $\mathcal{F}_{\mathrm{crs}}$.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and hybrid models.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023]:
  Section 10.5 (Attack Game 10.6, DDH) and Section 23.5.7 ($\mathcal{F}_{\mathrm{ot}}$).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Probability
open scoped NNReal

/-! ### Internal execution plumbing (`PVWOTInternal`) -/

namespace PVWOTInternal

/-- Shared `OTState` output-existence lemma: once `delivered || aborted` holds and delivery implies
both inputs are set without abort, `receiverOutput` is `some`. -/
theorem otState_receiverOutput_exists {fSt : OTState Bool}
    (hor : (fSt.delivered || fSt.aborted) = true)
    (hdel : fSt.delivered = true →
      fSt.senderMsgs.isSome ∧ fSt.receiverChoice.isSome ∧ fSt.aborted = false) :
    ∃ o, fSt.receiverOutput = some o := by
  rcases Bool.or_eq_true_iff.mp hor with hd | hab
  · obtain ⟨hm, hc, hab⟩ := hdel hd
    cases hsm : fSt.senderMsgs <;> cases hrc : fSt.receiverChoice <;>
      simp_all [OTState.receiverOutput]
  · exact ⟨.aborted, by simp [OTState.receiverOutput, hab]⟩

/-- Closed machine that samples a read-only parameter `p : P` once at initialization and then
delegates every query to `step p` on state type `S` starting from `s₀`. -/
@[expose] def paramInitMachine {ι : Type} {spec : OracleSpec ι} {P S : Type}
    (sampleP : ProbComp P) (s₀ : S)
    (step : P → (q : ι) → StateT S (ProbOracleComp OracleSpec.empty) (spec q)) :
    Machine OracleSpec.empty spec where
  State := S × P
  init := (fun p => (s₀, p)) <$> sampleP
  handle q st := (fun x => (x.1, (x.2, st.2))) <$> (step st.2 q).run st.1

/-- Running `paramInitMachine` equals sampling `p` from `sampleP` and running the corresponding
fixed-parameter machine initialized at `s₀`. -/
theorem eval_run_paramInitMachine {ι : Type} {spec : OracleSpec ι} {P S α : Type}
    (sampleP : ProbComp P) (s₀ : S)
    (step : P → (q : ι) → StateT S (ProbOracleComp OracleSpec.empty) (spec q))
    (prog : ProbOracleComp spec α) :
    ((paramInitMachine sampleP s₀ step).run prog).eval =
      sampleP.eval.bind fun p =>
        (({ State := S, init := pure s₀, handle := step p } :
          Machine OracleSpec.empty spec).run prog).eval := by
  let Mp := paramInitMachine sampleP s₀ step
  change Machine.closeEval (Mp.link prog) = _
  simp only [Machine.link, Mp, paramInitMachine, Machine.closeEval_bind,
    Machine.closeEval_sample, ProbComp.eval_map, PMF.bind_map, Machine.closeEval_map]
  refine congrArg _ (funext fun p => ?_)
  let Mf : Machine OracleSpec.empty spec := { State := S, init := pure s₀, handle := step p }
  have hmap := Machine.runFrom_map_state Mp Mf (fun st => (st, p)) (fun _ _ => rfl) prog s₀
  change (Machine.closeEval (Mp.runFrom prog (s₀, p))).map Prod.fst = _
  rw [hmap, Machine.closeEval_map, PMF.map_comp]
  change (Machine.closeEval (Mf.runFrom prog s₀)).map Prod.fst = _
  rw [← Machine.closeEval_map]; rfl

/-- Closed PMF evaluator running a simulator program against `corruptRouter C (fot Bool)`. -/
@[expose] noncomputable def evalFotSimProg {α : Type} (C : Finset (Fin 2))
    (p : ProbOracleComp
      (netSpec (RoutedNetQ 2 (OTInput Bool) OTBackdoor)
        (RoutedNetR (OTOutput Bool) OTBackdoorReply)) α)
    (fSt : OTState Bool) : PMF (α × OTState Bool) :=
  Machine.closeEval ((corruptRouter C ((fot Bool).toProtocol 0 C)).runFrom
    (Machine.liftRightProgram _ p) (fSt : (corruptRouter C ((fot Bool).toProtocol 0 C)).State))

@[simp] theorem evalFotSimProg_pure {α : Type} (C : Finset (Fin 2)) (a : α)
    (fSt : OTState Bool) : evalFotSimProg C (pure a) fSt = PMF.pure (a, fSt) := rfl

theorem evalFotSimProg_bind {α β : Type} (C : Finset (Fin 2))
    (p : ProbOracleComp
      (netSpec (RoutedNetQ 2 (OTInput Bool) OTBackdoor)
        (RoutedNetR (OTOutput Bool) OTBackdoorReply)) α)
    (k : α → ProbOracleComp
      (netSpec (RoutedNetQ 2 (OTInput Bool) OTBackdoor)
        (RoutedNetR (OTOutput Bool) OTBackdoorReply)) β)
    (fSt : OTState Bool) :
    evalFotSimProg C (p >>= k) fSt =
      (evalFotSimProg C p fSt).bind fun x => evalFotSimProg C (k x.1) x.2 := by
  let M := corruptRouter C ((fot Bool).toProtocol 0 C)
  let s : M.State := fSt
  exact (congrArg (fun prog => Machine.closeEval (M.runFrom prog s))
    (Machine.liftRightProgram_bind _ p k)).trans
    ((congrArg Machine.closeEval (Machine.runFrom_bind M _ _ s)).trans
      (Machine.closeEval_bind _ _))

theorem evalFotSimProg_sample {α : Type} (C : Finset (Fin 2)) (sp : ProbComp α)
    (fSt : OTState Bool) :
    evalFotSimProg C (ProbOracleComp.sample sp) fSt = sp.eval.map (·, fSt) := by
  let M := corruptRouter C ((fot Bool).toProtocol 0 C)
  let s : M.State := fSt
  exact (congrArg (fun prog => Machine.closeEval (M.runFrom prog s))
    (Machine.liftRightProgram_sample _ sp)).trans
    ((congrArg Machine.closeEval (Machine.runFrom_sample M sp s)).trans
      ((Machine.closeEval_map _ _).trans (congrArg (PMF.map _) (Machine.closeEval_sample sp))))

theorem evalFotSimProg_query_inr (C : Finset (Fin 2)) (bd : OTBackdoor) (fSt : OTState Bool) :
    evalFotSimProg C (queryNet (.inr bd)) fSt =
      (((fot Bool).onBackdoor bd).run fSt).eval.map fun p => (.inr p.1, p.2) :=
  closeEval_ideal_queryNet_inr (fot Bool) 0 C bd fSt

theorem evalFotSimProg_query_inl_of_mem {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∈ C)
    (inp : OTInput Bool) (fSt : OTState Bool) :
    evalFotSimProg C (queryNet (.inl (i, inp))) fSt =
      (((fot Bool).onInput i inp).run fSt).eval.map fun p => (.inl p.1, p.2) := by
  have h := closeEval_ideal_queryNet_inl (fot Bool) 0 C i inp fSt
  simp only [hi, ↓reduceIte] at h; exact h

/-! ### Exact-uniform internal machines for proof hops -/

/-- Exact-uniform internal simulator at fixed `desc`. -/
@[expose] noncomputable def pvwOTSimAtIdeal (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (C : Finset (Fin 2)) :=
  pvwOTSimAtWith F desc C (pvwUnifExp (F.order desc)) (pvwUnifExp (F.order desc))
    (pvwUnifExp (F.order desc))

/-- Exact-uniform internal simulator family. -/
@[expose] noncomputable def pvwOTSimIdeal (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) :
    PVWAdversary :=
  fun κ C => pvwOTSimAtIdeal F (d κ) C

/-- Exact-uniform internal fixed-CRS execution machine. -/
@[expose] noncomputable def pvwFixedCRSMachineIdeal (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (crs : PVWCRS) (C : Finset (Fin 2)) : Machine OracleSpec.empty PVWExecSpec :=
  pvwFixedCRSMachineWith F desc crs C (pvwUnifExp (F.order desc)) (pvwUnifExp (F.order desc))

/-- Parameterized ideal `fot Bool` + `pvwOTSimAtWith` machine initialized at a fixed simulator
state `s₀`. -/
@[expose] noncomputable def pvwIdealFromInitWith (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (C : Finset (Fin 2)) (samplePK sampleCT : ProbComp ℕ) (s₀ : PVWSimState) :
    Machine OracleSpec.empty PVWExecSpec where
  State := PVWSimState × OTState Bool
  init := pure (s₀, {})
  handle q st :=
    ((execMachine (fot Bool).toProtocol
      (fun _ _ => pvwOTSimAtWith F desc C (pure 0) samplePK sampleCT) 0 C).handle q).run st

/-- Exact-uniform ideal `fot Bool` + `pvwOTSimIdeal` machine initialized at a fixed simulator state
`s₀`. -/
@[expose] noncomputable def pvwIdealFromInit (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (s₀ : PVWSimState) : Machine OracleSpec.empty PVWExecSpec :=
  pvwIdealFromInitWith F (d κ) C (pvwUnifExp (F.order (d κ))) (pvwUnifExp (F.order (d κ))) s₀

/-- Sampled (`F.sampleExp`) ideal `fot Bool` + `pvwOTSim` machine initialized at a fixed simulator
state `s₀`. -/
@[expose] noncomputable def pvwIdealFromInitSampled (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (C : Finset (Fin 2)) (s₀ : PVWSimState) :
    Machine OracleSpec.empty PVWExecSpec :=
  pvwIdealFromInitWith F (d κ) C (F.sampleExp κ (d κ)) (F.sampleExp κ (d κ)) s₀

/-- Typed closed step of `pvwFixedCRSMachineIdeal` (with concrete state type `PVWState`). -/
@[expose] noncomputable def pvwFixedStep (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (crs : PVWCRS) (C : Finset (Fin 2)) (q) (st : PVWState) :
    PMF (PVWExecSpec q × PVWState) :=
  Machine.closeEval (((pvwFixedCRSMachineIdeal F desc crs C).handle q).run st)

/-- Typed closed step of `pvwIdealFromInit` (with concrete state `PVWSimState × OTState Bool`). -/
@[expose] noncomputable def pvwIdealStep (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (q) (s : PVWSimState × OTState Bool) :
    PMF (PVWExecSpec q × (PVWSimState × OTState Bool)) :=
  Machine.closeEval (((pvwIdealFromInit F d κ C s.1).handle q).run s)

/-- Parameterized ideal step on a network/adversary query unfolds through `evalFotSimProg`. -/
theorem pvwIdealFromInitWith_step_inr (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (C : Finset (Fin 2)) (samplePK sampleCT : ProbComp ℕ) (s₀ : PVWSimState)
    (q : RoutedNetQ 2 (OTInput Bool) PVWFullNetQ) (stS : PVWSimState) (fSt : OTState Bool) :
    Machine.closeEval (((pvwIdealFromInitWith F desc C samplePK sampleCT s₀).handle (.inr q)).run
        (stS, fSt)) =
      (evalFotSimProg C
        (((pvwOTSimAtWith F desc C (pure 0) samplePK sampleCT).handle q).run stS) fSt).map
        fun ((reply, simState), idealState) => (reply, (simState, idealState)) :=
  Machine.closeEval_comp_handle (liftAdversary (pvwOTSimAtWith F desc C (pure 0) samplePK sampleCT))
    (corruptRouter C ((fot Bool).toProtocol 0 C)) (.inr q) stS fSt

/-- Ideal step on a network/adversary query unfolds through `evalFotSimProg`. -/
theorem pvwIdealStep_inr (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (q : RoutedNetQ 2 (OTInput Bool) PVWFullNetQ)
    (stS : PVWSimState) (fSt : OTState Bool) :
    pvwIdealStep F d κ C (.inr q) (stS, fSt) =
      (evalFotSimProg C (((pvwOTSimAtIdeal F (d κ) C).handle q).run stS) fSt).map
        fun ((reply, simState), idealState) => (reply, (simState, idealState)) :=
  pvwIdealFromInitWith_step_inr F (d κ) C _ _ stS q stS fSt

/-- Ideal step on a corrupted party's environment port is a no-op returning `none`. -/
theorem pvwIdealStep_inl_of_mem (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∈ C) (x : OTInput Bool)
    (stS : PVWSimState) (fSt : OTState Bool) :
    pvwIdealStep F d κ C (.inl (i, x)) (stS, fSt) = PMF.pure (none, (stS, fSt)) := by
  dsimp only [pvwIdealStep, pvwIdealFromInit, pvwIdealFromInitWith]
  rw [execMachine_handle_inl_of_mem (fot Bool).toProtocol _ 0 C hi x]
  exact Machine.closeEval_pure (none, (stS, fSt))

/-- Ideal step on an honest party's environment port delegates to `(fot Bool).onInput`. -/
theorem pvwIdealStep_inl_of_notMem (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∉ C) (x : OTInput Bool)
    (stS : PVWSimState) (fSt : OTState Bool) :
    pvwIdealStep F d κ C (.inl (i, x)) (stS, fSt) =
      ((fot Bool).onInput i x fSt).eval.map fun p => (p.1, (stS, p.2)) := by
  dsimp only [pvwIdealStep, pvwIdealFromInit, pvwIdealFromInitWith]
  let A : PVWAdversary := fun _ _ => pvwOTSimAtWith F (d κ) C (pure 0)
    (pvwUnifExp (F.order (d κ))) (pvwUnifExp (F.order (d κ)))
  refine (congrArg Machine.closeEval
    (execMachine_handle_inl_of_notMem (fot Bool).toProtocol A 0 C hi x (stS, fSt))).trans ?_
  rw [Machine.closeEval_map]
  exact congrArg (PMF.map _) (Machine.closeEval_sample (((fot Bool).onInput i x).run fSt))

/-- Pull simulator initialization out of an ideal execution parameterized by `(sampleInit, samplePK,
sampleCT)`. -/
theorem eval_exec_pvwIdealWith_eq_bind_init (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (κ : ℕ) (C : Finset (Fin 2)) (sampleInit samplePK sampleCT : ProbComp ℕ)
    (prog : ProbOracleComp PVWExecSpec Bool) :
    ((execMachine (fot Bool).toProtocol
        (fun _ _ => pvwOTSimAtWith F desc C sampleInit samplePK sampleCT) κ C).run prog).eval =
      (pvwOTSimAtWith F desc C sampleInit samplePK sampleCT).init.eval.bind fun s₀ =>
        ((pvwIdealFromInitWith F desc C samplePK sampleCT s₀).run prog).eval := by
  change Machine.closeEval ((execMachine (fot Bool).toProtocol _ κ C).link prog) = _
  simp only [Machine.link, execMachine, Machine.comp, liftAdversary, Machine.liftRight,
    corruptRouter, IdealFunctionality.toProtocol, fot, Machine.closeEval_bind,
    Machine.closeEval_sample, Machine.closeEval_map, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]
  refine congrArg _ (funext fun s₀ => ?_)
  let M := pvwIdealFromInitWith F desc C samplePK sampleCT s₀
  change (Machine.closeEval (M.runFrom prog ((s₀, {}) : M.State))).map Prod.fst = _
  rw [← Machine.closeEval_map]; rfl

/-- Pull simulator initialization out of the sampled (`F.sampleExp`) ideal execution. -/
theorem eval_exec_pvwIdeal_eq_bind_init (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (C : Finset (Fin 2)) (prog : ProbOracleComp PVWExecSpec Bool) :
    ((execMachine (fot Bool).toProtocol (pvwOTSim F d) κ C).run prog).eval =
      (pvwOTSimAtWith F (d κ) C (F.sampleExp κ (d κ)) (F.sampleExp κ (d κ))
        (F.sampleExp κ (d κ))).init.eval.bind fun s₀ =>
        ((pvwIdealFromInitSampled F d κ C s₀).run prog).eval :=
  eval_exec_pvwIdealWith_eq_bind_init F (d κ) κ C _ _ _ prog

/-- Pull simulator initialization out of the exact-uniform ideal execution. -/
theorem eval_exec_pvwIdeal_ideal_eq_bind_init (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (C : Finset (Fin 2)) (prog : ProbOracleComp PVWExecSpec Bool) :
    ((execMachine (fot Bool).toProtocol (pvwOTSimIdeal F d) κ C).run prog).eval =
      (pvwOTSimAtIdeal F (d κ) C).init.eval.bind fun s₀ =>
        ((pvwIdealFromInit F d κ C s₀).run prog).eval :=
  eval_exec_pvwIdealWith_eq_bind_init F (d κ) κ C _ _ _ prog

/-! ### Generic write-once pre-sampling and multi-draw `sampleExp` bounds -/

/-- Output-marginal corollary of `ProbOracleComp.runWith_simulation_of_invariant`. -/
theorem runWith_map_fst_simulation_of_invariant {Query α State State' : Type}
    {spec : Query → Type}
    (f₁ : (q : Query) → StateT State PMF (spec q))
    (f₂ : (q : Query) → StateT State' PMF (spec q))
    (relate : State → PMF State') (inv : State → Prop)
    (preserve : ∀ q s, inv s → ∀ a s', (a, s') ∈ (f₁ q s).support → inv s')
    (step : ∀ q s, inv s →
      (f₁ q s).bind (fun (a, s') => (relate s').map (a, ·)) = (relate s).bind (f₂ q))
    (prog : ProbOracleComp spec α) (s : State) (hs : inv s) :
    (ProbOracleComp.runWith f₁ prog s).map Prod.fst =
      (relate s).bind fun s' => (ProbOracleComp.runWith f₂ prog s').map Prod.fst := by
  have h := congrArg (·.map Prod.fst)
    (ProbOracleComp.runWith_simulation_of_invariant f₁ f₂ relate inv preserve step prog s hs)
  simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind, PMF.bind_const] at h
  exact h

/-- Pre-sampling coupling relation for a write-once draw tracked by `drawn : S → Bool`. -/
@[expose] noncomputable def writeOnceRelate {S R : Type} (drawn : S → Bool) (dR : PMF R)
    (s : S) : PMF (S × Option R) :=
  if drawn s then PMF.pure (s, none) else dR.map fun r => (s, some r)

/-- Eagerly pre-sampled handler corresponding to `step` once `r` is drawn upfront. Does not depend
on the draw distribution `dR`. -/
@[expose] noncomputable def writeOnceEager {Query S R : Type} {spec : Query → Type}
    (step : PMF R → (q : Query) → StateT S PMF (spec q)) (drawn : S → Bool) (r₀ : R)
    (q : Query) : StateT (S × Option R) PMF (spec q)
  | (s, some r) =>
      (step (PMF.pure r) q s).map fun p => (p.1, (p.2, if drawn p.2 then none else some r))
  | (s, none) =>
      (step (PMF.pure r₀) q s).map fun p => (p.1, (p.2, none))

/-- Generic write-once pre-sampling lemma: if `step dR` uses `dR` at most once (moving `drawn` from
`false` to `true`), then running `step dR` from `s₀` equals drawing `r ~ dR` upfront and running
the `dR`-independent eager handler `writeOnceEager step drawn r₀`. -/
theorem runWith_writeOnce_eq_bind {Query α S R : Type} {spec : Query → Type}
    (step : PMF R → (q : Query) → StateT S PMF (spec q)) (drawn : S → Bool) (r₀ : R)
    (dR : PMF R) (s₀ : S) (h₀ : drawn s₀ = false)
    (hspent : ∀ q s, drawn s = true →
      step dR q s = step (PMF.pure r₀) q s ∧
        ∀ p ∈ (step (PMF.pure r₀) q s).support, drawn p.2 = true)
    (hfresh : ∀ q s, drawn s = false →
      (step dR q s).bind (fun p => (writeOnceRelate drawn dR p.2).map (p.1, ·)) =
        dR.bind fun r => (step (PMF.pure r) q s).map fun p =>
          (p.1, (p.2, if drawn p.2 then none else some r)))
    (prog : ProbOracleComp spec α) :
    (ProbOracleComp.runWith (step dR) prog s₀).map Prod.fst =
      dR.bind fun r =>
        (ProbOracleComp.runWith (writeOnceEager step drawn r₀) prog (s₀, some r)).map Prod.fst := by
  have hsim := runWith_map_fst_simulation_of_invariant (step dR) (writeOnceEager step drawn r₀)
    (writeOnceRelate drawn dR) (fun _ => True) (fun _ _ _ _ _ _ => trivial) (fun q s _ => by
      cases hd : drawn s with
      | true =>
        obtain ⟨heq, hsupp⟩ := hspent q s hd
        rw [heq]
        simp only [writeOnceRelate, writeOnceEager, hd, ↓reduceIte, PMF.pure_bind,
          ← PMF.bind_pure_comp]
        refine PMF.bind_congr_on_support _ _ _ fun p hp => ?_
        simp only [hsupp p hp, ↓reduceIte, PMF.pure_bind, Function.comp_def]
      | false =>
        simp only [writeOnceRelate, hd, Bool.false_eq_true, ↓reduceIte, PMF.bind_map]
        exact hfresh q s hd) prog s₀ trivial
  rw [hsim]
  simp only [writeOnceRelate, h₀, Bool.false_eq_true, ↓reduceIte, PMF.bind_map]
  rfl

/-- Fresh-step helper: a `dR`-independent transition preserving `drawn = false` commutes with
`writeOnceRelate`. -/
theorem writeOnce_fresh_const {α S R : Type} {drawn : S → Bool} {dR : PMF R}
    (m : PMF (α × S)) (hm : ∀ p ∈ m.support, drawn p.2 = false) :
    m.bind (fun p => (writeOnceRelate drawn dR p.2).map (p.1, ·)) =
      dR.bind fun r => m.map fun p => (p.1, (p.2, if drawn p.2 then none else some r)) := by
  have h1 : m.bind (fun p => (writeOnceRelate drawn dR p.2).map (p.1, ·)) =
      m.bind fun p => dR.bind fun r => PMF.pure (p.1, (p.2, some r)) := by
    refine PMF.bind_congr_on_support _ _ _ fun p hp => ?_
    simp only [writeOnceRelate, hm p hp, Bool.false_eq_true, ↓reduceIte,
      ← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  have h2 : dR.bind (fun r => m.map fun p => (p.1, (p.2, if drawn p.2 then none else some r))) =
      dR.bind fun r => m.bind fun p => PMF.pure (p.1, (p.2, some r)) := by
    refine congrArg dR.bind (funext fun r => ?_)
    rw [← PMF.bind_pure_comp]
    refine PMF.bind_congr_on_support _ _ _ fun p hp => ?_
    simp only [hm p hp, Bool.false_eq_true, ↓reduceIte, Function.comp_def]
  rw [h1, h2, PMF.bind_comm]

/-- Fresh-step helper: a single `dR`-draw step setting `drawn = true` commutes with
`writeOnceRelate`. -/
theorem writeOnce_fresh_draw {α S R : Type} {drawn : S → Bool} {dR : PMF R}
    (k : R → PMF (α × S)) (hk : ∀ r, ∀ p ∈ (k r).support, drawn p.2 = true) :
    (dR.bind k).bind (fun p => (writeOnceRelate drawn dR p.2).map (p.1, ·)) =
      dR.bind fun r => (k r).map fun p => (p.1, (p.2, if drawn p.2 then none else some r)) := by
  rw [PMF.bind_bind]
  refine congrArg dR.bind (funext fun r => ?_)
  rw [← PMF.bind_pure_comp]
  refine PMF.bind_congr_on_support _ _ _ fun p hp => ?_
  simp only [writeOnceRelate, hk r p hp, ↓reduceIte, PMF.pure_map, Function.comp_def]

/-- Fresh-step helper: compounding an independent draw `m` before a `dR`-step preserves the
`writeOnceRelate` commutation equation. -/
theorem writeOnce_fresh_bind {α β S R : Type} {drawn : S → Bool} {dR : PMF R}
    (m : PMF β) (sub : PMF R → β → PMF (α × S))
    (hsub : ∀ w,
      (sub dR w).bind (fun p => (writeOnceRelate drawn dR p.2).map (p.1, ·)) =
        dR.bind fun r => (sub (PMF.pure r) w).map fun p =>
          (p.1, (p.2, if drawn p.2 then none else some r))) :
    (m.bind (sub dR)).bind (fun p => (writeOnceRelate drawn dR p.2).map (p.1, ·)) =
      dR.bind fun r => (m.bind (sub (PMF.pure r))).map fun p =>
        (p.1, (p.2, if drawn p.2 then none else some r)) := by
  rw [PMF.bind_bind]
  simp_rw [hsub, PMF.map_bind]
  exact PMF.bind_comm m dR _

/-- Modular residue law of `F.sampleExp κ desc` in `ZMod (F.order desc)`. -/
@[expose] noncomputable def sampleExpLaw (F : PrimeOrderGroupFamily) (κ : ℕ) (desc : F.Desc) :
    PMF (ZMod (F.order desc)) :=
  (F.sampleExp κ desc).eval.map (Nat.cast : ℕ → ZMod (F.order desc))

/-- Product law of two independent draws from `dE`. -/
@[expose] noncomputable def pmfPair {α : Type} (dE : PMF α) : PMF (α × α) :=
  dE.bind fun a => dE.map fun b => (a, b)

/-- Product law of four independent draws from `dE`. -/
@[expose] noncomputable def pmfQuad {α : Type} (dE : PMF α) : PMF ((α × α) × (α × α)) :=
  pmfPair (pmfPair dE)

/-- Replacing one `sampleExpLaw` draw by uniform `ZMod q` costs at most `1 / 2 ^ κ`. -/
theorem advantage_bind_sampleExpLaw_le (F : PrimeOrderGroupFamily) (κ : ℕ) (desc : F.Desc)
    (k : ZMod (F.order desc) → Game) :
    Game.advantage ((sampleExpLaw F κ desc).bind k)
      ((PMF.uniformOfFintype (ZMod (F.order desc))).bind k) ≤ 1 / 2 ^ κ := by
  simpa only [sampleExpLaw, PMF.bind_map, Function.comp_def] using
    F.advantage_bind_sampleExp_le κ desc k

/-- Replacing two independent `sampleExpLaw` draws (`pmfPair`) by uniform `ZMod q` costs at most
`2 / 2 ^ κ`. -/
theorem advantage_bind_pmfPair_sampleExpLaw_le (F : PrimeOrderGroupFamily) (κ : ℕ) (desc : F.Desc)
    (k : ZMod (F.order desc) × ZMod (F.order desc) → Game) :
    Game.advantage ((pmfPair (sampleExpLaw F κ desc)).bind k)
      ((pmfPair (PMF.uniformOfFintype (ZMod (F.order desc)))).bind k) ≤ 2 / 2 ^ κ := by
  simpa only [pmfPair, sampleExpLaw, PMF.bind_bind, PMF.bind_map, Function.comp_def] using
    F.advantage_bind_sampleExp_pair_le κ desc (fun a b => k (a, b))

/-- Replacing four independent `sampleExpLaw` draws (`pmfQuad`) by uniform `ZMod q` costs at most
`4 / 2 ^ κ`. -/
theorem advantage_bind_pmfQuad_sampleExpLaw_le (F : PrimeOrderGroupFamily) (κ : ℕ) (desc : F.Desc)
    (k : (ZMod (F.order desc) × ZMod (F.order desc)) ×
      (ZMod (F.order desc) × ZMod (F.order desc)) → Game) :
    Game.advantage ((pmfQuad (sampleExpLaw F κ desc)).bind k)
      ((pmfQuad (PMF.uniformOfFintype (ZMod (F.order desc)))).bind k) ≤ 4 / 2 ^ κ := by
  let dS := pmfPair (sampleExpLaw F κ desc)
  let dU := pmfPair (PMF.uniformOfFintype (ZMod (F.order desc)))
  have h1 : Game.advantage (dS.bind fun x => dS.bind fun y => k (x, y))
      (dU.bind fun x => dS.bind fun y => k (x, y)) ≤ 2 / 2 ^ κ :=
    advantage_bind_pmfPair_sampleExpLaw_le F κ desc (fun x => dS.bind fun y => k (x, y))
  have h2 : Game.advantage (dU.bind fun x => dS.bind fun y => k (x, y))
      (dU.bind fun x => dU.bind fun y => k (x, y)) ≤ 2 / 2 ^ κ :=
    Game.advantage_bind_le_nnreal dU _ _ fun x =>
      advantage_bind_pmfPair_sampleExpLaw_le F κ desc (fun y => k (x, y))
  have htri := (Game.advantage_triangle _ (dU.bind fun x => dS.bind fun y => k (x, y)) _).trans
    (add_le_add h1 h2)
  have hadd : (2 : ℝ≥0) / 2 ^ κ + 2 / 2 ^ κ = 4 / 2 ^ κ := by rw [← add_div]; norm_num
  have hL : (pmfQuad (sampleExpLaw F κ desc)).bind k =
      dS.bind fun x => dS.bind fun y => k (x, y) := by
    simp only [pmfQuad, pmfPair, dS, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  have hR : (pmfQuad (PMF.uniformOfFintype (ZMod (F.order desc)))).bind k =
      dU.bind fun x => dU.bind fun y => k (x, y) := by
    simp only [pmfQuad, pmfPair, dU, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  rw [hL, hR, ← hadd]; exact htri

/-- Evaluation law of `pvwSampleEncPairWith` when `sampleE.eval = dE.map ZMod.val`. -/
theorem eval_pvwSampleEncPairWith (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : PVWCRS) (pk : PVWRecvMsg) (msgs : OTMessages Bool) (sampleE : ProbComp ℕ)
    (dE : PMF (ZMod (F.order desc))) (hE : sampleE.eval = dE.map ZMod.val) :
    (pvwSampleEncPairWith F desc crs pk msgs sampleE).eval =
      (pmfQuad dE).map fun ((s₀, t₀), (s₁, t₁)) =>
        pvwEncryptPair F desc crs pk s₀.val t₀.val s₁.val t₁.val msgs := by
  simp only [pvwSampleEncPairWith, pmfQuad, pmfPair, ProbComp.eval_bind, ProbComp.eval_pure, hE,
    PMF.bind_bind, PMF.pure_bind, Function.comp_def, ← PMF.bind_pure_comp]

/-! ### Statistical bridge for `pvwFixedCRSMachine` -/

/-- Single-step PMF handler for `pvwFixedCRSMachineWith` parameterized by modular draw laws `dR`
and `dCT`. -/
@[expose] noncomputable def pvwFixedStepPMF (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (crs : PVWCRS) (C : Finset (Fin 2)) (dR : PMF (ZMod (F.order desc)))
    (dCT : PMF ((ZMod (F.order desc) × ZMod (F.order desc)) ×
      (ZMod (F.order desc) × ZMod (F.order desc)))) :
    (q : (Fin 2 × OTInput Bool) ⊕ RoutedNetQ 2 (OTInput Bool) PVWFullNetQ) →
      StateT PVWState PMF (PVWExecSpec q) := fun q st =>
  let B := pvwElemLenBound F.toPrimeOrderGroupFamily desc
  let crs' := pvwClampCRS B crs
  match q with
  | .inl (i, x) =>
    if i ∈ C then PMF.pure (none, st)
    else if i = 0 then
      match x, st.senderMsgs with
      | .send msgs, none => PMF.pure (none, { st with senderMsgs := some msgs })
      | _, _ => PMF.pure (none, st)
    else match x with
      | .choose b => match st.recvChoice with
        | none => dR.map fun r =>
            let pk := pvwChoosePK F.toPrimeOrderGroupFamily desc crs' b r.val
            (none, { st with recvChoice := some ⟨b, r.val, pk⟩ })
        | some _ => PMF.pure (none, st)
      | .query => PMF.pure (st.recvOut, st)
      | .send _ => PMF.pure (none, st)
  | .inr (.inl _) => PMF.pure (.inl none, st)
  | .inr (.inr (.inl .readPK)) =>
    PMF.pure (.inr (.inl (.pk (if (1 : Fin 2) ∈ C then none
      else st.recvChoice.map fun rc => pvwClampRecvMsg B rc.pk))), st)
  | .inr (.inr (.inl (.deliverPK pk))) =>
    if (0 : Fin 2) ∈ C then PMF.pure (.inr (.inl .ack), st)
    else match st.senderMsgs, st.senderCT with
    | some msgs, none =>
      let ok : Bool := if (1 : Fin 2) ∈ C then F.isElem (desc, pk.a) && F.isElem (desc, pk.b)
        else st.recvChoice.map (·.pk) == some pk
      if ok then dCT.map fun ((s₀, t₀), (s₁, t₁)) =>
        let ct := pvwEncryptPair F.toPrimeOrderGroupFamily desc crs' pk
          s₀.val t₀.val s₁.val t₁.val msgs
        (.inr (.inl .ack), { st with senderCT := some (pvwClampSendMsg B ct) })
      else PMF.pure (.inr (.inl .ack), st)
    | _, _ => PMF.pure (.inr (.inl .ack), st)
  | .inr (.inr (.inl .readCT)) =>
    PMF.pure (.inr (.inl (.ct (if (0 : Fin 2) ∈ C then none
      else st.senderCT.map (pvwClampSendMsg B)))), st)
  | .inr (.inr (.inl (.deliverCT ct))) =>
    if (1 : Fin 2) ∈ C then PMF.pure (.inr (.inl .ack), st)
    else match st.recvOut, st.recvChoice with
    | none, some rc =>
      if decide ((0 : Fin 2) ∈ C) || (st.senderCT == some ct) then
        let m := pvwDecrypt F.toPrimeOrderGroupFamily desc rc.bit rc.rand ct
        PMF.pure (.inr (.inl .ack), { st with recvOut := some (.delivered m) })
      else PMF.pure (.inr (.inl .ack), st)
    | _, _ => PMF.pure (.inr (.inl .ack), st)
  | .inr (.inr (.inl .abort)) =>
    if (1 : Fin 2) ∈ C then PMF.pure (.inr (.inl .ack), st)
    else match st.recvOut with
    | none => PMF.pure (.inr (.inl .ack), { st with recvOut := some .aborted })
    | some _ => PMF.pure (.inr (.inl .ack), st)
  | .inr (.inr (.inr (.inl (i, ())))) =>
    PMF.pure (.inr (.inr (.inl (if i ∈ C then some crs' else none))), st)
  | .inr (.inr (.inr (.inr ()))) => PMF.pure (.inr (.inr (.inr crs')), st)

/-- Closed step of `pvwFixedCRSMachineWith` equals `pvwFixedStepPMF`. -/
theorem closeEval_pvwFixedCRSMachineWith_eq (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (crs : PVWCRS) (C : Finset (Fin 2)) (sampleR sampleCT : ProbComp ℕ)
    (dR dCT : PMF (ZMod (F.order desc)))
    (hR : sampleR.eval = dR.map ZMod.val) (hCT : sampleCT.eval = dCT.map ZMod.val) (q)
    (st : PVWState) :
    Machine.closeEval (((pvwFixedCRSMachineWith F desc crs C sampleR sampleCT).handle q).run st) =
      pvwFixedStepPMF F desc crs C dR (pmfQuad dCT) q st := by
  rcases q with ⟨i, x⟩ | _ | (⟨⟩ | pk | ⟨⟩ | ct | ⟨⟩) | ⟨i, ⟨⟩⟩ | ⟨⟩
  · dsimp only [pvwFixedCRSMachineWith, pvwFixedStepPMF, StateT.run]
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte, Machine.closeEval_pure]
    · by_cases h0 : i = 0
      · subst h0; cases x <;> cases st.senderMsgs <;>
          simp only [hi, ↓reduceIte, Machine.closeEval_pure]
      · simp only [hi, h0, ↓reduceIte]
        cases x with
        | choose b => cases st.recvChoice with
          | none =>
            simp only [Machine.closeEval_bind, Machine.closeEval_sample, Machine.closeEval_pure,
              hR, PMF.bind_bind, PMF.pure_bind, ← PMF.bind_pure_comp,
              Function.comp_def, Nat.mod_eq_of_lt (ZMod.val_lt _)]
          | some _ => exact Machine.closeEval_pure _
        | query | send _ => exact Machine.closeEval_pure _
  · exact Machine.closeEval_pure _
  · exact Machine.closeEval_pure _
  · dsimp only [pvwFixedCRSMachineWith, pvwFixedStepPMF, StateT.run]
    by_cases h0 : (0 : Fin 2) ∈ C
    · simp only [h0, ↓reduceIte, Machine.closeEval_pure]
    · simp only [h0, ↓reduceIte]
      cases st.senderMsgs <;> cases st.senderCT <;> try exact Machine.closeEval_pure _
      by_cases hok : (if (1 : Fin 2) ∈ C then F.isElem (desc, pk.a) && F.isElem (desc, pk.b)
          else st.recvChoice.map (·.pk) == some pk) = true
      · simp only [hok, ↓reduceIte, Machine.closeEval_bind, Machine.closeEval_sample,
          Machine.closeEval_pure,
          eval_pvwSampleEncPairWith F.toPrimeOrderGroupFamily desc _ _ _ sampleCT dCT hCT,
          PMF.bind_bind, PMF.pure_bind, ← PMF.bind_pure_comp, Function.comp_def]
      · simp only [hok, Bool.false_eq_true, ↓reduceIte, Machine.closeEval_pure]
  · exact Machine.closeEval_pure _
  · dsimp only [pvwFixedCRSMachineWith, pvwFixedStepPMF, StateT.run]
    by_cases h1 : (1 : Fin 2) ∈ C
    · simp only [h1, ↓reduceIte, Machine.closeEval_pure]
    · simp only [h1, ↓reduceIte]
      cases st.recvOut <;> cases st.recvChoice <;> try exact Machine.closeEval_pure _
      split_ifs <;> exact Machine.closeEval_pure _
  · dsimp only [pvwFixedCRSMachineWith, pvwFixedStepPMF, StateT.run]
    by_cases h1 : (1 : Fin 2) ∈ C
    · simp only [h1, ↓reduceIte, Machine.closeEval_pure]
    · simp only [h1, ↓reduceIte]; cases st.recvOut <;> exact Machine.closeEval_pure _
  · exact Machine.closeEval_pure _
  · exact Machine.closeEval_pure _

private theorem writeOnce_fresh_map {α β S R : Type} {drawn : S → Bool} {dR : PMF R}
    (m : PMF β) (f : β → α × S) (hf : ∀ x, drawn (f x).2 = false) :
    (m.map f).bind (fun p => (writeOnceRelate drawn dR p.2).map (p.1, ·)) =
      dR.bind fun r => (m.map f).map fun p => (p.1, (p.2, if drawn p.2 then none else some r)) :=
  writeOnce_fresh_const (m.map f) fun p hp => by
    rw [PMF.mem_support_map_iff] at hp; rcases hp with ⟨x, _, rfl⟩; exact hf x

/-- Fresh-step helper for a deterministic `PMF.pure` transition preserving `drawn = false`. -/
theorem writeOnce_fresh_pure {α S R : Type} (drawn : S → Bool) {dR : PMF R}
    (a : α) {s : S} (hs : drawn s = false) :
    (PMF.pure (a, s)).bind (fun p => (writeOnceRelate drawn dR p.2).map (p.1, ·)) =
      dR.bind fun r => (PMF.pure (a, s)).map fun p =>
        (p.1, (p.2, if drawn p.2 then none else some r)) :=
  writeOnce_fresh_const (PMF.pure (a, s)) fun p hp => by
    rw [PMF.mem_support_pure_iff] at hp; subst hp; exact hs

private theorem support_map_drawn {α β S : Type} (drawn : S → Bool) {m : PMF β} {f : β → α × S}
    (hf : ∀ x, drawn (f x).2 = true) : ∀ p ∈ (m.map f).support, drawn p.2 = true :=
  fun p hp => by rw [PMF.mem_support_map_iff] at hp; rcases hp with ⟨x, _, rfl⟩; exact hf x

private theorem pvwFixedStepPMF_recv_spent (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (crs : PVWCRS) (C : Finset (Fin 2)) (dR : PMF (ZMod (F.order desc)))
    (dCT : PMF ((ZMod (F.order desc) × ZMod (F.order desc)) ×
      (ZMod (F.order desc) × ZMod (F.order desc))))
    (q) (s : PVWState) (hs : s.recvChoice.isSome = true) :
    pvwFixedStepPMF F desc crs C dR dCT q s = pvwFixedStepPMF F desc crs C (PMF.pure 0) dCT q s ∧
      ∀ p ∈ (pvwFixedStepPMF F desc crs C (PMF.pure 0) dCT q s).support,
        p.2.recvChoice.isSome = true := by
  rcases q with ⟨i, x⟩ | _ | (⟨⟩ | pk | ⟨⟩ | ct | ⟨⟩) | ⟨i, ⟨⟩⟩ | ⟨⟩
  · dsimp only [pvwFixedStepPMF]
    by_cases hi : i ∈ C
    · simp [hi, hs]
    · by_cases h0 : i = 0
      · subst h0; cases x <;> cases s.senderMsgs <;> simp [hi, hs]
      · cases x <;> cases hrc : s.recvChoice <;> simp_all
  · simp [pvwFixedStepPMF, hs]
  · simp [pvwFixedStepPMF, hs]
  · dsimp only [pvwFixedStepPMF]
    by_cases h0 : (0 : Fin 2) ∈ C
    · simp [h0, hs]
    · simp only [h0, ↓reduceIte]
      cases s.senderMsgs with
      | none => simp [hs]
      | some msgs =>
        cases s.senderCT with
        | some _ => simp [hs]
        | none =>
          dsimp only
          by_cases hok : (if (1 : Fin 2) ∈ C then F.isElem (desc, pk.a) && F.isElem (desc, pk.b)
              else s.recvChoice.map (·.pk) == some pk) = true
          · simp only [hok, ↓reduceIte]
            exact ⟨trivial, support_map_drawn (fun x : PVWState => x.recvChoice.isSome) fun _ => hs⟩
          · simp [hok, hs]
  · simp [pvwFixedStepPMF, hs]
  · dsimp only [pvwFixedStepPMF]
    by_cases h1 : (1 : Fin 2) ∈ C
    · simp [h1, hs]
    · cases s.recvOut <;> cases s.recvChoice <;> simp [h1, hs]
      split_ifs <;> simp [hs]
  · dsimp only [pvwFixedStepPMF]
    by_cases h1 : (1 : Fin 2) ∈ C
    · simp [h1, hs]
    · cases s.recvOut <;> simp [h1, hs]
  · simp [pvwFixedStepPMF, hs]
  · simp [pvwFixedStepPMF, hs]

private theorem pvwFixedStepPMF_recv_fresh (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (crs : PVWCRS) (C : Finset (Fin 2)) (dR : PMF (ZMod (F.order desc)))
    (dCT : PMF ((ZMod (F.order desc) × ZMod (F.order desc)) ×
      (ZMod (F.order desc) × ZMod (F.order desc))))
    (q) (s : PVWState) (hs : s.recvChoice.isSome = false) :
    (pvwFixedStepPMF F desc crs C dR dCT q s).bind
        (fun p => (writeOnceRelate (fun s : PVWState => s.recvChoice.isSome) dR p.2).map (p.1, ·)) =
      dR.bind fun r => (pvwFixedStepPMF F desc crs C (PMF.pure r) dCT q s).map fun p =>
        (p.1, (p.2, if p.2.recvChoice.isSome then none else some r)) := by
  have hnone : s.recvChoice = none :=
    Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hs)
  rcases q with ⟨i, x⟩ | _ | (⟨⟩ | pk | ⟨⟩ | ct | ⟨⟩) | ⟨i, ⟨⟩⟩ | ⟨⟩
  · dsimp only [pvwFixedStepPMF]
    by_cases hi : i ∈ C
    · simpa only [hi, ↓reduceIte] using writeOnce_fresh_const (PMF.pure (none, s)) (by simp [hnone])
    · by_cases h0 : i = 0
      · subst h0; cases x <;> cases s.senderMsgs <;>
          simpa only [hi, ↓reduceIte] using writeOnce_fresh_const (PMF.pure _) (by simp [hnone])
      · simp only [hi, h0, ↓reduceIte]
        cases x with
        | choose b =>
          simp only [hnone, ← PMF.bind_pure_comp, PMF.pure_bind]
          exact writeOnce_fresh_draw (fun r => PMF.pure _) (by simp)
        | query | send _ => exact writeOnce_fresh_const (PMF.pure _) (by simp [hnone])
  · exact writeOnce_fresh_const (PMF.pure _) (by simp [hnone])
  · exact writeOnce_fresh_const (PMF.pure _) (by simp [hnone])
  · dsimp only [pvwFixedStepPMF]
    by_cases h0 : (0 : Fin 2) ∈ C
    · simpa only [h0, ↓reduceIte] using writeOnce_fresh_const (PMF.pure _) (by simp [hnone])
    · simp only [h0, ↓reduceIte]
      cases s.senderMsgs <;> cases s.senderCT <;> dsimp only <;>
        try exact writeOnce_fresh_const (PMF.pure _) (by simp [hnone])
      by_cases hok : (if (1 : Fin 2) ∈ C then F.isElem (desc, pk.a) && F.isElem (desc, pk.b)
          else s.recvChoice.map (·.pk) == some pk) = true
      · simp only [hok, ↓reduceIte]
        exact writeOnce_fresh_const _ fun p hp => by
          rw [PMF.mem_support_map_iff] at hp; rcases hp with ⟨_, _, rfl⟩; exact hs
      · simpa only [hok, Bool.false_eq_true, ↓reduceIte] using
          writeOnce_fresh_const (PMF.pure _) (by simp [hnone])
  · exact writeOnce_fresh_const (PMF.pure _) (by simp [hnone])
  · dsimp only [pvwFixedStepPMF]
    by_cases h1 : (1 : Fin 2) ∈ C
    · simpa only [h1, ↓reduceIte] using writeOnce_fresh_const (PMF.pure _) (by simp [hnone])
    · simp only [h1, hnone, ↓reduceIte]
      cases s.recvOut <;> exact writeOnce_fresh_const (PMF.pure _) (by simp [hnone])
  · dsimp only [pvwFixedStepPMF]
    by_cases h1 : (1 : Fin 2) ∈ C
    · simpa only [h1, ↓reduceIte] using writeOnce_fresh_const (PMF.pure _) (by simp [hnone])
    · simp only [h1, ↓reduceIte]
      cases s.recvOut <;> exact writeOnce_fresh_const (PMF.pure _) (by simp [hnone])
  · exact writeOnce_fresh_const (PMF.pure _) (by simp [hnone])
  · exact writeOnce_fresh_const (PMF.pure _) (by simp [hnone])

private theorem pvwFixedStepPMF_writeOnce_recv (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (crs : PVWCRS) (C : Finset (Fin 2)) (dR : PMF (ZMod (F.order desc)))
    (dCT : PMF ((ZMod (F.order desc) × ZMod (F.order desc)) ×
      (ZMod (F.order desc) × ZMod (F.order desc)))) (prog : ProbOracleComp PVWExecSpec Bool) :
    (ProbOracleComp.runWith (pvwFixedStepPMF F desc crs C dR dCT) prog {}).map Prod.fst =
      dR.bind fun r =>
        (ProbOracleComp.runWith
          (writeOnceEager (fun d => pvwFixedStepPMF F desc crs C d dCT)
            (fun s => s.recvChoice.isSome) 0) prog ({}, some r)).map Prod.fst :=
  runWith_writeOnce_eq_bind (fun d => pvwFixedStepPMF F desc crs C d dCT)
    (fun s => s.recvChoice.isSome) 0 dR {} rfl
    (pvwFixedStepPMF_recv_spent F desc crs C dR dCT)
    (pvwFixedStepPMF_recv_fresh F desc crs C dR dCT) prog

private theorem pvwFixedStepPMF_ct_spent (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (crs : PVWCRS) (C : Finset (Fin 2)) (dR : PMF (ZMod (F.order desc)))
    (dCT : PMF ((ZMod (F.order desc) × ZMod (F.order desc)) ×
      (ZMod (F.order desc) × ZMod (F.order desc))))
    (q) (s : PVWState) (hs : s.senderCT.isSome = true) :
    pvwFixedStepPMF F desc crs C dR dCT q s =
        pvwFixedStepPMF F desc crs C dR (PMF.pure ((0, 0), (0, 0))) q s ∧
      ∀ p ∈ (pvwFixedStepPMF F desc crs C dR (PMF.pure ((0, 0), (0, 0))) q s).support,
        p.2.senderCT.isSome = true := by
  rcases q with ⟨i, x⟩ | _ | (⟨⟩ | pk | ⟨⟩ | ct | ⟨⟩) | ⟨i, ⟨⟩⟩ | ⟨⟩
  · dsimp only [pvwFixedStepPMF]
    by_cases hi : i ∈ C
    · simp [hi, hs]
    · by_cases h0 : i = 0
      · subst h0; cases x <;> cases s.senderMsgs <;> simp [hi, hs]
      · cases x <;> cases s.recvChoice <;> simp [hi, h0, hs]
  · simp [pvwFixedStepPMF, hs]
  · simp [pvwFixedStepPMF, hs]
  · dsimp only [pvwFixedStepPMF]
    by_cases h0 : (0 : Fin 2) ∈ C
    · simp [h0, hs]
    · cases s.senderMsgs <;> cases hct : s.senderCT <;> simp_all
  · simp [pvwFixedStepPMF, hs]
  · dsimp only [pvwFixedStepPMF]
    by_cases h1 : (1 : Fin 2) ∈ C
    · simp [h1, hs]
    · cases s.recvOut <;> cases s.recvChoice <;> simp [h1, hs]
      split_ifs <;> simp [hs]
  · dsimp only [pvwFixedStepPMF]
    by_cases h1 : (1 : Fin 2) ∈ C
    · simp [h1, hs]
    · cases s.recvOut <;> simp [h1, hs]
  · simp [pvwFixedStepPMF, hs]
  · simp [pvwFixedStepPMF, hs]

private theorem pvwFixedStepPMF_ct_fresh (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (crs : PVWCRS) (C : Finset (Fin 2)) (dR : PMF (ZMod (F.order desc)))
    (dCT : PMF ((ZMod (F.order desc) × ZMod (F.order desc)) ×
      (ZMod (F.order desc) × ZMod (F.order desc))))
    (q) (s : PVWState) (hs : s.senderCT.isSome = false) :
    (pvwFixedStepPMF F desc crs C dR dCT q s).bind
        (fun p => (writeOnceRelate (fun s : PVWState => s.senderCT.isSome) dCT p.2).map (p.1, ·)) =
      dCT.bind fun r => (pvwFixedStepPMF F desc crs C dR (PMF.pure r) q s).map fun p =>
        (p.1, (p.2, if p.2.senderCT.isSome then none else some r)) := by
  have hnone : s.senderCT = none := Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hs)
  rcases q with ⟨i, x⟩ | _ | (⟨⟩ | pk | ⟨⟩ | ct | ⟨⟩) | ⟨i, ⟨⟩⟩ | ⟨⟩
  · dsimp only [pvwFixedStepPMF]
    by_cases hi : i ∈ C
    · simpa only [hi, ↓reduceIte] using writeOnce_fresh_const (PMF.pure _) (by simp [hnone])
    · by_cases h0 : i = 0
      · subst h0; cases x <;> cases s.senderMsgs <;>
          simpa only [hi, ↓reduceIte] using writeOnce_fresh_const (PMF.pure _) (by simp [hnone])
      · simp only [hi, h0, ↓reduceIte]
        cases x with
        | choose b => cases s.recvChoice with
          | none =>
            exact writeOnce_fresh_const _ fun p hp => by
              rw [PMF.mem_support_map_iff] at hp; rcases hp with ⟨_, _, rfl⟩; exact hs
          | some _ => exact writeOnce_fresh_const (PMF.pure _) (by simp [hnone])
        | query | send _ => exact writeOnce_fresh_const (PMF.pure _) (by simp [hnone])
  · exact writeOnce_fresh_const (PMF.pure _) (by simp [hnone])
  · exact writeOnce_fresh_const (PMF.pure _) (by simp [hnone])
  · dsimp only [pvwFixedStepPMF]
    by_cases h0 : (0 : Fin 2) ∈ C
    · simpa only [h0, ↓reduceIte] using writeOnce_fresh_const (PMF.pure _) (by simp [hnone])
    · simp only [h0, hnone, ↓reduceIte]
      cases s.senderMsgs with
      | none => exact writeOnce_fresh_const (PMF.pure _) (by simp [hnone])
      | some msgs =>
        by_cases hok : (if (1 : Fin 2) ∈ C then F.isElem (desc, pk.a) && F.isElem (desc, pk.b)
            else s.recvChoice.map (·.pk) == some pk) = true
        · simp only [hok, ↓reduceIte, ← PMF.bind_pure_comp, PMF.pure_bind]
          exact writeOnce_fresh_draw (fun r => PMF.pure _) (by simp)
        · simpa only [hok, Bool.false_eq_true, ↓reduceIte] using
            writeOnce_fresh_const (PMF.pure _) (by simp [hnone])
  · exact writeOnce_fresh_const (PMF.pure _) (by simp [hnone])
  · dsimp only [pvwFixedStepPMF]
    by_cases h1 : (1 : Fin 2) ∈ C
    · simpa only [h1, ↓reduceIte] using writeOnce_fresh_const (PMF.pure _) (by simp [hnone])
    · simp only [h1, ↓reduceIte]
      cases s.recvOut <;> cases s.recvChoice <;>
        try exact writeOnce_fresh_const (PMF.pure _) (by simp [hnone])
      split_ifs <;> exact writeOnce_fresh_const (PMF.pure _) (by simp [hnone])
  · dsimp only [pvwFixedStepPMF]
    by_cases h1 : (1 : Fin 2) ∈ C
    · simpa only [h1, ↓reduceIte] using writeOnce_fresh_const (PMF.pure _) (by simp [hnone])
    · simp only [h1, ↓reduceIte]
      cases s.recvOut <;> exact writeOnce_fresh_const (PMF.pure _) (by simp [hnone])
  · exact writeOnce_fresh_const (PMF.pure _) (by simp [hnone])
  · exact writeOnce_fresh_const (PMF.pure _) (by simp [hnone])

private theorem pvwFixedStepPMF_writeOnce_ct (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (crs : PVWCRS) (C : Finset (Fin 2)) (dR : PMF (ZMod (F.order desc)))
    (dCT : PMF ((ZMod (F.order desc) × ZMod (F.order desc)) ×
      (ZMod (F.order desc) × ZMod (F.order desc)))) (prog : ProbOracleComp PVWExecSpec Bool) :
    (ProbOracleComp.runWith (pvwFixedStepPMF F desc crs C dR dCT) prog {}).map Prod.fst =
      dCT.bind fun r =>
        (ProbOracleComp.runWith
          (writeOnceEager (fun d => pvwFixedStepPMF F desc crs C dR d)
            (fun s => s.senderCT.isSome) ((0, 0), (0, 0))) prog ({}, some r)).map Prod.fst :=
  runWith_writeOnce_eq_bind (fun d => pvwFixedStepPMF F desc crs C dR d)
    (fun s => s.senderCT.isSome) ((0, 0), (0, 0)) dCT {} rfl
    (pvwFixedStepPMF_ct_spent F desc crs C dR dCT)
    (pvwFixedStepPMF_ct_fresh F desc crs C dR dCT) prog

/-- Statistical distance between `pvwFixedCRSMachine` (`F.sampleExp`) and `pvwFixedCRSMachineIdeal`
(`pvwUnifExp`): `0` for `C = {0, 1}`, `≤ 1 / 2 ^ κ` for `C = {0}`, `≤ 4 / 2 ^ κ` for `C = {1}`,
and `≤ 5 / 2 ^ κ` for `C = ∅`. -/
theorem advantage_pvwFixedCRSMachine_ideal_le (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (crs : PVWCRS) (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp PVWExecSpec Bool) :
    Game.advantage ((pvwFixedCRSMachine F desc crs κ C).run prog).eval
      ((pvwFixedCRSMachineIdeal F desc crs C).run prog).eval ≤
      (if (1 : Fin 2) ∈ C then (0 : ℝ≥0) else 1 / 2 ^ κ) +
      (if (0 : Fin 2) ∈ C then (0 : ℝ≥0) else 4 / 2 ^ κ) := by
  let Fp := F.toPrimeOrderGroupFamily
  let dS := sampleExpLaw Fp κ desc
  let dU := PMF.uniformOfFintype (ZMod (F.order desc))
  have h1 : ((pvwFixedCRSMachine F desc crs κ C).run prog).eval =
      (ProbOracleComp.runWith (pvwFixedStepPMF F desc crs C dS (pmfQuad dS)) prog {}).map
        Prod.fst := by
    rw [SSP.eval_run_eq_runWith_of_pure_init _ ({} : PVWState) (ProbComp.eval_pure _)]
    have hf : (fun q st => Machine.closeEval (((pvwFixedCRSMachine F desc crs κ C).handle q).run
        st)) = pvwFixedStepPMF F desc crs C dS (pmfQuad dS) :=
      funext fun q => funext fun st =>
        closeEval_pvwFixedCRSMachineWith_eq F desc crs C _ _ dS dS
          (eval_sampleExp_eq_map_val Fp κ desc) (eval_sampleExp_eq_map_val Fp κ desc) q st
    rw [hf]; rfl
  have h2 : ((pvwFixedCRSMachineIdeal F desc crs C).run prog).eval =
      (ProbOracleComp.runWith (pvwFixedStepPMF F desc crs C dU (pmfQuad dU)) prog {}).map
        Prod.fst := by
    rw [SSP.eval_run_eq_runWith_of_pure_init _ ({} : PVWState) (ProbComp.eval_pure _)]
    have hU : (pvwUnifExp (F.order desc)).eval = dU.map ZMod.val :=
      (PMF.bind_pure _).symm.trans
        ((bind_eval_pvwUnifExp (F.order desc) PMF.pure).trans (PMF.bind_pure_comp ZMod.val dU))
    have hf : (fun q st => Machine.closeEval (((pvwFixedCRSMachineIdeal F desc crs C).handle q).run
        st)) = pvwFixedStepPMF F desc crs C dU (pmfQuad dU) :=
      funext fun q => funext fun st =>
        closeEval_pvwFixedCRSMachineWith_eq F desc crs C _ _ dU dU hU hU q st
    rw [hf]; rfl
  rw [h1, h2]
  refine (Game.advantage_triangle _
    ((ProbOracleComp.runWith (pvwFixedStepPMF F desc crs C dU (pmfQuad dS)) prog {}).map Prod.fst)
    _).trans (add_le_add ?_ ?_)
  · by_cases h1C : (1 : Fin 2) ∈ C
    · have heq : pvwFixedStepPMF F desc crs C dS (pmfQuad dS) =
          pvwFixedStepPMF F desc crs C dU (pmfQuad dS) := by
        funext q st; rcases q with ⟨i, x⟩ | _ | (⟨⟩ | pk | ⟨⟩ | ct | ⟨⟩) | ⟨i, ⟨⟩⟩ | ⟨⟩
        · dsimp only [pvwFixedStepPMF]
          by_cases hi : i ∈ C
          · simp [hi]
          · have hi0 : i = 0 := by fin_cases i <;> [rfl; exact (hi h1C).elim]
            simp [hi0]
        all_goals rfl
      simp [h1C, heq]
    · simp only [h1C, ↓reduceIte]
      rw [pvwFixedStepPMF_writeOnce_recv, pvwFixedStepPMF_writeOnce_recv]
      exact advantage_bind_sampleExpLaw_le Fp κ desc _
  · by_cases h0C : (0 : Fin 2) ∈ C
    · have heq : pvwFixedStepPMF F desc crs C dU (pmfQuad dS) =
          pvwFixedStepPMF F desc crs C dU (pmfQuad dU) := by
        funext q st; rcases q with _ | _ | (⟨⟩ | pk | ⟨⟩ | ct | ⟨⟩) | _ | _ <;>
          simp [pvwFixedStepPMF, h0C]
      simp [h0C, heq]
    · simp only [h0C, ↓reduceIte]
      rw [pvwFixedStepPMF_writeOnce_ct, pvwFixedStepPMF_writeOnce_ct]
      exact advantage_bind_pmfQuad_sampleExpLaw_le Fp κ desc _

/-! ### Statistical bridge for `pvwIdealFromInit` -/

private noncomputable def pvwIdealStepPMF (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (C : Finset (Fin 2)) (dPK1 : PMF (ZMod (F.order desc)))
    (dPK2 : PMF (ZMod (F.order desc) × ZMod (F.order desc)))
    (dCT : PMF ((ZMod (F.order desc) × ZMod (F.order desc)) ×
      (ZMod (F.order desc) × ZMod (F.order desc)))) :
    (q : (Fin 2 × OTInput Bool) ⊕ RoutedNetQ 2 (OTInput Bool) PVWFullNetQ) →
      StateT (PVWSimState × OTState Bool) PMF (PVWExecSpec q) := fun q s =>
  let B := pvwElemLenBound F.toPrimeOrderGroupFamily desc
  let qOrd := F.order desc; let wg := F.encode desc (F.generator desc)
  let st := sanitizePVWSimState B qOrd s.1
  let ret (r : RoutedNetR (OTOutput Bool) PVWFullNetR) (st' : PVWSimState) (fSt' : OTState Bool) :=
    PMF.pure (r, (sanitizePVWSimState B qOrd st', fSt'))
  match q with
  | .inl (i, x) =>
    if i ∈ C then PMF.pure (none, s)
    else ((fot Bool).onInput i x s.2).eval.map fun p => (p.1, (s.1, p.2))
  | .inr (.inl _) => ret (.inl none) st s.2
  | .inr (.inr (.inr (.inl (i, ())))) =>
    ret (.inr (.inr (.inl (if i ∈ C then some st.crs else none)))) st s.2
  | .inr (.inr (.inr (.inr ()))) => ret (.inr (.inr (.inr st.crs))) st s.2
  | .inr (.inr (.inl .readPK)) =>
    if (1 : Fin 2) ∈ C then ret (.inr (.inl (.pk none))) st s.2
    else match st.simPK with
    | some sp => ret (.inr (.inl (.pk (some sp.pk)))) st s.2
    | none =>
      if s.2.receiverChoice.isSome then
        if (0 : Fin 2) ∈ C then
          dPK1.map fun w =>
            let pk : PVWRecvMsg :=
              { a := F.smul (desc, w.val, wg), b := F.smul (desc, (w.val * st.alpha) % qOrd, wg) }
            (.inr (.inl (.pk (some pk))),
              (sanitizePVWSimState B qOrd { st with simPK := some ⟨pk, w.val⟩ }, s.2))
        else
          dPK2.map fun (w₁, w₂) =>
            let pk : PVWRecvMsg :=
              { a := F.smul (desc, w₁.val, wg), b := F.smul (desc, w₂.val, wg) }
            (.inr (.inl (.pk (some pk))),
              (sanitizePVWSimState B qOrd { st with simPK := some ⟨pk, 0⟩ }, s.2))
      else ret (.inr (.inl (.pk none))) st s.2
  | .inr (.inr (.inl (.deliverPK pk))) =>
    if (0 : Fin 2) ∈ C then ret (.inr (.inl .ack)) st s.2
    else match st.simCT with
    | some _ => ret (.inr (.inl .ack)) st s.2
    | none =>
      if (1 : Fin 2) ∈ C then
        if F.isElem (desc, pk.a) && F.isElem (desc, pk.b) && s.2.senderMsgs.isSome then
          let b := pvwExtractChoice F.toPrimeOrderGroupFamily desc st.alpha pk
          let f1 : OTState Bool :=
            if s.2.receiverChoice.isNone then { s.2 with receiverChoice := some b } else s.2
          let f2 : OTState Bool :=
            if f1.senderMsgs.isSome && f1.receiverChoice.isSome && !f1.aborted then
              { f1 with delivered := true }
            else f1
          let m := match f2.receiverOutput with | some (.delivered bit) => bit | _ => false
          let msgs : OTMessages Bool := if b then ⟨false, m⟩ else ⟨m, false⟩
          dCT.map fun ((s₀, t₀), (s₁, t₁)) =>
            let ct := pvwEncryptPair F.toPrimeOrderGroupFamily desc st.crs pk
              s₀.val t₀.val s₁.val t₁.val msgs
            (.inr (.inl .ack),
              (sanitizePVWSimState B qOrd { st with simCT := some ct }, f2))
        else ret (.inr (.inl .ack)) st s.2
      else if s.2.senderMsgs.isSome && s.2.receiverChoice.isSome then
        match st.simPK with
        | some sp =>
          if pk = sp.pk then
            dCT.map fun ((s₀, t₀), (s₁, t₁)) =>
              let ct := pvwEncryptPair F.toPrimeOrderGroupFamily desc st.crs sp.pk
                s₀.val t₀.val s₁.val t₁.val ⟨false, false⟩
              (.inr (.inl .ack),
                (sanitizePVWSimState B qOrd { st with simCT := some ct }, s.2))
          else ret (.inr (.inl .ack)) st s.2
        | none =>
          dPK2.bind fun (w₁, w₂) =>
            let p : PVWRecvMsg :=
              { a := F.smul (desc, w₁.val, wg), b := F.smul (desc, w₂.val, wg) }
            let st1 := { st with simPK := some ⟨p, 0⟩ }
            if pk = p then
              dCT.map fun ((s₀, t₀), (s₁, t₁)) =>
                let ct := pvwEncryptPair F.toPrimeOrderGroupFamily desc st.crs p
                  s₀.val t₀.val s₁.val t₁.val ⟨false, false⟩
                (.inr (.inl .ack),
                  (sanitizePVWSimState B qOrd { st1 with simCT := some ct }, s.2))
            else ret (.inr (.inl .ack)) st1 s.2
      else ret (.inr (.inl .ack)) st s.2
  | .inr (.inr (.inl .readCT)) =>
    ret (.inr (.inl (.ct (if (0 : Fin 2) ∈ C then none else st.simCT)))) st s.2
  | .inr (.inr (.inl (.deliverCT ct))) =>
    if (1 : Fin 2) ∈ C || st.recDone then ret (.inr (.inl .ack)) st s.2
    else if (0 : Fin 2) ∈ C then
      if s.2.receiverChoice.isSome then
        let finish (w : ℕ) (st1 : PVWSimState) :=
          let m₀ := pvwDecrypt F.toPrimeOrderGroupFamily desc false w ct
          let m₁ := pvwDecrypt F.toPrimeOrderGroupFamily desc true ((w + qOrd - st.y) % qOrd) ct
          let f1 : OTState Bool :=
            if s.2.senderMsgs.isNone then { s.2 with senderMsgs := some ⟨m₀, m₁⟩ } else s.2
          let f2 : OTState Bool :=
            if f1.senderMsgs.isSome && f1.receiverChoice.isSome && !f1.aborted then
              { f1 with delivered := true }
            else f1
          (.inr (.inl .ack), (sanitizePVWSimState B qOrd { st1 with recDone := true }, f2))
        match st.simPK with
        | some sp => PMF.pure (finish sp.trap st)
        | none => dPK1.map fun w =>
            let p : PVWRecvMsg :=
              { a := F.smul (desc, w.val, wg), b := F.smul (desc, (w.val * st.alpha) % qOrd, wg) }
            finish w.val { st with simPK := some ⟨p, w.val⟩ }
      else ret (.inr (.inl .ack)) st s.2
    else if st.simCT == some ct then
      let f1 : OTState Bool :=
        if s.2.senderMsgs.isSome && s.2.receiverChoice.isSome && !s.2.aborted then
          { s.2 with delivered := true }
        else s.2
      ret (.inr (.inl .ack)) { st with recDone := true } f1
    else ret (.inr (.inl .ack)) st s.2
  | .inr (.inr (.inl .abort)) =>
    if (1 : Fin 2) ∈ C || st.recDone then ret (.inr (.inl .ack)) st s.2
    else
      let f1 : OTState Bool := if !s.2.delivered then { s.2 with aborted := true } else s.2
      ret (.inr (.inl .ack)) { st with recDone := true } f1

private theorem evalFotSimProg_fot_query (C : Finset (Fin 2)) (fSt : OTState Bool) :
    evalFotSimProg C (queryNet (.inr .query)) fSt = PMF.pure (.inr (.status fSt.status), fSt) := by
  rw [evalFotSimProg_query_inr]
  simp only [fot, StateT.run, ProbComp.eval_pure, PMF.pure_map]

private theorem evalFotSimProg_fot_deliver (C : Finset (Fin 2)) (fSt : OTState Bool) :
    evalFotSimProg C (queryNet (.inr .deliver)) fSt =
      PMF.pure (.inr .ack,
        if fSt.senderMsgs.isSome && fSt.receiverChoice.isSome && !fSt.aborted then
          { fSt with delivered := true }
        else fSt) := by
  rw [evalFotSimProg_query_inr]; dsimp only [fot, StateT.run]
  split_ifs <;> simp only [ProbComp.eval_pure, PMF.pure_map]

private theorem evalFotSimProg_fot_abort (C : Finset (Fin 2)) (fSt : OTState Bool) :
    evalFotSimProg C (queryNet (.inr .abort)) fSt =
      PMF.pure (.inr .ack, if !fSt.delivered then { fSt with aborted := true } else fSt) := by
  rw [evalFotSimProg_query_inr]; dsimp only [fot, StateT.run]
  split_ifs <;> simp only [ProbComp.eval_pure, PMF.pure_map]

private theorem evalFotSimProg_fot_send {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C)
    (msgs : OTMessages Bool) (fSt : OTState Bool) :
    evalFotSimProg C (queryNet (.inl (0, .send msgs))) fSt =
      PMF.pure (.inl none,
        if fSt.senderMsgs.isNone then { fSt with senderMsgs := some msgs } else fSt) := by
  rw [evalFotSimProg_query_inl_of_mem h0]; dsimp only [fot, StateT.run]; simp only [↓reduceIte]
  split_ifs <;> simp only [ProbComp.eval_pure, PMF.pure_map]

private theorem evalFotSimProg_fot_choose {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∈ C)
    (b : Bool) (fSt : OTState Bool) :
    evalFotSimProg C (queryNet (.inl (1, .choose b))) fSt =
      PMF.pure (.inl none,
        if fSt.receiverChoice.isNone then { fSt with receiverChoice := some b } else fSt) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [evalFotSimProg_query_inl_of_mem h1]; dsimp only [fot, StateT.run]
  simp only [h10, ↓reduceIte]; split_ifs <;> simp only [ProbComp.eval_pure, PMF.pure_map]

private theorem evalFotSimProg_fot_query1 {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∈ C)
    (fSt : OTState Bool) :
    evalFotSimProg C (queryNet (.inl (1, .query))) fSt =
      PMF.pure (.inl fSt.receiverOutput, fSt) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [evalFotSimProg_query_inl_of_mem h1]; dsimp only [fot, StateT.run]
  simp only [h10, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map]

private theorem closeEval_pvwIdealFromInitWith_deliverPK (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (C : Finset (Fin 2)) (samplePK sampleCT : ProbComp ℕ)
    (dPK dCT : PMF (ZMod (F.order desc)))
    (hPK : samplePK.eval = dPK.map ZMod.val) (hCT : sampleCT.eval = dCT.map ZMod.val)
    (s₀ : PVWSimState) (pk : PVWRecvMsg) (stS : PVWSimState) (fSt : OTState Bool) :
    Machine.closeEval (((pvwIdealFromInitWith F desc C samplePK sampleCT s₀).handle
        (.inr (.inr (.inl (.deliverPK pk))))).run (stS, fSt)) =
      pvwIdealStepPMF F desc C dPK (pmfPair dPK) (pmfQuad dCT)
        (.inr (.inr (.inl (.deliverPK pk)))) (stS, fSt) := by
  rw [pvwIdealFromInitWith_step_inr]
  dsimp only [pvwOTSimAtWith, pvwIdealStepPMF, StateT.run]
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h0, ↓reduceIte, evalFotSimProg_pure, PMF.pure_map]; rfl
  · simp only [h0, ↓reduceIte]
    cases (sanitizePVWSimState (pvwElemLenBound F.toPrimeOrderGroupFamily desc)
        (F.order desc) stS).simCT with
    | some _ => simp only [evalFotSimProg_pure, PMF.pure_map]; rfl
    | none =>
      by_cases h1 : (1 : Fin 2) ∈ C
      · simp only [h1, ↓reduceIte]
        by_cases hv : (F.isElem (desc, pk.a) && F.isElem (desc, pk.b)) = true
        · simp only [hv, Bool.true_and, ↓reduceIte, evalFotSimProg_bind, evalFotSimProg_fot_query,
            OTState.status, PMF.pure_bind]
          by_cases hsm : fSt.senderMsgs.isSome = true
          · simp only [hsm, ↓reduceIte, evalFotSimProg_bind, evalFotSimProg_fot_choose h1,
              evalFotSimProg_fot_deliver, evalFotSimProg_fot_query1 h1, evalFotSimProg_sample,
              evalFotSimProg_pure,
              eval_pvwSampleEncPairWith F.toPrimeOrderGroupFamily desc _ _ _ sampleCT dCT hCT,
              ← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
            generalize OTState.receiverOutput _ = ro
            rcases ro with _ | (_ | _) <;> rfl
          · simp only [hsm, Bool.false_eq_true, ↓reduceIte, evalFotSimProg_pure, PMF.pure_map]; rfl
        · simp only [hv, Bool.false_and, Bool.false_eq_true, ↓reduceIte, evalFotSimProg_pure,
            PMF.pure_map]; rfl
      · simp only [h1, ↓reduceIte, evalFotSimProg_bind, evalFotSimProg_fot_query, OTState.status,
          PMF.pure_bind]
        by_cases hsr : (fSt.senderMsgs.isSome && fSt.receiverChoice.isSome) = true
        · simp only [hsr, ↓reduceIte]
          cases hpk : (sanitizePVWSimState (pvwElemLenBound F.toPrimeOrderGroupFamily desc)
              (F.order desc) stS).simPK with
          | some sp =>
            simp only [pure_bind]
            split_ifs
            · simp only [evalFotSimProg_bind, evalFotSimProg_sample, evalFotSimProg_pure,
                eval_pvwSampleEncPairWith F.toPrimeOrderGroupFamily desc _ _ _ sampleCT dCT hCT,
                ← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind, Function.comp_def, hpk]; rfl
            · simp only [evalFotSimProg_pure, PMF.pure_map]; rfl
          | none =>
            simp only [evalFotSimProg_bind, evalFotSimProg_sample, hPK, pmfPair,
              ← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind, pure_bind, Function.comp_def,
              Nat.mod_eq_of_lt (ZMod.val_lt _)]
            refine congrArg dPK.bind (funext fun w₁ => congrArg dPK.bind (funext fun w₂ => ?_))
            split_ifs
            · simp only [evalFotSimProg_bind, evalFotSimProg_sample, evalFotSimProg_pure,
                eval_pvwSampleEncPairWith F.toPrimeOrderGroupFamily desc _ _ _ sampleCT dCT hCT,
                ← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind, Function.comp_def]; rfl
            · simp only [evalFotSimProg_pure, PMF.pure_bind]; rfl
        · simp only [hsr, Bool.false_eq_true, ↓reduceIte, evalFotSimProg_pure, PMF.pure_map]; rfl

private theorem closeEval_pvwIdealFromInitWith_deliverCT (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (C : Finset (Fin 2)) (samplePK sampleCT : ProbComp ℕ)
    (dPK dCT : PMF (ZMod (F.order desc))) (hPK : samplePK.eval = dPK.map ZMod.val)
    (s₀ : PVWSimState) (ct : PVWSendMsg) (stS : PVWSimState) (fSt : OTState Bool) :
    Machine.closeEval (((pvwIdealFromInitWith F desc C samplePK sampleCT s₀).handle
        (.inr (.inr (.inl (.deliverCT ct))))).run (stS, fSt)) =
      pvwIdealStepPMF F desc C dPK (pmfPair dPK) (pmfQuad dCT)
        (.inr (.inr (.inl (.deliverCT ct)))) (stS, fSt) := by
  rw [pvwIdealFromInitWith_step_inr]
  dsimp only [pvwOTSimAtWith, pvwIdealStepPMF, StateT.run]
  by_cases hd : ((1 : Fin 2) ∈ C ||
      (sanitizePVWSimState (pvwElemLenBound F.toPrimeOrderGroupFamily desc)
        (F.order desc) stS).recDone) = true
  · simp only [hd, ↓reduceIte, evalFotSimProg_pure, PMF.pure_map]; rfl
  · simp only [hd, Bool.false_eq_true, ↓reduceIte]
    by_cases h0 : (0 : Fin 2) ∈ C
    · simp only [h0, ↓reduceIte, evalFotSimProg_bind, evalFotSimProg_fot_query, OTState.status,
        PMF.pure_bind]
      by_cases hrc : fSt.receiverChoice.isSome = true
      · simp only [hrc, ↓reduceIte]
        cases hpk : (sanitizePVWSimState (pvwElemLenBound F.toPrimeOrderGroupFamily desc)
            (F.order desc) stS).simPK with
        | some sp =>
          simp only [pure_bind, evalFotSimProg_bind, evalFotSimProg_fot_send h0,
            evalFotSimProg_fot_deliver, evalFotSimProg_pure, PMF.pure_bind, PMF.pure_map, hpk]; rfl
        | none =>
          simp only [evalFotSimProg_bind, evalFotSimProg_sample, hPK, ← PMF.bind_pure_comp,
            PMF.bind_bind, PMF.pure_bind, pure_bind, Function.comp_def,
            Nat.mod_eq_of_lt (ZMod.val_lt _)]
          refine congrArg dPK.bind (funext fun w => ?_)
          simp only [evalFotSimProg_fot_send h0, evalFotSimProg_fot_deliver, evalFotSimProg_pure,
            PMF.pure_bind]; rfl
      · simp only [hrc, Bool.false_eq_true, ↓reduceIte, evalFotSimProg_pure, PMF.pure_map]; rfl
    · simp only [h0, ↓reduceIte]
      by_cases hct : ((sanitizePVWSimState (pvwElemLenBound F.toPrimeOrderGroupFamily desc)
          (F.order desc) stS).simCT == some ct) = true
      · simp only [hct, ↓reduceIte, evalFotSimProg_bind, evalFotSimProg_fot_deliver,
          evalFotSimProg_pure, PMF.pure_bind, PMF.pure_map]; rfl
      · simp only [hct, Bool.false_eq_true, ↓reduceIte, evalFotSimProg_pure, PMF.pure_map]; rfl

private theorem closeEval_pvwIdealFromInitWith_eq (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (C : Finset (Fin 2)) (samplePK sampleCT : ProbComp ℕ)
    (dPK dCT : PMF (ZMod (F.order desc)))
    (hPK : samplePK.eval = dPK.map ZMod.val) (hCT : sampleCT.eval = dCT.map ZMod.val)
    (s₀ : PVWSimState) (q) (s : PVWSimState × OTState Bool) :
    Machine.closeEval (((pvwIdealFromInitWith F desc C samplePK sampleCT s₀).handle q).run s) =
      pvwIdealStepPMF F desc C dPK (pmfPair dPK) (pmfQuad dCT) q s := by
  obtain ⟨stS, fSt⟩ := s
  rcases q with ⟨i, x⟩ | _ | (⟨⟩ | pk | ⟨⟩ | ct | ⟨⟩) | ⟨i, ⟨⟩⟩ | ⟨⟩
  · dsimp only [pvwIdealFromInitWith, pvwIdealStepPMF]
    let A : PVWAdversary := fun _ _ => pvwOTSimAtWith F desc C (pure 0) samplePK sampleCT
    by_cases hi : i ∈ C
    · have h := execMachine_handle_inl_of_mem (fot Bool).toProtocol A 0 C hi x
      change Machine.closeEval (((execMachine (fot Bool).toProtocol A 0 C).handle
        (.inl (i, x))).run (stS, fSt)) = _
      rw [h]; simp only [hi, ↓reduceIte]; exact Machine.closeEval_pure _
    · have h := execMachine_handle_inl_of_notMem (fot Bool).toProtocol A 0 C hi x (stS, fSt)
      change Machine.closeEval (((execMachine (fot Bool).toProtocol A 0 C).handle
        (.inl (i, x))).run (stS, fSt)) = _
      rw [h, Machine.closeEval_map]
      simp only [hi, ↓reduceIte, IdealFunctionality.toProtocol, StateT.run,
        Machine.closeEval_sample]; rfl
  · rw [pvwIdealFromInitWith_step_inr]
    simp only [pvwOTSimAtWith, pvwIdealStepPMF, StateT.run, evalFotSimProg_pure, PMF.pure_map]; rfl
  · rw [pvwIdealFromInitWith_step_inr]
    dsimp only [pvwOTSimAtWith, pvwIdealStepPMF, StateT.run]
    by_cases h1 : (1 : Fin 2) ∈ C
    · simp only [h1, ↓reduceIte, evalFotSimProg_pure, PMF.pure_map]; rfl
    · simp only [h1, ↓reduceIte]
      cases (sanitizePVWSimState (pvwElemLenBound F.toPrimeOrderGroupFamily desc)
          (F.order desc) stS).simPK with
      | some sp => simp only [evalFotSimProg_pure, PMF.pure_map]; rfl
      | none =>
        simp only [evalFotSimProg_bind, evalFotSimProg_fot_query, OTState.status, PMF.pure_bind]
        by_cases hrc : fSt.receiverChoice.isSome = true
        · by_cases h0 : (0 : Fin 2) ∈ C
          · simp only [hrc, h0, ↓reduceIte, evalFotSimProg_bind, evalFotSimProg_sample,
              evalFotSimProg_pure, hPK, ← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind,
              Function.comp_def, Nat.mod_eq_of_lt (ZMod.val_lt _)]; rfl
          · simp only [hrc, h0, ↓reduceIte, evalFotSimProg_bind, evalFotSimProg_sample,
              evalFotSimProg_pure, hPK, pmfPair, ← PMF.bind_pure_comp, PMF.bind_bind,
              PMF.pure_bind, Function.comp_def, Nat.mod_eq_of_lt (ZMod.val_lt _)]; rfl
        · simp only [hrc, Bool.false_eq_true, ↓reduceIte, evalFotSimProg_pure, PMF.pure_map]; rfl
  · exact closeEval_pvwIdealFromInitWith_deliverPK F desc C samplePK sampleCT dPK dCT hPK hCT s₀
      pk stS fSt
  · rw [pvwIdealFromInitWith_step_inr]
    simp only [pvwOTSimAtWith, pvwIdealStepPMF, StateT.run, evalFotSimProg_pure, PMF.pure_map]; rfl
  · exact closeEval_pvwIdealFromInitWith_deliverCT F desc C samplePK sampleCT dPK dCT hPK s₀ ct
      stS fSt
  · rw [pvwIdealFromInitWith_step_inr]
    dsimp only [pvwOTSimAtWith, pvwIdealStepPMF, StateT.run]
    by_cases hd : ((1 : Fin 2) ∈ C ||
        (sanitizePVWSimState (pvwElemLenBound F.toPrimeOrderGroupFamily desc)
          (F.order desc) stS).recDone) = true
    · simp only [hd, ↓reduceIte, evalFotSimProg_pure, PMF.pure_map]; rfl
    · simp only [hd, Bool.false_eq_true, ↓reduceIte, evalFotSimProg_bind, evalFotSimProg_fot_abort,
        evalFotSimProg_pure, PMF.pure_bind, PMF.pure_map]; rfl
  · rw [pvwIdealFromInitWith_step_inr]
    simp only [pvwOTSimAtWith, pvwIdealStepPMF, StateT.run, evalFotSimProg_pure, PMF.pure_map]; rfl
  · rw [pvwIdealFromInitWith_step_inr]
    simp only [pvwOTSimAtWith, pvwIdealStepPMF, StateT.run, evalFotSimProg_pure, PMF.pure_map]; rfl

private theorem sanitize_simCT_isSome (B q : ℕ) (st : PVWSimState) :
    (sanitizePVWSimState B q st).simCT.isSome = st.simCT.isSome := by
  rcases st with ⟨_, _, _, _, _ | _, _⟩ <;> rfl

private theorem sanitize_simPK_isSome (B q : ℕ) (st : PVWSimState) :
    (sanitizePVWSimState B q st).simPK.isSome = st.simPK.isSome := by
  rcases st with ⟨_, _, _, _ | _, _, _⟩ <;> rfl

private theorem pvwIdealStepPMF_ct_spent (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (C : Finset (Fin 2)) (dPK1 : PMF (ZMod (F.order desc)))
    (dPK2 : PMF (ZMod (F.order desc) × ZMod (F.order desc)))
    (dCT : PMF ((ZMod (F.order desc) × ZMod (F.order desc)) ×
      (ZMod (F.order desc) × ZMod (F.order desc))))
    (q) (s : PVWSimState × OTState Bool) (hs : s.1.simCT.isSome = true) :
    pvwIdealStepPMF F desc C dPK1 dPK2 dCT q s =
        pvwIdealStepPMF F desc C dPK1 dPK2 (PMF.pure ((0, 0), (0, 0))) q s ∧
      ∀ p ∈ (pvwIdealStepPMF F desc C dPK1 dPK2 (PMF.pure ((0, 0), (0, 0))) q s).support,
        p.2.1.simCT.isSome = true := by
  let isCT : PVWSimState × OTState Bool → Bool := fun x => x.1.simCT.isSome
  rcases q with ⟨i, x⟩ | _ | (⟨⟩ | pk | ⟨⟩ | ct | ⟨⟩) | ⟨i, ⟨⟩⟩ | ⟨⟩
  · dsimp only [pvwIdealStepPMF]
    by_cases hi : i ∈ C
    · simp [hi, hs]
    · simp only [hi, ↓reduceIte]
      exact ⟨by trivial, support_map_drawn isCT fun _ => hs⟩
  · simp [pvwIdealStepPMF, sanitize_simCT_isSome, hs]
  · dsimp only [pvwIdealStepPMF]
    by_cases h1 : (1 : Fin 2) ∈ C
    · simp [h1, sanitize_simCT_isSome, hs]
    · simp only [h1, ↓reduceIte]
      cases (sanitizePVWSimState _ _ s.1).simPK with
      | some _ => simp [sanitize_simCT_isSome, hs]
      | none =>
        by_cases hrc : s.2.receiverChoice.isSome = true
        · simp only [hrc, ↓reduceIte]
          by_cases h0 : (0 : Fin 2) ∈ C
          · simp only [h0, ↓reduceIte]
            exact ⟨by trivial,
              support_map_drawn isCT fun _ => by simp only [isCT, sanitize_simCT_isSome, hs]⟩
          · simp only [h0, ↓reduceIte]
            exact ⟨by trivial,
              support_map_drawn isCT fun _ => by simp only [isCT, sanitize_simCT_isSome, hs]⟩
        · simp [hrc, sanitize_simCT_isSome, hs]
  · dsimp only [pvwIdealStepPMF]
    have hctS : (sanitizePVWSimState (pvwElemLenBound F.toPrimeOrderGroupFamily desc)
        (F.order desc) s.1).simCT.isSome = true := by rw [sanitize_simCT_isSome]; exact hs
    by_cases h0 : (0 : Fin 2) ∈ C
    · simp [h0, sanitize_simCT_isSome, hs]
    · cases hct : (sanitizePVWSimState _ _ s.1).simCT <;> simp_all [sanitize_simCT_isSome]
  · simp [pvwIdealStepPMF, sanitize_simCT_isSome, hs]
  · dsimp only [pvwIdealStepPMF]
    by_cases hd : ((1 : Fin 2) ∈ C ||
        (sanitizePVWSimState (pvwElemLenBound F.toPrimeOrderGroupFamily desc)
          (F.order desc) s.1).recDone) = true
    · simp [hd, sanitize_simCT_isSome, hs]
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      by_cases h0 : (0 : Fin 2) ∈ C
      · simp only [h0, ↓reduceIte]
        by_cases hrc : s.2.receiverChoice.isSome = true
        · simp only [hrc, ↓reduceIte]
          cases (sanitizePVWSimState _ _ s.1).simPK
          · exact ⟨by trivial,
              support_map_drawn isCT fun _ => by simp only [isCT, sanitize_simCT_isSome, hs]⟩
          · simp [sanitize_simCT_isSome, hs]
        · simp [hrc, sanitize_simCT_isSome, hs]
      · by_cases hct : ((sanitizePVWSimState (pvwElemLenBound F.toPrimeOrderGroupFamily desc)
            (F.order desc) s.1).simCT == some ct) = true <;>
          simp [h0, hct, sanitize_simCT_isSome, hs]
  · dsimp only [pvwIdealStepPMF]
    by_cases hd : ((1 : Fin 2) ∈ C ||
        (sanitizePVWSimState (pvwElemLenBound F.toPrimeOrderGroupFamily desc)
          (F.order desc) s.1).recDone) = true <;> simp [hd, sanitize_simCT_isSome, hs]
  · simp [pvwIdealStepPMF, sanitize_simCT_isSome, hs]
  · simp [pvwIdealStepPMF, sanitize_simCT_isSome, hs]

private theorem pvwIdealStepPMF_ct_fresh_deliverPK (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (C : Finset (Fin 2)) (dPK1 : PMF (ZMod (F.order desc)))
    (dPK2 : PMF (ZMod (F.order desc) × ZMod (F.order desc)))
    (dCT : PMF ((ZMod (F.order desc) × ZMod (F.order desc)) ×
      (ZMod (F.order desc) × ZMod (F.order desc))))
    (pk : PVWRecvMsg) (s : PVWSimState × OTState Bool) (hs : s.1.simCT.isSome = false) :
    (pvwIdealStepPMF F desc C dPK1 dPK2 dCT (.inr (.inr (.inl (.deliverPK pk)))) s).bind
        (fun p => (writeOnceRelate (fun x : PVWSimState × OTState Bool => x.1.simCT.isSome)
          dCT p.2).map (p.1, ·)) =
      dCT.bind fun r =>
        (pvwIdealStepPMF F desc C dPK1 dPK2 (PMF.pure r)
          (.inr (.inr (.inl (.deliverPK pk)))) s).map fun p =>
          (p.1, (p.2, if p.2.1.simCT.isSome then none else some r)) := by
  let isCT : PVWSimState × OTState Bool → Bool := fun x => x.1.simCT.isSome
  have hctN : (sanitizePVWSimState (pvwElemLenBound F.toPrimeOrderGroupFamily desc)
      (F.order desc) s.1).simCT = none :=
    Option.isNone_iff_eq_none.mp
      (Option.isSome_eq_false_iff.mp (by rw [sanitize_simCT_isSome]; exact hs))
  have hss : (sanitizePVWSimState (pvwElemLenBound F.toPrimeOrderGroupFamily desc) (F.order desc)
      (sanitizePVWSimState (pvwElemLenBound F.toPrimeOrderGroupFamily desc)
        (F.order desc) s.1)).simCT.isSome = false := by simp only [sanitize_simCT_isSome, hs]
  dsimp only [pvwIdealStepPMF]
  by_cases h0 : (0 : Fin 2) ∈ C
  · simpa only [h0, ↓reduceIte] using writeOnce_fresh_pure isCT _ hss
  · simp only [h0, hctN, ↓reduceIte]
    by_cases h1 : (1 : Fin 2) ∈ C
    · simp only [h1, ↓reduceIte]
      by_cases hok : (F.isElem (desc, pk.a) && F.isElem (desc, pk.b) &&
          s.2.senderMsgs.isSome) = true
      · simp only [hok, ↓reduceIte, ← PMF.bind_pure_comp, PMF.pure_bind]
        exact writeOnce_fresh_draw (fun r => PMF.pure _) (by simp [sanitize_simCT_isSome])
      · simpa only [hok, Bool.false_eq_true, ↓reduceIte] using writeOnce_fresh_pure isCT _ hss
    · simp only [h1, ↓reduceIte]
      by_cases hsr : (s.2.senderMsgs.isSome && s.2.receiverChoice.isSome) = true
      · simp only [hsr, ↓reduceIte]
        cases (sanitizePVWSimState _ _ s.1).simPK with
        | some sp =>
          by_cases heq : pk = sp.pk
          · simp only [heq, ↓reduceIte, ← PMF.bind_pure_comp, PMF.pure_bind]
            exact writeOnce_fresh_draw (fun r => PMF.pure _) (by simp [sanitize_simCT_isSome])
          · simpa only [heq, ↓reduceIte] using writeOnce_fresh_pure isCT _ hss
        | none =>
          dsimp only; rw [PMF.bind_bind]
          conv_rhs => arg 2; ext r; rw [PMF.map_bind]
          rw [PMF.bind_comm dCT dPK2]
          refine congrArg dPK2.bind (funext fun ⟨w₁, w₂⟩ => ?_)
          dsimp only
          by_cases heq : pk = { a := F.smul (desc, w₁.val, F.encode desc (F.generator desc)),
                                b := F.smul (desc, w₂.val, F.encode desc (F.generator desc)) }
          · simp only [heq, ↓reduceIte, ← PMF.bind_pure_comp, PMF.pure_bind]
            exact writeOnce_fresh_draw (fun r => PMF.pure _) (by simp [sanitize_simCT_isSome])
          · simpa only [heq, ↓reduceIte] using
              writeOnce_fresh_pure isCT _ (by simp only [isCT, sanitize_simCT_isSome]; rfl)
      · simpa only [hsr, Bool.false_eq_true, ↓reduceIte] using writeOnce_fresh_pure isCT _ hss

private theorem pvwIdealStepPMF_ct_fresh (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (C : Finset (Fin 2)) (dPK1 : PMF (ZMod (F.order desc)))
    (dPK2 : PMF (ZMod (F.order desc) × ZMod (F.order desc)))
    (dCT : PMF ((ZMod (F.order desc) × ZMod (F.order desc)) ×
      (ZMod (F.order desc) × ZMod (F.order desc))))
    (q) (s : PVWSimState × OTState Bool) (hs : s.1.simCT.isSome = false) :
    (pvwIdealStepPMF F desc C dPK1 dPK2 dCT q s).bind
        (fun p => (writeOnceRelate (fun x : PVWSimState × OTState Bool => x.1.simCT.isSome)
          dCT p.2).map (p.1, ·)) =
      dCT.bind fun r => (pvwIdealStepPMF F desc C dPK1 dPK2 (PMF.pure r) q s).map fun p =>
        (p.1, (p.2, if p.2.1.simCT.isSome then none else some r)) := by
  let isCT : PVWSimState × OTState Bool → Bool := fun x => x.1.simCT.isSome
  have hss : (sanitizePVWSimState (pvwElemLenBound F.toPrimeOrderGroupFamily desc) (F.order desc)
      (sanitizePVWSimState (pvwElemLenBound F.toPrimeOrderGroupFamily desc)
        (F.order desc) s.1)).simCT.isSome = false := by simp only [sanitize_simCT_isSome, hs]
  rcases q with ⟨i, x⟩ | _ | (⟨⟩ | pk | ⟨⟩ | ct | ⟨⟩) | ⟨i, ⟨⟩⟩ | ⟨⟩
  · dsimp only [pvwIdealStepPMF]
    by_cases hi : i ∈ C
    · simpa only [hi, ↓reduceIte] using writeOnce_fresh_pure isCT _ hs
    · simpa only [hi, ↓reduceIte] using writeOnce_fresh_map _ _ fun _ => hs
  · exact writeOnce_fresh_pure isCT _ hss
  · dsimp only [pvwIdealStepPMF]
    by_cases h1 : (1 : Fin 2) ∈ C
    · simpa only [h1, ↓reduceIte] using writeOnce_fresh_pure isCT _ hss
    · simp only [h1, ↓reduceIte]
      cases (sanitizePVWSimState _ _ s.1).simPK with
      | some _ => exact writeOnce_fresh_pure isCT _ hss
      | none =>
        by_cases hrc : s.2.receiverChoice.isSome = true
        · simp only [hrc, ↓reduceIte]
          by_cases h0 : (0 : Fin 2) ∈ C <;>
            · simp only [h0, ↓reduceIte]
              exact writeOnce_fresh_map _ _ fun _ => by simp only [sanitize_simCT_isSome, hs]
        · simpa only [hrc, Bool.false_eq_true, ↓reduceIte] using writeOnce_fresh_pure isCT _ hss
  · exact pvwIdealStepPMF_ct_fresh_deliverPK F desc C dPK1 dPK2 dCT pk s hs
  · exact writeOnce_fresh_pure isCT _ hss
  · dsimp only [pvwIdealStepPMF]
    by_cases hd : ((1 : Fin 2) ∈ C ||
        (sanitizePVWSimState (pvwElemLenBound F.toPrimeOrderGroupFamily desc)
          (F.order desc) s.1).recDone) = true
    · simpa only [hd, ↓reduceIte] using writeOnce_fresh_pure isCT _ hss
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      by_cases h0 : (0 : Fin 2) ∈ C
      · simp only [h0, ↓reduceIte]
        by_cases hrc : s.2.receiverChoice.isSome = true
        · simp only [hrc, ↓reduceIte]
          cases (sanitizePVWSimState _ _ s.1).simPK
          · exact writeOnce_fresh_map _ _ fun _ => by simp only [sanitize_simCT_isSome, hs]
          · exact writeOnce_fresh_pure isCT _ (by simp only [isCT, sanitize_simCT_isSome, hs])
        · simpa only [hrc, Bool.false_eq_true, ↓reduceIte] using writeOnce_fresh_pure isCT _ hss
      · simp only [h0, ↓reduceIte]
        by_cases hct : ((sanitizePVWSimState (pvwElemLenBound F.toPrimeOrderGroupFamily desc)
            (F.order desc) s.1).simCT == some ct) = true
        · simpa only [hct, ↓reduceIte] using
            writeOnce_fresh_pure isCT _ (by simp only [isCT, sanitize_simCT_isSome, hs])
        · simpa only [hct, Bool.false_eq_true, ↓reduceIte] using writeOnce_fresh_pure isCT _ hss
  · dsimp only [pvwIdealStepPMF]
    by_cases hd : ((1 : Fin 2) ∈ C ||
        (sanitizePVWSimState (pvwElemLenBound F.toPrimeOrderGroupFamily desc)
          (F.order desc) s.1).recDone) = true
    · simpa only [hd, ↓reduceIte] using writeOnce_fresh_pure isCT _ hss
    · simpa only [hd, Bool.false_eq_true, ↓reduceIte] using
        writeOnce_fresh_pure isCT _ (by simp only [isCT, sanitize_simCT_isSome, hs])
  · exact writeOnce_fresh_pure isCT _ hss
  · exact writeOnce_fresh_pure isCT _ hss

private theorem pvwIdealStepPMF_writeOnce_ct (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (C : Finset (Fin 2)) (dPK1 : PMF (ZMod (F.order desc)))
    (dPK2 : PMF (ZMod (F.order desc) × ZMod (F.order desc)))
    (dCT : PMF ((ZMod (F.order desc) × ZMod (F.order desc)) ×
      (ZMod (F.order desc) × ZMod (F.order desc))))
    (s₀ : PVWSimState) (hct₀ : s₀.simCT = none) (prog : ProbOracleComp PVWExecSpec Bool) :
    (ProbOracleComp.runWith (pvwIdealStepPMF F desc C dPK1 dPK2 dCT) prog (s₀, {})).map Prod.fst =
      dCT.bind fun r =>
        (ProbOracleComp.runWith
          (writeOnceEager (fun d => pvwIdealStepPMF F desc C dPK1 dPK2 d)
            (fun s => s.1.simCT.isSome) ((0, 0), (0, 0))) prog ((s₀, {}), some r)).map Prod.fst :=
  runWith_writeOnce_eq_bind (fun d => pvwIdealStepPMF F desc C dPK1 dPK2 d)
    (fun s => s.1.simCT.isSome) ((0, 0), (0, 0)) dCT (s₀, {}) (by simp [hct₀])
    (pvwIdealStepPMF_ct_spent F desc C dPK1 dPK2 dCT)
    (pvwIdealStepPMF_ct_fresh F desc C dPK1 dPK2 dCT) prog

private theorem pvwIdealStepPMF_pk1_spent (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    {C : Finset (Fin 2)} (h0C : (0 : Fin 2) ∈ C) (dPK1 : PMF (ZMod (F.order desc)))
    (dPK2 : PMF (ZMod (F.order desc) × ZMod (F.order desc)))
    (dCT : PMF ((ZMod (F.order desc) × ZMod (F.order desc)) ×
      (ZMod (F.order desc) × ZMod (F.order desc))))
    (q) (s : PVWSimState × OTState Bool) (hs : s.1.simPK.isSome = true) :
    pvwIdealStepPMF F desc C dPK1 dPK2 dCT q s =
        pvwIdealStepPMF F desc C (PMF.pure 0) dPK2 dCT q s ∧
      ∀ p ∈ (pvwIdealStepPMF F desc C (PMF.pure 0) dPK2 dCT q s).support,
        p.2.1.simPK.isSome = true := by
  let isPK : PVWSimState × OTState Bool → Bool := fun x => x.1.simPK.isSome
  have hpkS : (sanitizePVWSimState (pvwElemLenBound F.toPrimeOrderGroupFamily desc)
      (F.order desc) s.1).simPK.isSome = true := by rw [sanitize_simPK_isSome]; exact hs
  rcases q with ⟨i, x⟩ | _ | (⟨⟩ | pk | ⟨⟩ | ct | ⟨⟩) | ⟨i, ⟨⟩⟩ | ⟨⟩
  · dsimp only [pvwIdealStepPMF]
    by_cases hi : i ∈ C
    · simp [hi, hs]
    · simp only [hi, ↓reduceIte]
      exact ⟨by trivial, support_map_drawn isPK fun _ => hs⟩
  · simp [pvwIdealStepPMF, sanitize_simPK_isSome, hs]
  · dsimp only [pvwIdealStepPMF]
    by_cases h1 : (1 : Fin 2) ∈ C
    · simp [h1, sanitize_simPK_isSome, hs]
    · cases hpk : (sanitizePVWSimState _ _ s.1).simPK <;> simp_all [sanitize_simPK_isSome]
  · simp [pvwIdealStepPMF, h0C, sanitize_simPK_isSome, hs]
  · simp [pvwIdealStepPMF, sanitize_simPK_isSome, hs]
  · dsimp only [pvwIdealStepPMF]
    by_cases hd : ((1 : Fin 2) ∈ C ||
        (sanitizePVWSimState (pvwElemLenBound F.toPrimeOrderGroupFamily desc)
          (F.order desc) s.1).recDone) = true
    · simp [hd, sanitize_simPK_isSome, hs]
    · simp only [hd, Bool.false_eq_true, h0C, ↓reduceIte]
      by_cases hrc : s.2.receiverChoice.isSome = true
      · simp only [hrc, ↓reduceIte]
        cases hpk : (sanitizePVWSimState _ _ s.1).simPK <;> simp_all [sanitize_simPK_isSome]
      · simp [hrc, sanitize_simPK_isSome, hs]
  · dsimp only [pvwIdealStepPMF]
    by_cases hd : ((1 : Fin 2) ∈ C ||
        (sanitizePVWSimState (pvwElemLenBound F.toPrimeOrderGroupFamily desc)
          (F.order desc) s.1).recDone) = true
    · simp [hd, sanitize_simPK_isSome, hs]
    · simp [hd, sanitize_simPK_isSome, hs]
  · simp [pvwIdealStepPMF, sanitize_simPK_isSome, hs]
  · simp [pvwIdealStepPMF, sanitize_simPK_isSome, hs]

private theorem pvwIdealStepPMF_pk1_fresh (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    {C : Finset (Fin 2)} (h0C : (0 : Fin 2) ∈ C) (dPK1 : PMF (ZMod (F.order desc)))
    (dPK2 : PMF (ZMod (F.order desc) × ZMod (F.order desc)))
    (dCT : PMF ((ZMod (F.order desc) × ZMod (F.order desc)) ×
      (ZMod (F.order desc) × ZMod (F.order desc))))
    (q) (s : PVWSimState × OTState Bool) (hs : s.1.simPK.isSome = false) :
    (pvwIdealStepPMF F desc C dPK1 dPK2 dCT q s).bind
        (fun p => (writeOnceRelate (fun x : PVWSimState × OTState Bool => x.1.simPK.isSome)
          dPK1 p.2).map (p.1, ·)) =
      dPK1.bind fun r => (pvwIdealStepPMF F desc C (PMF.pure r) dPK2 dCT q s).map fun p =>
        (p.1, (p.2, if p.2.1.simPK.isSome then none else some r)) := by
  let isPK : PVWSimState × OTState Bool → Bool := fun x => x.1.simPK.isSome
  have hpkN : (sanitizePVWSimState (pvwElemLenBound F.toPrimeOrderGroupFamily desc)
      (F.order desc) s.1).simPK = none :=
    Option.isNone_iff_eq_none.mp
      (Option.isSome_eq_false_iff.mp (by rw [sanitize_simPK_isSome]; exact hs))
  have hss : (sanitizePVWSimState (pvwElemLenBound F.toPrimeOrderGroupFamily desc) (F.order desc)
      (sanitizePVWSimState (pvwElemLenBound F.toPrimeOrderGroupFamily desc)
        (F.order desc) s.1)).simPK.isSome = false := by
    simp only [sanitize_simPK_isSome, hs]
  rcases q with ⟨i, x⟩ | _ | (⟨⟩ | pk | ⟨⟩ | ct | ⟨⟩) | ⟨i, ⟨⟩⟩ | ⟨⟩
  · dsimp only [pvwIdealStepPMF]
    by_cases hi : i ∈ C
    · simpa only [hi, ↓reduceIte] using writeOnce_fresh_pure isPK _ hs
    · simpa only [hi, ↓reduceIte] using writeOnce_fresh_map _ _ fun _ => hs
  · exact writeOnce_fresh_pure isPK _ hss
  · dsimp only [pvwIdealStepPMF]
    by_cases h1 : (1 : Fin 2) ∈ C
    · simpa only [h1, ↓reduceIte] using writeOnce_fresh_pure isPK _ hss
    · simp only [h1, hpkN, h0C, ↓reduceIte]
      by_cases hrc : s.2.receiverChoice.isSome = true
      · simp only [hrc, ↓reduceIte, ← PMF.bind_pure_comp, PMF.pure_bind]
        exact writeOnce_fresh_draw (fun r => PMF.pure _) (by simp [sanitize_simPK_isSome])
      · simpa only [hrc, Bool.false_eq_true, ↓reduceIte] using writeOnce_fresh_pure isPK _ hss
  · simpa only [pvwIdealStepPMF, h0C, ↓reduceIte] using writeOnce_fresh_pure isPK _ hss
  · exact writeOnce_fresh_pure isPK _ hss
  · dsimp only [pvwIdealStepPMF]
    by_cases hd : ((1 : Fin 2) ∈ C ||
        (sanitizePVWSimState (pvwElemLenBound F.toPrimeOrderGroupFamily desc)
          (F.order desc) s.1).recDone) = true
    · simpa only [hd, ↓reduceIte] using writeOnce_fresh_pure isPK _ hss
    · simp only [hd, Bool.false_eq_true, h0C, ↓reduceIte]
      by_cases hrc : s.2.receiverChoice.isSome = true
      · simp only [hrc, hpkN, ↓reduceIte, ← PMF.bind_pure_comp, PMF.pure_bind]
        exact writeOnce_fresh_draw (fun r => PMF.pure _) (by simp [sanitize_simPK_isSome])
      · simpa only [hrc, Bool.false_eq_true, ↓reduceIte] using writeOnce_fresh_pure isPK _ hss
  · dsimp only [pvwIdealStepPMF]
    by_cases hd : ((1 : Fin 2) ∈ C ||
        (sanitizePVWSimState (pvwElemLenBound F.toPrimeOrderGroupFamily desc)
          (F.order desc) s.1).recDone) = true
    · simpa only [hd, ↓reduceIte] using writeOnce_fresh_pure isPK _ hss
    · simpa only [hd, Bool.false_eq_true, ↓reduceIte] using
        writeOnce_fresh_pure isPK _ (by simp only [isPK, sanitize_simPK_isSome, hs])
  · exact writeOnce_fresh_pure isPK _ hss
  · exact writeOnce_fresh_pure isPK _ hss

private theorem pvwIdealStepPMF_writeOnce_pk1 (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    {C : Finset (Fin 2)} (h0C : (0 : Fin 2) ∈ C) (dPK1 : PMF (ZMod (F.order desc)))
    (dPK2 : PMF (ZMod (F.order desc) × ZMod (F.order desc)))
    (dCT : PMF ((ZMod (F.order desc) × ZMod (F.order desc)) ×
      (ZMod (F.order desc) × ZMod (F.order desc))))
    (s₀ : PVWSimState) (hpk₀ : s₀.simPK = none) (prog : ProbOracleComp PVWExecSpec Bool) :
    (ProbOracleComp.runWith (pvwIdealStepPMF F desc C dPK1 dPK2 dCT) prog (s₀, {})).map Prod.fst =
      dPK1.bind fun r =>
        (ProbOracleComp.runWith
          (writeOnceEager (fun d => pvwIdealStepPMF F desc C d dPK2 dCT)
            (fun s => s.1.simPK.isSome) 0) prog ((s₀, {}), some r)).map Prod.fst :=
  runWith_writeOnce_eq_bind (fun d => pvwIdealStepPMF F desc C d dPK2 dCT)
    (fun s => s.1.simPK.isSome) 0 dPK1 (s₀, {}) (by simp [hpk₀])
    (pvwIdealStepPMF_pk1_spent F desc h0C dPK1 dPK2 dCT)
    (pvwIdealStepPMF_pk1_fresh F desc h0C dPK1 dPK2 dCT) prog

private theorem pvwIdealStepPMF_pk2_spent (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    {C : Finset (Fin 2)} (h0C : (0 : Fin 2) ∉ C) (dPK1 : PMF (ZMod (F.order desc)))
    (dPK2 : PMF (ZMod (F.order desc) × ZMod (F.order desc)))
    (dCT : PMF ((ZMod (F.order desc) × ZMod (F.order desc)) ×
      (ZMod (F.order desc) × ZMod (F.order desc))))
    (q) (s : PVWSimState × OTState Bool) (hs : s.1.simPK.isSome = true) :
    pvwIdealStepPMF F desc C dPK1 dPK2 dCT q s =
        pvwIdealStepPMF F desc C dPK1 (PMF.pure (0, 0)) dCT q s ∧
      ∀ p ∈ (pvwIdealStepPMF F desc C dPK1 (PMF.pure (0, 0)) dCT q s).support,
        p.2.1.simPK.isSome = true := by
  let isPK : PVWSimState × OTState Bool → Bool := fun x => x.1.simPK.isSome
  have hpkS : (sanitizePVWSimState (pvwElemLenBound F.toPrimeOrderGroupFamily desc)
      (F.order desc) s.1).simPK.isSome = true := by rw [sanitize_simPK_isSome]; exact hs
  rcases q with ⟨i, x⟩ | _ | (⟨⟩ | pk | ⟨⟩ | ct | ⟨⟩) | ⟨i, ⟨⟩⟩ | ⟨⟩
  · dsimp only [pvwIdealStepPMF]
    by_cases hi : i ∈ C
    · simp [hi, hs]
    · simp only [hi, ↓reduceIte]
      exact ⟨by trivial, support_map_drawn isPK fun _ => hs⟩
  · simp [pvwIdealStepPMF, sanitize_simPK_isSome, hs]
  · dsimp only [pvwIdealStepPMF]
    by_cases h1 : (1 : Fin 2) ∈ C
    · simp [h1, sanitize_simPK_isSome, hs]
    · cases hpk : (sanitizePVWSimState _ _ s.1).simPK <;> simp_all [sanitize_simPK_isSome]
  · dsimp only [pvwIdealStepPMF]
    simp only [h0C, ↓reduceIte]
    cases (sanitizePVWSimState _ _ s.1).simCT with
    | some _ => simp [sanitize_simPK_isSome, hs]
    | none =>
      by_cases h1 : (1 : Fin 2) ∈ C
      · simp only [h1, ↓reduceIte]
        by_cases hok : (F.isElem (desc, pk.a) && F.isElem (desc, pk.b) &&
            s.2.senderMsgs.isSome) = true
        · simp only [hok, ↓reduceIte]
          exact ⟨by trivial,
            support_map_drawn isPK fun _ => by simp only [isPK, sanitize_simPK_isSome, hs]⟩
        · simp [hok, sanitize_simPK_isSome, hs]
      · simp only [h1, ↓reduceIte]
        by_cases hsr : (s.2.senderMsgs.isSome && s.2.receiverChoice.isSome) = true
        · simp only [hsr, ↓reduceIte]
          cases hpk : (sanitizePVWSimState _ _ s.1).simPK with
          | none => simp [hpk] at hpkS
          | some sp =>
            dsimp only
            by_cases heq : pk = sp.pk
            · simp only [heq, ↓reduceIte]
              exact ⟨by trivial,
                support_map_drawn isPK fun _ => by simp only [isPK, sanitize_simPK_isSome]; rfl⟩
            · simp [heq, sanitize_simPK_isSome, hs]
        · simp [hsr, sanitize_simPK_isSome, hs]
  · simp [pvwIdealStepPMF, sanitize_simPK_isSome, hs]
  · dsimp only [pvwIdealStepPMF]
    by_cases hd : ((1 : Fin 2) ∈ C ||
        (sanitizePVWSimState (pvwElemLenBound F.toPrimeOrderGroupFamily desc)
          (F.order desc) s.1).recDone) = true
    · simp [hd, sanitize_simPK_isSome, hs]
    · simp only [hd, Bool.false_eq_true, h0C, ↓reduceIte]
      by_cases hct : ((sanitizePVWSimState (pvwElemLenBound F.toPrimeOrderGroupFamily desc)
          (F.order desc) s.1).simCT == some ct) = true
      · simp [hct, sanitize_simPK_isSome, hs]
      · simp [hct, sanitize_simPK_isSome, hs]
  · dsimp only [pvwIdealStepPMF]
    by_cases hd : ((1 : Fin 2) ∈ C ||
        (sanitizePVWSimState (pvwElemLenBound F.toPrimeOrderGroupFamily desc)
          (F.order desc) s.1).recDone) = true
    · simp [hd, sanitize_simPK_isSome, hs]
    · simp [hd, sanitize_simPK_isSome, hs]
  · simp [pvwIdealStepPMF, sanitize_simPK_isSome, hs]
  · simp [pvwIdealStepPMF, sanitize_simPK_isSome, hs]

private theorem pvwIdealStepPMF_pk2_fresh_deliverPK (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) {C : Finset (Fin 2)} (h0C : (0 : Fin 2) ∉ C)
    (dPK1 : PMF (ZMod (F.order desc)))
    (dPK2 : PMF (ZMod (F.order desc) × ZMod (F.order desc)))
    (dCT : PMF ((ZMod (F.order desc) × ZMod (F.order desc)) ×
      (ZMod (F.order desc) × ZMod (F.order desc))))
    (pk : PVWRecvMsg) (s : PVWSimState × OTState Bool) (hs : s.1.simPK.isSome = false) :
    (pvwIdealStepPMF F desc C dPK1 dPK2 dCT (.inr (.inr (.inl (.deliverPK pk)))) s).bind
        (fun p => (writeOnceRelate (fun x : PVWSimState × OTState Bool => x.1.simPK.isSome)
          dPK2 p.2).map (p.1, ·)) =
      dPK2.bind fun r =>
        (pvwIdealStepPMF F desc C dPK1 (PMF.pure r) dCT
          (.inr (.inr (.inl (.deliverPK pk)))) s).map fun p =>
          (p.1, (p.2, if p.2.1.simPK.isSome then none else some r)) := by
  let isPK : PVWSimState × OTState Bool → Bool := fun x => x.1.simPK.isSome
  have hpkN : (sanitizePVWSimState (pvwElemLenBound F.toPrimeOrderGroupFamily desc)
      (F.order desc) s.1).simPK = none :=
    Option.isNone_iff_eq_none.mp
      (Option.isSome_eq_false_iff.mp (by rw [sanitize_simPK_isSome]; exact hs))
  have hss : (sanitizePVWSimState (pvwElemLenBound F.toPrimeOrderGroupFamily desc) (F.order desc)
      (sanitizePVWSimState (pvwElemLenBound F.toPrimeOrderGroupFamily desc)
        (F.order desc) s.1)).simPK.isSome = false := by simp only [sanitize_simPK_isSome, hs]
  dsimp only [pvwIdealStepPMF]; simp only [h0C, ↓reduceIte]
  cases (sanitizePVWSimState _ _ s.1).simCT with
  | some _ => exact writeOnce_fresh_pure isPK _ hss
  | none =>
    by_cases h1 : (1 : Fin 2) ∈ C
    · simp only [h1, ↓reduceIte]
      by_cases hok : (F.isElem (desc, pk.a) && F.isElem (desc, pk.b) &&
          s.2.senderMsgs.isSome) = true
      · simp only [hok, ↓reduceIte]
        exact writeOnce_fresh_map _ _ fun _ => by simp only [sanitize_simPK_isSome, hs]
      · simpa only [hok, Bool.false_eq_true, ↓reduceIte] using writeOnce_fresh_pure isPK _ hss
    · simp only [h1, hpkN, ↓reduceIte]
      by_cases hsr : (s.2.senderMsgs.isSome && s.2.receiverChoice.isSome) = true
      · simp only [hsr, ↓reduceIte, PMF.pure_bind]
        refine writeOnce_fresh_draw (fun w => _) fun w p hp => ?_
        by_cases heq : pk =
            { a := F.smul (desc, w.1.val, F.encode desc (F.generator desc)),
              b := F.smul (desc, w.2.val, F.encode desc (F.generator desc)) }
        · simp only [heq, ↓reduceIte, PMF.mem_support_map_iff] at hp
          rcases hp with ⟨_, _, rfl⟩; simp [sanitize_simPK_isSome]
        · simp only [heq, ↓reduceIte, PMF.mem_support_pure_iff] at hp
          subst hp; simp [sanitize_simPK_isSome]
      · simpa only [hsr, Bool.false_eq_true, ↓reduceIte] using writeOnce_fresh_pure isPK _ hss

private theorem pvwIdealStepPMF_pk2_fresh (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    {C : Finset (Fin 2)} (h0C : (0 : Fin 2) ∉ C) (dPK1 : PMF (ZMod (F.order desc)))
    (dPK2 : PMF (ZMod (F.order desc) × ZMod (F.order desc)))
    (dCT : PMF ((ZMod (F.order desc) × ZMod (F.order desc)) ×
      (ZMod (F.order desc) × ZMod (F.order desc))))
    (q) (s : PVWSimState × OTState Bool) (hs : s.1.simPK.isSome = false) :
    (pvwIdealStepPMF F desc C dPK1 dPK2 dCT q s).bind
        (fun p => (writeOnceRelate (fun x : PVWSimState × OTState Bool => x.1.simPK.isSome)
          dPK2 p.2).map (p.1, ·)) =
      dPK2.bind fun r => (pvwIdealStepPMF F desc C dPK1 (PMF.pure r) dCT q s).map fun p =>
        (p.1, (p.2, if p.2.1.simPK.isSome then none else some r)) := by
  let isPK : PVWSimState × OTState Bool → Bool := fun x => x.1.simPK.isSome
  have hpkN : (sanitizePVWSimState (pvwElemLenBound F.toPrimeOrderGroupFamily desc)
      (F.order desc) s.1).simPK = none :=
    Option.isNone_iff_eq_none.mp
      (Option.isSome_eq_false_iff.mp (by rw [sanitize_simPK_isSome]; exact hs))
  have hss : (sanitizePVWSimState (pvwElemLenBound F.toPrimeOrderGroupFamily desc) (F.order desc)
      (sanitizePVWSimState (pvwElemLenBound F.toPrimeOrderGroupFamily desc)
        (F.order desc) s.1)).simPK.isSome = false := by simp only [sanitize_simPK_isSome, hs]
  rcases q with ⟨i, x⟩ | _ | (⟨⟩ | pk | ⟨⟩ | ct | ⟨⟩) | ⟨i, ⟨⟩⟩ | ⟨⟩
  · dsimp only [pvwIdealStepPMF]
    by_cases hi : i ∈ C
    · simpa only [hi, ↓reduceIte] using writeOnce_fresh_pure isPK _ hs
    · simpa only [hi, ↓reduceIte] using writeOnce_fresh_map _ _ fun _ => hs
  · exact writeOnce_fresh_pure isPK _ hss
  · dsimp only [pvwIdealStepPMF]
    by_cases h1 : (1 : Fin 2) ∈ C
    · simpa only [h1, ↓reduceIte] using writeOnce_fresh_pure isPK _ hss
    · simp only [h1, hpkN, h0C, ↓reduceIte]
      by_cases hrc : s.2.receiverChoice.isSome = true
      · simp only [hrc, ↓reduceIte, ← PMF.bind_pure_comp, PMF.pure_bind]
        exact writeOnce_fresh_draw (fun r => PMF.pure _) (by simp [sanitize_simPK_isSome])
      · simpa only [hrc, Bool.false_eq_true, ↓reduceIte] using writeOnce_fresh_pure isPK _ hss
  · exact pvwIdealStepPMF_pk2_fresh_deliverPK F desc h0C dPK1 dPK2 dCT pk s hs
  · exact writeOnce_fresh_pure isPK _ hss
  · dsimp only [pvwIdealStepPMF]
    by_cases hd : ((1 : Fin 2) ∈ C ||
        (sanitizePVWSimState (pvwElemLenBound F.toPrimeOrderGroupFamily desc)
          (F.order desc) s.1).recDone) = true
    · simpa only [hd, ↓reduceIte] using writeOnce_fresh_pure isPK _ hss
    · simp only [hd, Bool.false_eq_true, h0C, ↓reduceIte]
      by_cases hct : ((sanitizePVWSimState (pvwElemLenBound F.toPrimeOrderGroupFamily desc)
          (F.order desc) s.1).simCT == some ct) = true
      · simpa only [hct, ↓reduceIte] using
          writeOnce_fresh_pure isPK _ (by simp only [isPK, sanitize_simPK_isSome, hs])
      · simpa only [hct, Bool.false_eq_true, ↓reduceIte] using writeOnce_fresh_pure isPK _ hss
  · dsimp only [pvwIdealStepPMF]
    by_cases hd : ((1 : Fin 2) ∈ C ||
        (sanitizePVWSimState (pvwElemLenBound F.toPrimeOrderGroupFamily desc)
          (F.order desc) s.1).recDone) = true
    · simpa only [hd, ↓reduceIte] using writeOnce_fresh_pure isPK _ hss
    · simpa only [hd, Bool.false_eq_true, ↓reduceIte] using
        writeOnce_fresh_pure isPK _ (by simp only [isPK, sanitize_simPK_isSome, hs])
  · exact writeOnce_fresh_pure isPK _ hss
  · exact writeOnce_fresh_pure isPK _ hss

private theorem pvwIdealStepPMF_writeOnce_pk2 (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    {C : Finset (Fin 2)} (h0C : (0 : Fin 2) ∉ C)
    (dPK1 : PMF (ZMod (F.order desc)))
    (dPK2 : PMF (ZMod (F.order desc) × ZMod (F.order desc)))
    (dCT : PMF ((ZMod (F.order desc) × ZMod (F.order desc)) ×
      (ZMod (F.order desc) × ZMod (F.order desc))))
    (s₀ : PVWSimState) (hpk₀ : s₀.simPK = none) (prog : ProbOracleComp PVWExecSpec Bool) :
    (ProbOracleComp.runWith (pvwIdealStepPMF F desc C dPK1 dPK2 dCT) prog (s₀, {})).map Prod.fst =
      dPK2.bind fun r =>
        (ProbOracleComp.runWith
          (writeOnceEager (fun d => pvwIdealStepPMF F desc C dPK1 d dCT)
            (fun s => s.1.simPK.isSome) (0, 0)) prog ((s₀, {}), some r)).map Prod.fst :=
  runWith_writeOnce_eq_bind (fun d => pvwIdealStepPMF F desc C dPK1 d dCT)
    (fun s => s.1.simPK.isSome) (0, 0) dPK2 (s₀, {}) (by simp [hpk₀])
    (pvwIdealStepPMF_pk2_spent F desc h0C dPK1 dPK2 dCT)
    (pvwIdealStepPMF_pk2_fresh F desc h0C dPK1 dPK2 dCT) prog

private theorem eval_pvwIdealFromInitWith_eq_runWith (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (C : Finset (Fin 2)) (sampleE : ProbComp ℕ)
    (dE : PMF (ZMod (F.order desc))) (hE : sampleE.eval = dE.map ZMod.val)
    (s₀ : PVWSimState) (prog : ProbOracleComp PVWExecSpec Bool) :
    ((pvwIdealFromInitWith F desc C sampleE sampleE s₀).run prog).eval =
      (ProbOracleComp.runWith (pvwIdealStepPMF F desc C dE (pmfPair dE) (pmfQuad dE)) prog
        (s₀, {})).map Prod.fst := by
  rw [SSP.eval_run_eq_runWith_of_pure_init _ (s₀, ({} : OTState Bool)) (ProbComp.eval_pure _)]
  have hf : (fun q st => Machine.closeEval
      (((pvwIdealFromInitWith F desc C sampleE sampleE s₀).handle q).run st)) =
      pvwIdealStepPMF F desc C dE (pmfPair dE) (pmfQuad dE) :=
    funext fun q => funext fun st =>
      closeEval_pvwIdealFromInitWith_eq F desc C sampleE sampleE dE dE hE hE s₀ q st
  rw [hf]; rfl

/-- Statistical distance between `pvwIdealFromInitSampled` (`F.sampleExp`) and `pvwIdealFromInit`
(`pvwUnifExp`) from a fixed initial state `s₀` with `s₀.simPK = none` and `s₀.simCT = none`: `0`
(`C = {0, 1}`), `≤ 1 / 2 ^ κ` (`C = {0}`), `≤ 4 / 2 ^ κ` (`C = {1}`), `≤ 6 / 2 ^ κ` (`C = ∅`). -/
theorem advantage_pvwIdealFromInit_ideal_le (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (C : Finset (Fin 2)) (s₀ : PVWSimState)
    (hpk₀ : s₀.simPK = none) (hct₀ : s₀.simCT = none)
    (prog : ProbOracleComp PVWExecSpec Bool) :
    Game.advantage ((pvwIdealFromInitSampled F d κ C s₀).run prog).eval
      ((pvwIdealFromInit F d κ C s₀).run prog).eval ≤
      (if (1 : Fin 2) ∈ C then (0 : ℝ≥0)
        else if (0 : Fin 2) ∈ C then 1 / 2 ^ κ else 2 / 2 ^ κ) +
      (if (0 : Fin 2) ∈ C then (0 : ℝ≥0) else 4 / 2 ^ κ) := by
  let Fp := F.toPrimeOrderGroupFamily; let desc := d κ
  let dS := sampleExpLaw Fp κ desc
  let dU := PMF.uniformOfFintype (ZMod (F.order desc))
  have hU : (pvwUnifExp (F.order desc)).eval = dU.map ZMod.val :=
    (PMF.bind_pure _).symm.trans
      ((bind_eval_pvwUnifExp (F.order desc) PMF.pure).trans (PMF.bind_pure_comp ZMod.val dU))
  rw [pvwIdealFromInitSampled, pvwIdealFromInit,
    eval_pvwIdealFromInitWith_eq_runWith F desc C _ dS (eval_sampleExp_eq_map_val Fp κ desc),
    eval_pvwIdealFromInitWith_eq_runWith F desc C _ dU hU]
  refine (Game.advantage_triangle _
    ((ProbOracleComp.runWith (pvwIdealStepPMF F desc C dU (pmfPair dU) (pmfQuad dS)) prog
      (s₀, {})).map Prod.fst) _).trans (add_le_add ?_ ?_)
  · by_cases h1C : (1 : Fin 2) ∈ C
    · have heq : pvwIdealStepPMF F desc C dS (pmfPair dS) (pmfQuad dS) =
          pvwIdealStepPMF F desc C dU (pmfPair dU) (pmfQuad dS) := by
        funext q st; rcases q with _ | _ | (⟨⟩ | pk | ⟨⟩ | ct | ⟨⟩) | _ | _ <;> try rfl
        · simp [pvwIdealStepPMF, h1C]
        · dsimp only [pvwIdealStepPMF]; by_cases h0 : (0 : Fin 2) ∈ C <;> simp [h0, h1C]
        · simp [pvwIdealStepPMF, h1C]
      simp [h1C, heq]
    · by_cases h0C : (0 : Fin 2) ∈ C
      · have heq2 : pvwIdealStepPMF F desc C dS (pmfPair dS) (pmfQuad dS) =
            pvwIdealStepPMF F desc C dS (pmfPair dU) (pmfQuad dS) := by
          funext q st; rcases q with _ | _ | (⟨⟩ | pk | ⟨⟩ | ct | ⟨⟩) | _ | _ <;> try rfl
          · dsimp only [pvwIdealStepPMF]; simp only [h1C, h0C, ↓reduceIte]
          · simp [pvwIdealStepPMF, h0C]
        simp only [h1C, h0C, ↓reduceIte]
        rw [heq2, pvwIdealStepPMF_writeOnce_pk1 _ _ h0C _ _ _ _ hpk₀,
          pvwIdealStepPMF_writeOnce_pk1 _ _ h0C _ _ _ _ hpk₀]
        exact advantage_bind_sampleExpLaw_le Fp κ desc _
      · have heq1 : pvwIdealStepPMF F desc C dS (pmfPair dS) (pmfQuad dS) =
            pvwIdealStepPMF F desc C dU (pmfPair dS) (pmfQuad dS) := by
          funext q st; rcases q with _ | _ | (⟨⟩ | pk | ⟨⟩ | ct | ⟨⟩) | _ | _ <;> try rfl
          · dsimp only [pvwIdealStepPMF]; simp only [h1C, h0C, ↓reduceIte]
          · dsimp only [pvwIdealStepPMF]; simp [h1C, h0C]
        simp only [h1C, h0C, ↓reduceIte]
        rw [heq1, pvwIdealStepPMF_writeOnce_pk2 _ _ h0C _ _ _ _ hpk₀,
          pvwIdealStepPMF_writeOnce_pk2 _ _ h0C _ _ _ _ hpk₀]
        exact advantage_bind_pmfPair_sampleExpLaw_le Fp κ desc _
  · by_cases h0C : (0 : Fin 2) ∈ C
    · have heq : pvwIdealStepPMF F desc C dU (pmfPair dU) (pmfQuad dS) =
          pvwIdealStepPMF F desc C dU (pmfPair dU) (pmfQuad dU) := by
        funext q st; rcases q with _ | _ | (⟨⟩ | pk | ⟨⟩ | ct | ⟨⟩) | _ | _ <;>
          simp [pvwIdealStepPMF, h0C]
      simp [h0C, heq]
    · simp only [h0C, ↓reduceIte]
      rw [pvwIdealStepPMF_writeOnce_ct _ _ _ _ _ _ _ hct₀,
        pvwIdealStepPMF_writeOnce_ct _ _ _ _ _ _ _ hct₀]
      exact advantage_bind_pmfQuad_sampleExpLaw_le Fp κ desc _

end PVWOTInternal

open PVWOTInternal

/-! ### Fixed-CRS reduction for `pvwOTProtocol` -/

private noncomputable abbrev fcrsMach (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) :=
  corruptRouter C ((fcrs 2 (pvwRealCRS F.toPrimeOrderGroupFamily d)).toProtocol κ C)

private noncomputable def evalPVWFcrs {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (C : Finset (Fin 2))
    (p : ProbOracleComp (partySpec 2 Unit PVWCRS) α) (crs : PVWCRS) : PMF (α × PVWCRS) :=
  Machine.closeEval ((fcrsMach F d κ C).runFrom (liftParty p) (crs : (fcrsMach F d κ C).State))

private theorem evalPVWFcrs_pure {α : Type} (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (a : α) (crs : PVWCRS) :
    evalPVWFcrs F d κ C (pure a) crs = PMF.pure (a, crs) := rfl

private theorem evalPVWFcrs_bind {α β : Type} (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (p : ProbOracleComp (partySpec 2 Unit PVWCRS) α)
    (k : α → ProbOracleComp (partySpec 2 Unit PVWCRS) β) (crs : PVWCRS) :
    evalPVWFcrs F d κ C (p >>= k) crs =
      (evalPVWFcrs F d κ C p crs).bind fun x => evalPVWFcrs F d κ C (k x.1) x.2 := by
  let M := fcrsMach F d κ C
  let s : M.State := crs
  exact (congrArg (fun prog => Machine.closeEval (M.runFrom prog s))
    (liftParty_bind p k)).trans
    ((congrArg Machine.closeEval (Machine.runFrom_bind M _ _ s)).trans
      (Machine.closeEval_bind _ _))

private theorem evalPVWFcrs_sample {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (C : Finset (Fin 2)) (sp : ProbComp α) (crs : PVWCRS) :
    evalPVWFcrs F d κ C (ProbOracleComp.sample sp) crs = sp.eval.map (·, crs) := by
  let M := fcrsMach F d κ C
  let s : M.State := crs
  exact (congrArg (fun prog => Machine.closeEval (M.runFrom prog s))
    (liftParty_sample sp)).trans
    ((congrArg Machine.closeEval (Machine.runFrom_sample M sp s)).trans
      ((Machine.closeEval_map _ _).trans (congrArg (PMF.map _) (Machine.closeEval_sample sp))))

private theorem evalPVWFcrs_query_of_notMem (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∉ C) (crs : PVWCRS) :
    evalPVWFcrs F d κ C (ProbOracleComp.query (spec := partySpec 2 Unit PVWCRS) (i, ())) crs =
      PMF.pure (some crs, crs) := by
  let M := fcrsMach F d κ C
  let s : M.State := crs
  have h1 : M.runFrom (liftParty (ProbOracleComp.query (i, ()))) s =
      (M.handle (.inl (i, ()))).run s := by
    rw [liftParty_query, queryParty]; exact Machine.runFrom_query M (.inl (i, ())) s
  have h2 : M.handle (.inl (i, ())) =
      ((fcrs 2 (pvwRealCRS F.toPrimeOrderGroupFamily d)).toProtocol κ C).handle (.inl (i, ())) :=
    corruptRouter_handle_inl_of_notMem C _ hi ()
  exact (congrArg Machine.closeEval (h1.trans (congrArg (StateT.run · s) h2))).trans
    ((Machine.closeEval_sample (pure (some crs, crs))).trans (ProbComp.eval_pure _))

private noncomputable abbrev fixedCRSWithSample (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (C : Finset (Fin 2)) : Machine OracleSpec.empty PVWExecSpec :=
  paramInitMachine (pvwRealCRS F.toPrimeOrderGroupFamily d κ) ({} : PVWState)
    fun crs => (pvwFixedCRSMachine F (d κ) crs κ C).handle

private theorem closeEval_stateT_map {S α β : Type} (f : α → β)
    (m : StateT S (ProbOracleComp OracleSpec.empty) α) (s : S) :
    Machine.closeEval ((f <$> m).run s) =
      (Machine.closeEval (m.run s)).map fun p => (f p.1, p.2) := by
  rw [StateT.run_map, Machine.closeEval_map]

private theorem fixedCRS_step_inl (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : OTInput Bool) (st : PVWState) (crs : PVWCRS) :
    Machine.closeEval (((corruptRouter C (pvwOTProtocol F d κ C)).handle (.inl (i, x))).run
        (st, crs)) =
      Machine.closeEval (((fixedCRSWithSample F d κ C).handle (.inl (i, x))).run (st, crs)) := by
  by_cases hi : i ∈ C
  · rw [corruptRouter_handle_inl_of_mem _ _ hi]
    simp only [fixedCRSWithSample, paramInitMachine, pvwFixedCRSMachine, pvwFixedCRSMachineWith,
      hi, ↓reduceIte, StateT.run, map_pure, Machine.closeEval_pure]; rfl
  · rw [corruptRouter_handle_inl_of_notMem _ _ hi]
    change Machine.closeEval ((((hybridWrap (pvwOTHybrid F d κ C)).comp
      (fcrsMach F d κ C)).handle (.inl (i, x))).run (st, crs)) = _
    rw [Machine.closeEval_comp_handle (hybridWrap (pvwOTHybrid F d κ C)) (fcrsMach F d κ C)
      (.inl (i, x)) st crs]
    change (evalPVWFcrs F d κ C (((pvwOTHybrid F d κ C).handle (.inl (i, x))).run st)
      crs).map (fun ((r, st'), crs') => (r, (st', crs'))) = _
    dsimp only [pvwOTHybrid, pvwOTHybridAtWith, fixedCRSWithSample, paramInitMachine,
      pvwFixedCRSMachine, pvwFixedCRSMachineWith, StateT.run]
    simp only [hi, ↓reduceIte]
    by_cases hi0 : i = 0
    · subst hi0; cases x <;> cases st.senderMsgs <;>
        simp only [↓reduceIte, evalPVWFcrs_pure, PMF.pure_map, map_pure, Machine.closeEval_pure]
    · have hi1 : i = 1 := by fin_cases i <;> [exact (hi0 rfl).elim; rfl]
      subst hi1; simp only [hi0, ↓reduceIte]
      cases x with
      | choose b => cases st.recvChoice with
        | none =>
          simp only [evalPVWFcrs_bind, evalPVWFcrs_query_of_notMem F d κ hi, PMF.pure_bind,
            evalPVWFcrs_sample, evalPVWFcrs_pure, PMF.bind_map, PMF.map_bind, PMF.pure_map,
            Machine.closeEval_map, Machine.closeEval_bind, Machine.closeEval_sample,
            Machine.closeEval_pure, Function.comp_def]
        | some _ => simp only [evalPVWFcrs_pure, PMF.pure_map, map_pure, Machine.closeEval_pure]
      | query | send _ =>
        simp only [evalPVWFcrs_pure, PMF.pure_map, map_pure, Machine.closeEval_pure]

private theorem fixedCRS_step_net (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (nq : PVWNetQ) (st : PVWState) (crs : PVWCRS) :
    Machine.closeEval (((corruptRouter C (pvwOTProtocol F d κ C)).handle
        (.inr (.inr (.inl nq)))).run (st, crs)) =
      Machine.closeEval (((fixedCRSWithSample F d κ C).handle
        (.inr (.inr (.inl nq)))).run (st, crs)) := by
  let M := fcrsMach F d κ C; let s : M.State := crs
  let P := pvwOTProtocol F d κ C; let ps : P.State := (st, crs)
  let H := pvwOTHybrid F d κ C; let hst : H.State := st
  have hL : Machine.closeEval (((corruptRouter C P).handle (.inr (.inr (.inl nq)))).run ps) =
      (evalPVWFcrs F d κ C ((H.handle (.inr nq)).run hst) crs).map
        (fun ((r, st'), crs') => (.inr (.inl r), ((st', crs') : PVWState × PVWCRS))) := by
    change Machine.closeEval ((Sum.inr <$> P.handle (.inr (.inl nq))).run ps) = _
    rw [closeEval_stateT_map]
    have h2 : Machine.closeEval ((P.handle (.inr (.inl nq))).run ps) =
        (evalPVWFcrs F d κ C ((H.handle (.inr nq)).run hst) crs).map
          (fun ((r, st'), crs') => (.inl r, ((st', crs') : P.State))) := by
      change Machine.closeEval (Equiv.prodAssoc _ _ _ <$>
        M.runFrom (liftParty ((Sum.inl <$> H.handle (.inr nq)).run hst)) s) = _
      rw [StateT.run_map, liftParty_map, Machine.runFrom_map, Machine.closeEval_map,
        Machine.closeEval_map, PMF.map_comp]; rfl
    rw [h2, PMF.map_comp]; rfl
  refine hL.trans ?_
  change (evalPVWFcrs F d κ C (((pvwOTHybrid F d κ C).handle (.inr nq)).run st) crs).map
    (fun ((r, st'), crs') => (.inr (.inl r), ((st', crs') : PVWState × PVWCRS))) =
      Machine.closeEval (((fixedCRSWithSample F d κ C).handle
        (.inr (.inr (.inl nq)))).run (st, crs))
  dsimp only [pvwOTHybrid, pvwOTHybridAtWith, fixedCRSWithSample, paramInitMachine,
    pvwFixedCRSMachine, pvwFixedCRSMachineWith, StateT.run]
  cases nq with
  | readPK | readCT =>
    simp only [evalPVWFcrs_pure, PMF.pure_map, map_pure, Machine.closeEval_pure]
  | deliverPK pk =>
    by_cases h0 : (0 : Fin 2) ∈ C
    · simp only [h0, ↓reduceIte, evalPVWFcrs_pure, PMF.pure_map, map_pure, Machine.closeEval_pure]
    · simp only [h0, ↓reduceIte]
      cases st.senderMsgs <;> cases st.senderCT <;>
        simp only [evalPVWFcrs_pure, PMF.pure_map, map_pure, Machine.closeEval_pure]
      split_ifs <;>
        simp only [evalPVWFcrs_bind, evalPVWFcrs_query_of_notMem F d κ h0, PMF.pure_bind,
          evalPVWFcrs_sample, evalPVWFcrs_pure, PMF.bind_map, PMF.map_bind, PMF.pure_map,
          Machine.closeEval_map, Machine.closeEval_bind, Machine.closeEval_sample,
          Machine.closeEval_pure, map_pure, Function.comp_def]
  | deliverCT ct =>
    by_cases h1 : (1 : Fin 2) ∈ C
    · simp only [h1, ↓reduceIte, evalPVWFcrs_pure, PMF.pure_map, map_pure, Machine.closeEval_pure]
    · simp only [h1, ↓reduceIte]; cases st.recvOut <;> cases st.recvChoice <;>
        (split_ifs <;>
          simp only [evalPVWFcrs_pure, PMF.pure_map, map_pure, Machine.closeEval_pure])
  | abort =>
    by_cases h1 : (1 : Fin 2) ∈ C
    · simp only [h1, ↓reduceIte, evalPVWFcrs_pure, PMF.pure_map, map_pure, Machine.closeEval_pure]
    · simp only [h1, ↓reduceIte]; cases st.recvOut <;>
        simp only [evalPVWFcrs_pure, PMF.pure_map, map_pure, Machine.closeEval_pure]

private theorem fixedCRS_step_fcrs (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (q : RoutedNetQ 2 Unit Unit) (st : PVWState) (crs : PVWCRS)
    (hcrs : pvwClampCRS (pvwElemLenBound F.toPrimeOrderGroupFamily (d κ)) crs = crs) :
    Machine.closeEval (((corruptRouter C (pvwOTProtocol F d κ C)).handle
        (.inr (.inr (.inr q)))).run (st, crs)) =
      Machine.closeEval (((fixedCRSWithSample F d κ C).handle
        (.inr (.inr (.inr q)))).run (st, crs)) := by
  let M := fcrsMach F d κ C; let s : M.State := crs
  let P := pvwOTProtocol F d κ C; let ps : P.State := (st, crs)
  let stH : (hybridWrap (NQ := RoutedNetQ 2 Unit Unit) (NR := RoutedNetR PVWCRS PVWCRS)
      (pvwOTHybrid F d κ C)).State := st
  let F0 := (fcrs 2 (pvwRealCRS F.toPrimeOrderGroupFamily d)).toProtocol κ C
  let s0 : F0.State := crs
  change Machine.closeEval ((Sum.inr <$> P.handle (.inr (.inr q))).run ps) = _
  rw [closeEval_stateT_map]
  have h2 : Machine.closeEval ((P.handle (.inr (.inr q))).run ps) =
      (Machine.closeEval ((M.handle (.inr q)).run s)).map
        fun p => (.inr p.1, ((stH, p.2) : P.State)) := by
    change Machine.closeEval (Equiv.prodAssoc _ _ _ <$>
      M.runFrom ((fun r => (Sum.inr r, stH)) <$> ProbOracleComp.query (.inr q)) s) = _
    rw [Machine.runFrom_map, Machine.runFrom_query, Machine.closeEval_map, Machine.closeEval_map,
      PMF.map_comp]; rfl
  let r : RoutedNetR PVWCRS PVWCRS := match q with
    | .inl (i, ()) => .inl (if i ∈ C then some crs else none)
    | .inr () => .inr crs
  have hm : Machine.closeEval ((M.handle (.inr q)).run s) = PMF.pure (r, s) := by
    rcases q with ⟨i, ⟨⟩⟩ | ⟨⟩
    · by_cases hi : i ∈ C
      · simp only [r, hi, ↓reduceIte]
        rw [congrArg Machine.closeEval (congrArg (StateT.run · s)
          (corruptRouter_handle_inr_inl_of_mem C F0 hi ()))]
        change Machine.closeEval ((Sum.inl <$> F0.handle (.inl (i, ()))).run s0) = _
        rw [closeEval_stateT_map]
        simp only [F0, fcrs, IdealFunctionality.toProtocol, StateT.run, Machine.closeEval_sample,
          ProbComp.eval_pure, PMF.pure_map, s0, s]; rfl
      · simp only [r, hi, ↓reduceIte]
        rw [congrArg Machine.closeEval (congrArg (StateT.run · s)
          (corruptRouter_handle_inr_inl_of_notMem C F0 hi ()))]
        exact Machine.closeEval_pure _
    · rw [congrArg Machine.closeEval (congrArg (StateT.run · s)
        (corruptRouter_handle_inr_inr C F0 ()))]
      change Machine.closeEval ((Sum.inr <$> F0.handle (.inr ())).run s0) = _
      rw [closeEval_stateT_map]
      simp only [r, F0, fcrs, IdealFunctionality.toProtocol, StateT.run, Machine.closeEval_sample,
        ProbComp.eval_pure, PMF.pure_map, s0, s]; rfl
  rw [h2, hm, PMF.pure_map]
  refine (PMF.pure_map _ _).trans ?_
  rcases q with ⟨i, ⟨⟩⟩ | ⟨⟩ <;>
    simp only [r, fixedCRSWithSample, paramInitMachine, pvwFixedCRSMachine,
      pvwFixedCRSMachineWith, hcrs, StateT.run, map_pure, Machine.closeEval_pure] <;> rfl

/-- Running `pvwOTProtocol` with `dummyAdversary` is identically distributed to sampling `crs` from
`pvwRealCRS` and running `pvwFixedCRSMachine` on that fixed `crs`. -/
theorem eval_exec_pvwOTProtocol_eq_fixedCRS (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (C : Finset (Fin 2)) (prog : ProbOracleComp PVWExecSpec Bool) :
    ((corruptRouter C (pvwOTProtocol F d κ C)).run prog).eval =
      (pvwRealCRS F.toPrimeOrderGroupFamily d κ).eval.bind fun crs =>
        ((pvwFixedCRSMachine F (d κ) crs κ C).run prog).eval := by
  let M₁ := corruptRouter C (pvwOTProtocol F d κ C)
  let M₂ := fixedCRSWithSample F d κ C
  let castS : M₂.State → M₁.State := fun s => s
  let Inv : M₂.State → Prop := fun s =>
    pvwClampCRS (pvwElemLenBound F.toPrimeOrderGroupFamily (d κ)) s.2 = s.2
  have hstep : ∀ q (s : M₂.State), Inv s →
      Machine.closeEval ((M₁.handle q).run (castS s)) =
        Machine.closeEval ((M₂.handle q).run s) := by
    intro q ⟨st, crs⟩ hcrs
    rcases q with ⟨i, x⟩ | ⟨i, x⟩ | nq | fq
    · exact fixedCRS_step_inl F d κ C i x st crs
    · by_cases hi : i ∈ C
      · let P := pvwOTProtocol F d κ C; let ps : P.State := (st, crs)
        rw [congrArg Machine.closeEval (congrArg (StateT.run · (castS (st, crs)))
          (corruptRouter_handle_inr_inl_of_mem C P hi x))]
        change Machine.closeEval ((Sum.inl <$> P.handle (.inl (i, x))).run ps) = _
        rw [closeEval_stateT_map]
        have hp : (P.handle (.inl (i, x))).run ps = pure (none, ps) := by
          simp only [P, ps, pvwOTProtocol, compose, Machine.comp, hybridWrap, pvwOTHybrid,
            pvwOTHybridAtWith, hi, ↓reduceIte, StateT.run, liftParty_pure]; rfl
        rw [hp, Machine.closeEval_pure, PMF.pure_map]; rfl
      · rw [congrArg Machine.closeEval (congrArg (StateT.run · (castS (st, crs)))
          (corruptRouter_handle_inr_inl_of_notMem C (pvwOTProtocol F d κ C) hi x))]
        exact (Machine.closeEval_pure _).trans rfl
    · exact fixedCRS_step_net F d κ C nq st crs
    · exact fixedCRS_step_fcrs F d κ C fq st crs hcrs
  have hkeep : ∀ q (s : M₂.State), Inv s →
      ∀ y ∈ (Machine.closeEval ((M₂.handle q).run s)).support, Inv y.2 := by
    intro q ⟨st, crs⟩ hcrs ⟨r, st', crs'⟩ hy
    change (r, (st', crs')) ∈ (Machine.closeEval (((fun x => (x.1, (x.2, crs))) <$>
      ((pvwFixedCRSMachine F (d κ) crs κ C).handle q).run st))).support at hy
    rw [Machine.closeEval_map, PMF.mem_support_map_iff] at hy
    rcases hy with ⟨_, _, h⟩; cases h; exact hcrs
  have hinit : M₁.init.eval = M₂.init.eval.bind (fun s => PMF.pure (castS s)) := by
    simp only [M₁, M₂, castS, corruptRouter, pvwOTProtocol, compose, Machine.comp,
      hybridWrap, pvwOTHybrid, pvwOTHybridAtWith, fcrs, IdealFunctionality.toProtocol,
      fixedCRSWithSample, paramInitMachine, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbComp.eval_map, PMF.pure_bind, Function.comp_def, ← PMF.bind_pure_comp]
    exact (PMF.bind_pure _).symm
  have heq : (M₁.run prog).eval = (M₂.run prog).eval :=
    Machine.eval_run_eq_of_kernel M₁ M₂ Inv (fun s => PMF.pure (castS s))
      (fun q s hs => by
        rw [PMF.pure_bind, hstep q s hs]
        simp only [PMF.pure_map]; exact (PMF.bind_pure _).symm)
      hkeep hinit
      (fun s hs => by
        obtain ⟨st, crs⟩ := s
        have hs' : (st, crs) ∈
            ((pvwRealCRS F.toPrimeOrderGroupFamily d κ).eval.map (({}, ·))).support := by
          rw [← ProbComp.eval_map]; exact hs
        rw [pvwRealCRS_eval, PMF.map_bind, PMF.mem_support_bind_iff] at hs'
        rcases hs' with ⟨α, _, hs'⟩
        rw [PMF.map_bind, PMF.mem_support_bind_iff] at hs'
        rcases hs' with ⟨y, _, hs'⟩
        rw [PMF.pure_map, PMF.mem_support_pure_iff] at hs'
        cases hs'
        exact pvwClampCRS_ofExponents F.toPrimeOrderGroupFamily (d κ) α y (α * y)) prog
  exact heq.trans (eval_run_paramInitMachine (pvwRealCRS F.toPrimeOrderGroupFamily d κ)
    ({} : PVWState) (fun crs => (pvwFixedCRSMachine F (d κ) crs κ C).handle) prog)

end Cslib.Crypto.Protocols.UC
