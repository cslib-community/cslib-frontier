/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.Core
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# CRS-Hybrid Dual-Mode DDH Commitment: Completeness and Binding

This module proves the fixed-CRS reduction, honest completeness, exact both-corrupt simulation, and
unconditional corrupt-committer statistical binding for
`Cslib.Crypto.Protocols.UC.crsCommitProtocol` against `Cslib.Crypto.Protocols.UC.fcom`
(`fcomVal 0 Bool`) with simulator `Cslib.Crypto.Protocols.UC.crsCommitSim`, in the single-session
local $\mathcal{F}_{\mathrm{crs}}$-hybrid model (#8377):

* **Fixed-CRS reduction** (`eval_exec_crsCommitProtocol_eq_fixedCRS`): from the designated initial
  states, evaluating `corruptRouter C (crsCommitProtocol F d κ C)` is identically distributed to
  sampling the CRS once via `crsSample F d κ` and running `fixedCRSMachine` (using the matching
  sampler `F.sampleExp κ (d κ)`).
* **Honest completeness** (`eval_exec_crsCommit_honestEnv`): the 8-step honest environment
  `honestCRSCommitEnv b` outputs `true` with probability `1` for every `κ`, `z`, and `b : Bool`.
* **Both corrupted (`0 ∈ C ∧ 1 ∈ C`)** (`eval_exec_crsCommit_corruptBoth`): exact `0`-error PMF
  equality between real and ideal executions for every environment, even under approximate exponent
  sampling.
* **Corrupted committer (`0 ∈ C ∧ 1 ∉ C`)** (`advantage_crsCommit_corruptCommitter_le`):
  unconditional pointwise distinguishing advantage at most `(F.order (d κ))⁻¹ + 1 / 2 ^ κ` for
  every (even unbounded) environment `Z` and auxiliary input `z`.

## Scope notes

All theorems in this module are unconditional in the static-corruption single-session port model
(#8377) with an authenticated `0 → 1` commitment channel and approximate exponent sampling
(`PrimeOrderGroupFamily.sampleExp`); no DDH assumption, environment call budget, or running-time
premise enters the corrupt-committer bound (in particular, at `κ = 0` the bound can exceed `1`, and
for a fixed group order `q` the `q⁻¹` term does not vanish). Honest-committer DDH hiding (`0 ∉ C`),
commitment-specific strict-PPT word-model certificates, and asymptotic
`Computational.EmulatesOn` composition are follow-up work under #8377.

## Main definitions

* `Cslib.Crypto.Protocols.UC.honestCRSCommitEnv`: canonical honest-execution environment.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_crsCommitProtocol_eq_fixedCRS`: factoring out the
  `crsSample` draw from the $\mathcal{F}_{\mathrm{crs}}$-hybrid protocol execution.
* `Cslib.Crypto.Protocols.UC.eval_exec_crsCommit_honestEnv`: honest completeness.
* `Cslib.Crypto.Protocols.UC.eval_exec_crsCommit_corruptBoth`: exact `0`-error simulation for
  `0 ∈ C ∧ 1 ∈ C`.
* `Cslib.Crypto.Protocols.UC.advantage_crsCommit_corruptCommitter_le`: unconditional pointwise
  `(F.order (d κ))⁻¹ + 1 / 2 ^ κ` bound for `0 ∈ C ∧ 1 ∉ C`.

## References

* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: Figures 1–2
  ($\mathcal{F}_{\mathrm{crs}}$ and $\mathcal{F}_{\mathrm{com}}$), numbered as in the full
  version (Cryptology ePrint Archive, Report 2001/055); see `CRS.lean` and `Commitment.lean` for
  Frontier's eager initialization, single implicit session, pullable backdoor, and delivery API.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and hybrid models.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Probability
open Cslib.Crypto
open scoped ENNReal NNReal

/-! ### Shared execution and `runWith` helpers -/

private abbrev CRSExecSpec :=
  execSpec 2 CommitmentInput CommitmentOutput
    (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
    (RoutedNetR CommitmentOutput CRSCommitFullNetR)

private theorem map_fst_runWith_map_state_of_invariant {ι α State State' : Type} {spec : ι → Type}
    (f₁ : (q : ι) → StateT State PMF (spec q))
    (f₂ : (q : ι) → StateT State' PMF (spec q))
    (represent : State → State') (inv : State → Prop) (s₁ : State) (hinv₀ : inv s₁)
    (hstep : ∀ q s, inv s →
      (∀ a s', (a, s') ∈ (f₁ q s).support → inv s') ∧
      (f₁ q s).map (fun (a, s') => (a, represent s')) = f₂ q (represent s))
    (prog : ProbOracleComp spec α) :
    (ProbOracleComp.runWith f₁ prog s₁).map Prod.fst =
      (ProbOracleComp.runWith f₂ prog (represent s₁)).map Prod.fst := by
  rw [← ProbOracleComp.runWith_map_state_of_invariant f₁ f₂ represent inv
    (fun q s hs => (hstep q s hs).1) (fun q s hs => (hstep q s hs).2) prog s₁ hinv₀,
    PMF.map_comp]
  rfl

private theorem mem_support_pure_snd {α State : Type} {inv : State → Prop} {a : α} {s' : State}
    (hinv : inv s') : ∀ x s, (x, s) ∈ (PMF.pure (a, s')).support → inv s :=
  fun _ _ hp => by rw [PMF.mem_support_pure_iff] at hp; cases hp; exact hinv

private noncomputable def evalFcomSimProg {α : Type} (C : Finset (Fin 2))
    (p : ProbOracleComp (netSpec (RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
      (RoutedNetR CommitmentOutput (Option CommitmentOutput))) α)
    (fSt : CommitmentState) : PMF (α × CommitmentState) :=
  Machine.closeEval ((corruptRouter C (fcom.toProtocol 0 C)).runFrom
    (Machine.liftRightProgram _ p) fSt)

private theorem evalFcomSimProg_pure {α : Type} (C : Finset (Fin 2)) (a : α)
    (fSt : CommitmentState) :
    evalFcomSimProg C (pure a) fSt = PMF.pure (a, fSt) := by
  unfold evalFcomSimProg
  rfl

private theorem evalFcomSimProg_bind {α β : Type} (C : Finset (Fin 2))
    (p : ProbOracleComp (netSpec (RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
      (RoutedNetR CommitmentOutput (Option CommitmentOutput))) α)
    (k : α → ProbOracleComp (netSpec (RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
      (RoutedNetR CommitmentOutput (Option CommitmentOutput))) β)
    (fSt : CommitmentState) :
    evalFcomSimProg C (p >>= k) fSt =
      (evalFcomSimProg C p fSt).bind fun x => evalFcomSimProg C (k x.1) x.2 := by
  dsimp only [evalFcomSimProg]
  erw [Machine.liftRightProgram_bind, Machine.runFrom_bind, Machine.closeEval_bind]
  rfl

private theorem evalFcomSimProg_query_inl_of_mem {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∈ C)
    (inp : CommitmentInput) (fSt : CommitmentState) :
    evalFcomSimProg C (queryNet (.inl (i, inp))) fSt =
      PMF.pure (.inl (fSt.stepInput 0 i inp).1, (fSt.stepInput 0 i inp).2) := by
  have h := closeEval_ideal_queryNet_inl fcom 0 C i inp fSt
  simp only [hi, ↓reduceIte, fcom, fcomVal, StateT.run, ProbComp.eval_pure, PMF.pure_map] at h
  exact h

private theorem evalFcomSimProg_query_inr (C : Finset (Fin 2)) (bd : CommitmentBackdoor)
    (fSt : CommitmentState) :
    evalFcomSimProg C (queryNet (.inr bd)) fSt =
      PMF.pure (.inr (fSt.stepBackdoor bd).1, (fSt.stepBackdoor bd).2) := by
  have h := closeEval_ideal_queryNet_inr fcom 0 C bd fSt
  simp only [fcom, fcomVal, StateT.run, ProbComp.eval_pure, PMF.pure_map] at h
  exact h

private theorem closeEval_execIdeal_inr (S : FcomAdversary
    (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
    (RoutedNetR CommitmentOutput CRSCommitFullNetR))
    (κ : ℕ) (C : Finset (Fin 2)) (q : RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
    (stS : (S κ C).State) (fSt : CommitmentState) :
    Machine.closeEval (((execMachine fcom.toProtocol S κ C).handle (.inr q)).run (stS, fSt)) =
      (evalFcomSimProg C (((S κ C).handle q).run stS) fSt).map
        fun ((reply, simState), idealState) => (reply, (simState, idealState)) :=
  Machine.closeEval_comp_handle (liftAdversary (S κ C))
    (corruptRouter C (fcom.toProtocol κ C)) (.inr q) stS fSt

private theorem closeEval_execIdeal_inl_of_mem (S : FcomAdversary
    (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
    (RoutedNetR CommitmentOutput CRSCommitFullNetR))
    (κ : ℕ) {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∈ C) (x : CommitmentInput)
    (stS : (S κ C).State) (fSt : CommitmentState) :
    Machine.closeEval (((execMachine fcom.toProtocol S κ C).handle (.inl (i, x))).run (stS, fSt)) =
      PMF.pure (none, (stS, fSt)) := by
  rw [execMachine_handle_inl_of_mem fcom.toProtocol S κ C hi x]
  exact Machine.closeEval_pure (none, (stS, fSt))

private theorem closeEval_execIdeal_inl_of_notMem (S : FcomAdversary
    (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
    (RoutedNetR CommitmentOutput CRSCommitFullNetR))
    (κ : ℕ) {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∉ C) (x : CommitmentInput)
    (stS : (S κ C).State) (fSt : CommitmentState) :
    Machine.closeEval (((execMachine fcom.toProtocol S κ C).handle (.inl (i, x))).run (stS, fSt)) =
      ((fcom.onInput i x fSt).eval).map fun p => (p.1, (stS, p.2)) := by
  rw [execMachine_handle_inl_of_notMem fcom.toProtocol S κ C hi x (stS, fSt),
    Machine.closeEval_map]
  exact congrArg (PMF.map _) (Machine.closeEval_sample ((fcom.onInput i x).run fSt))

private theorem crsSample_eval_eq (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ) :
    (crsSample F d κ).eval =
      (F.sampleExp κ (d κ)).eval.bind fun x =>
        (F.sampleExp κ (d κ)).eval.bind fun s =>
          (F.sampleExp κ (d κ)).eval.bind fun t =>
            PMF.pure (crsOfExponents F (d κ) x s t) := by
  simp only [crsSample, crsOfExponents, ProbComp.eval_bind, ProbComp.eval_pure,
    F.smul_encode]

private theorem natCast_delta_eq (q : ℕ) [NeZero q] (x s t : ℕ) :
    (((t + q - (x * s) % q) % q : ℕ) : ZMod q) =
      (t : ZMod q) - (x : ZMod q) * (s : ZMod q) := by
  have hlt : (x * s) % q < q := Nat.mod_lt _ (NeZero.pos q)
  rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero,
    ZMod.natCast_mod, Nat.cast_mul]

/-! ### Fixed-CRS reduction -/

private noncomputable def evalFcrsProg {α : Type} (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (p : ProbOracleComp (partySpec 2 Unit CRSTriple) α)
    (crs : CRSTriple) : PMF (α × CRSTriple) :=
  Machine.closeEval
    ((corruptRouter C ((fcrs 2 (crsSample F d)).toProtocol κ C)).runFrom (liftParty p) crs)

private theorem evalFcrsProg_pure {α : Type} (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (a : α) (crs : CRSTriple) :
    evalFcrsProg F d κ C (pure a) crs = PMF.pure (a, crs) := by
  unfold evalFcrsProg
  rw [liftParty_pure]
  erw [Machine.runFrom_pure, Machine.closeEval_pure]
  rfl

private theorem evalFcrsProg_bind {α β : Type} (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (p : ProbOracleComp (partySpec 2 Unit CRSTriple) α)
    (k : α → ProbOracleComp (partySpec 2 Unit CRSTriple) β) (crs : CRSTriple) :
    evalFcrsProg F d κ C (p >>= k) crs =
      (evalFcrsProg F d κ C p crs).bind fun x => evalFcrsProg F d κ C (k x.1) x.2 := by
  unfold evalFcrsProg
  rw [liftParty_bind]
  erw [Machine.runFrom_bind, Machine.closeEval_bind]
  rfl

private theorem evalFcrsProg_sample {α : Type} (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (sp : ProbComp α) (crs : CRSTriple) :
    evalFcrsProg F d κ C (ProbOracleComp.sample sp) crs = sp.eval.map (·, crs) := by
  unfold evalFcrsProg
  rw [liftParty_sample]
  erw [Machine.runFrom_sample, Machine.closeEval_map, Machine.closeEval_sample]
  rfl

private theorem evalFcrsProg_query_of_notMem (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∉ C) (crs : CRSTriple) :
    evalFcrsProg F d κ C (ProbOracleComp.query (spec := partySpec 2 Unit CRSTriple) (i, ())) crs =
      PMF.pure (some crs, crs) := by
  unfold evalFcrsProg
  rw [liftParty_query, queryParty]
  erw [Machine.runFrom_query, corruptRouter_handle_inl_of_notMem _ _ hi]
  exact (Machine.closeEval_sample (pure (some crs, crs))).trans (ProbComp.eval_pure _)

private theorem closeEval_crsCommitReal_inl_of_mem (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∈ C) (inp : CommitmentInput)
    (st : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState) (crs : CRSTriple) :
    Machine.closeEval (((corruptRouter C (crsCommitProtocol F d κ C)).handle
        (.inl (i, inp))).run (st, crs)) = PMF.pure (none, (st, crs)) := by
  rw [corruptRouter_handle_inl_of_mem _ _ hi]
  exact Machine.closeEval_pure (none, (st, crs))

private theorem closeEval_crsCommitReal_inl_of_notMem (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∉ C) (inp : CommitmentInput)
    (st : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState) (crs : CRSTriple) :
    Machine.closeEval (((corruptRouter C (crsCommitProtocol F d κ C)).handle
        (.inl (i, inp))).run (st, crs)) =
      (evalFcrsProg F d κ C (((crsCommitHybridAt F (d κ) κ C).handle (.inl (i, inp))).run st)
        crs).map fun ((reply, st'), crs') => (reply, (st', crs')) := by
  rw [corruptRouter_handle_inl_of_notMem _ _ hi]
  exact Machine.closeEval_comp_handle (hybridWrap (crsCommitHybridAt F (d κ) κ C))
    (corruptRouter C ((fcrs 2 (crsSample F d)).toProtocol κ C)) (.inl (i, inp)) st crs

private theorem closeEval_crsCommitReal_inr_inl (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (inp : CommitmentInput)
    (st : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState) (crs : CRSTriple) :
    Machine.closeEval (((corruptRouter C (crsCommitProtocol F d κ C)).handle
        (.inr (.inl (i, inp)))).run (st, crs)) = PMF.pure (.inl none, (st, crs)) := by
  by_cases hi : i ∈ C
  · rw [corruptRouter_handle_inr_inl_of_mem C _ hi]
    erw [StateT.run_map, Machine.closeEval_map]
    simp only [crsCommitProtocol, compose, Machine.comp, hybridWrap, crsCommitHybrid,
      crsCommitHybridAt, hi, ↓reduceIte, StateT.run, liftParty_pure]
    erw [Machine.runFrom_pure, map_pure, Machine.closeEval_pure, PMF.pure_map]
    rfl
  · rw [corruptRouter_handle_inr_inl_of_notMem C _ hi]
    erw [StateT.run_pure, Machine.closeEval_pure]
    rfl

private theorem closeEval_crsCommitReal_inr_inr_inl (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (nq : CRSCommitNetQ)
    (st : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState) (crs : CRSTriple) :
    Machine.closeEval (((corruptRouter C (crsCommitProtocol F d κ C)).handle
        (.inr (.inr (.inl nq)))).run (st, crs)) =
      (evalFcrsProg F d κ C (((crsCommitHybridAt F (d κ) κ C).handle (.inr nq)).run st) crs).map
        fun ((reply, st'), crs') => (.inr (.inl reply), (st', crs')) := by
  rw [corruptRouter_handle_inr_inr]
  erw [StateT.run_map, Machine.closeEval_map]
  change PMF.map (fun p => (Sum.inr p.1, p.2)) (Machine.closeEval (Equiv.prodAssoc _ _ _ <$>
    (corruptRouter C ((fcrs 2 (crsSample F d)).toProtocol κ C)).runFrom
      (liftParty ((Sum.inl <$> (crsCommitHybridAt F (d κ) κ C).handle (.inr nq)).run st)) crs)) = _
  erw [StateT.run_map, liftParty_map, Machine.runFrom_map,
    Machine.closeEval_map, Machine.closeEval_map, PMF.map_comp, PMF.map_comp]
  rfl

private theorem closeEval_crsCommitReal_inr_inr_inr_inl (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2)
    (st : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState) (crs : CRSTriple) :
    Machine.closeEval (((corruptRouter C (crsCommitProtocol F d κ C)).handle
        (.inr (.inr (.inr (.inl (i, ())))))).run (st, crs)) =
      PMF.pure (.inr (.inr (.inl (if i ∈ C then some crs else none))), (st, crs)) := by
  rw [corruptRouter_handle_inr_inr]
  erw [StateT.run_map, Machine.closeEval_map]
  change PMF.map (fun p => (Sum.inr p.1, p.2)) (Machine.closeEval (Equiv.prodAssoc _ _ _ <$>
    (corruptRouter C ((fcrs 2 (crsSample F d)).toProtocol κ C)).runFrom
      ((fun r => (Sum.inr r, st)) <$> ProbOracleComp.query (.inr (.inl (i, ())))) crs)) = _
  erw [Machine.closeEval_map, Machine.runFrom_map, Machine.runFrom_query, Machine.closeEval_map]
  by_cases hi : i ∈ C
  · simp only [corruptRouter_handle_inr_inl_of_mem C _ hi, hi, ↓reduceIte]
    erw [StateT.run_map, Machine.closeEval_map]
    dsimp only [fcrs, IdealFunctionality.toProtocol, StateT.run]
    erw [Machine.closeEval_sample, ProbComp.eval_pure, PMF.pure_map, PMF.pure_map, PMF.pure_map,
      PMF.pure_map]
    rfl
  · simp only [corruptRouter_handle_inr_inl_of_notMem C _ hi, hi, ↓reduceIte]
    erw [StateT.run_pure, Machine.closeEval_pure, PMF.pure_map, PMF.pure_map, PMF.pure_map]
    rfl

private theorem closeEval_crsCommitReal_inr_inr_inr_inr (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2))
    (st : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState) (crs : CRSTriple) :
    Machine.closeEval (((corruptRouter C (crsCommitProtocol F d κ C)).handle
        (.inr (.inr (.inr (.inr ()))))).run (st, crs)) =
      PMF.pure (.inr (.inr (.inr crs)), (st, crs)) := by
  rw [corruptRouter_handle_inr_inr]
  erw [StateT.run_map, Machine.closeEval_map]
  change PMF.map (fun p => (Sum.inr p.1, p.2)) (Machine.closeEval (Equiv.prodAssoc _ _ _ <$>
    (corruptRouter C ((fcrs 2 (crsSample F d)).toProtocol κ C)).runFrom
      ((fun r => (Sum.inr r, st)) <$> ProbOracleComp.query (.inr (.inr ()))) crs)) = _
  erw [Machine.closeEval_map, Machine.runFrom_map, Machine.runFrom_query, Machine.closeEval_map,
    corruptRouter_handle_inr_inr, StateT.run_map, Machine.closeEval_map]
  dsimp only [fcrs, IdealFunctionality.toProtocol, StateT.run]
  erw [Machine.closeEval_sample, ProbComp.eval_pure, PMF.pure_map, PMF.pure_map, PMF.pure_map,
    PMF.pure_map]
  rfl

/-- Evaluating `corruptRouter C (crsCommitProtocol F d κ C)` against any environment program is
identically distributed to sampling the CRS once via `crsSample F d κ` and then running
`fixedCRSMachine F (d κ) crs κ C`. -/
theorem eval_exec_crsCommitProtocol_eq_fixedCRS {α : Type} (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp (execSpec 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
      (RoutedNetR CommitmentOutput CRSCommitFullNetR)) α) :
    ((corruptRouter C (crsCommitProtocol F d κ C)).run prog).eval =
      (crsSample F d κ).eval.bind fun crs =>
        ((fixedCRSMachine F (d κ) crs κ C).run prog).eval := by
  let MReal := corruptRouter C (crsCommitProtocol F d κ C)
  rw [SSP.eval_run_eq_runWith MReal prog]
  have hinit : MReal.init.eval =
      (crsSample F d κ).eval.map fun crs => ((.idle, .waiting), crs) := by
    simp only [MReal, corruptRouter, crsCommitProtocol, compose, Machine.comp, hybridWrap,
      crsCommitHybrid, crsCommitHybridAt, fcrs, IdealFunctionality.toProtocol, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, PMF.map, Function.comp_def]
  rw [hinit]
  erw [PMF.bind_map]
  refine PMF.bind_congr_on_support (crsSample F d κ).eval _ _ fun crs hcrs => ?_
  rw [crsSample_eval_eq] at hcrs
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hcrs
  rcases hcrs with ⟨x, _, s, _, t, _, rfl⟩
  let crs₀ := crsOfExponents F (d κ) x s t
  rw [SSP.eval_run_eq_runWith_of_pure_init (fixedCRSMachine F (d κ) crs₀ κ C)
    (.idle, .waiting) (ProbComp.eval_pure _)]
  have hclamp : clampCRS (elemLenBound F (d κ)) crs₀ = crs₀ :=
    clampCRS_crsOfExponents F (d κ) x s t
  let Inv : (CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState) × CRSTriple → Prop :=
    fun st =>
      st.2 = crs₀ ∧
      match st.1.1 with
      | .idle => True
      | .committed c o | .opened c o =>
        c.c₁.length ≤ elemLenBound F (d κ) ∧ c.c₂.length ≤ elemLenBound F (d κ) ∧
          o.rand < F.order (d κ)
  refine map_fst_runWith_map_state_of_invariant
    (f₁ := fun q st => Machine.closeEval ((MReal.handle q).run st))
    (f₂ := fun q st => Machine.closeEval
      (((fixedCRSMachine F (d κ) crs₀ κ C).handle q).run st))
    Prod.fst Inv ((.idle, .waiting), crs₀) ⟨rfl, trivial⟩ ?_ prog
  intro q ⟨⟨stC, stR⟩, crs'⟩ ⟨hcrs', hstC⟩
  subst hcrs'
  dsimp only [MReal]
  rcases q with ⟨i, inp⟩ | ⟨⟨i, inp⟩ | ⟨nq | ⟨⟨i, ⟨⟩⟩ | ⟨⟩⟩⟩⟩
  · -- Party port `.inl (i, inp)`
    by_cases hi : i ∈ C
    · erw [closeEval_crsCommitReal_inl_of_mem F d κ hi]
      simp only [fixedCRSMachine, fixedCRSMachineWith, hi, ↓reduceIte, StateT.run,
        Machine.closeEval_pure]
      exact ⟨mem_support_pure_snd ⟨rfl, hstC⟩, PMF.pure_map _ _⟩
    · erw [closeEval_crsCommitReal_inl_of_notMem F d κ hi]
      by_cases hi0 : i = 0
      · subst hi0
        cases inp with
        | commit b =>
          cases stC with
          | idle =>
            dsimp only [crsCommitHybridAt, fixedCRSMachine, fixedCRSMachineWith, StateT.run]
            simp only [hi, ↓reduceIte, hclamp]
            erw [evalFcrsProg_bind, evalFcrsProg_query_of_notMem F d κ hi, PMF.pure_bind,
              evalFcrsProg_bind, evalFcrsProg_sample, PMF.bind_map]
            simp only [evalFcrsProg_pure, Function.comp_def, PMF.map_bind, PMF.pure_map,
              hclamp, Machine.closeEval_bind, Machine.closeEval_sample, Machine.closeEval_pure]
            refine ⟨fun _ _ hp => ?_, trivial⟩
            rw [PMF.mem_support_bind_iff] at hp
            rcases hp with ⟨r, _, hp⟩
            rw [PMF.mem_support_pure_iff] at hp
            cases hp
            exact ⟨rfl, (length_dualModeCommit_le F (d κ) x s t b _).1,
              (length_dualModeCommit_le F (d κ) x s t b _).2,
              Nat.mod_lt r (NeZero.pos (F.order (d κ)))⟩
          | committed _ _ | opened _ _ =>
            simp only [crsCommitHybridAt, hi, ↓reduceIte, StateT.run, evalFcrsProg_pure,
              PMF.pure_map, fixedCRSMachine, fixedCRSMachineWith, Machine.closeEval_pure]
            exact ⟨mem_support_pure_snd ⟨rfl, hstC⟩, trivial⟩
        | openCom =>
          cases stC <;> (
            simp only [crsCommitHybridAt, hi, ↓reduceIte, StateT.run, evalFcrsProg_pure,
              PMF.pure_map, fixedCRSMachine, fixedCRSMachineWith, Machine.closeEval_pure]
            exact ⟨mem_support_pure_snd ⟨rfl, hstC⟩, trivial⟩)
        | query =>
          cases stC <;> (
            simp only [crsCommitHybridAt, hi, ↓reduceIte, StateT.run, evalFcrsProg_pure,
              PMF.pure_map, fixedCRSMachine, fixedCRSMachineWith, Machine.closeEval_pure]
            exact ⟨mem_support_pure_snd ⟨rfl, hstC⟩, trivial⟩)
      · -- receiver party `1` (`i ≠ 0`)
        cases inp <;> cases stR <;> (
          simp only [crsCommitHybridAt, hi, hi0, ↓reduceIte, StateT.run, evalFcrsProg_pure,
            PMF.pure_map, fixedCRSMachine, fixedCRSMachineWith, Machine.closeEval_pure]
          exact ⟨mem_support_pure_snd ⟨rfl, hstC⟩, trivial⟩)
  · -- `.inr (.inl (i, inp))`: corrupt party input (ignored in both)
    erw [closeEval_crsCommitReal_inr_inl]
    simp only [fixedCRSMachine, fixedCRSMachineWith, StateT.run, Machine.closeEval_pure]
    exact ⟨mem_support_pure_snd ⟨rfl, hstC⟩, PMF.pure_map _ _⟩
  · -- `.inr (.inr (.inl nq))`: commitment network query
    erw [closeEval_crsCommitReal_inr_inr_inl]
    cases nq with
    | readCommit =>
      cases stC with
      | idle =>
        simp only [crsCommitHybridAt, StateT.run, evalFcrsProg_pure, PMF.pure_map,
          fixedCRSMachine, fixedCRSMachineWith, Machine.closeEval_pure]
        exact ⟨mem_support_pure_snd ⟨rfl, trivial⟩, trivial⟩
      | committed c o | opened c o =>
        have hc1 : clampWord (elemLenBound F (d κ)) c.c₁ = c.c₁ := clampWord_of_le hstC.1
        have hc2 : clampWord (elemLenBound F (d κ)) c.c₂ = c.c₂ := clampWord_of_le hstC.2.1
        simp only [crsCommitHybridAt, StateT.run, evalFcrsProg_pure, PMF.pure_map,
          fixedCRSMachine, fixedCRSMachineWith, Machine.closeEval_pure, hc1, hc2]
        exact ⟨mem_support_pure_snd ⟨rfl, hstC⟩, trivial⟩
    | readOpen =>
      cases stC with
      | idle | committed _ _ =>
        simp only [crsCommitHybridAt, StateT.run, evalFcrsProg_pure, PMF.pure_map,
          fixedCRSMachine, fixedCRSMachineWith, Machine.closeEval_pure]
        exact ⟨mem_support_pure_snd ⟨rfl, hstC⟩, trivial⟩
      | opened c o =>
        have ho : o.rand % F.order (d κ) = o.rand := Nat.mod_eq_of_lt hstC.2.2
        simp only [crsCommitHybridAt, StateT.run, evalFcrsProg_pure, PMF.pure_map,
          fixedCRSMachine, fixedCRSMachineWith, Machine.closeEval_pure, ho]
        exact ⟨mem_support_pure_snd ⟨rfl, hstC⟩, trivial⟩
    | deliverCommit c =>
      by_cases h1 : (1 : Fin 2) ∈ C
      · simp only [crsCommitHybridAt, h1, ↓reduceIte, StateT.run, evalFcrsProg_pure,
          PMF.pure_map, fixedCRSMachine, fixedCRSMachineWith, Machine.closeEval_pure]
        exact ⟨mem_support_pure_snd ⟨rfl, hstC⟩, trivial⟩
      · cases stR with
        | waiting =>
          by_cases h0 : (0 : Fin 2) ∈ C
          · simp only [crsCommitHybridAt, h1, h0, ↓reduceIte, StateT.run, evalFcrsProg_pure,
              PMF.pure_map, fixedCRSMachine, fixedCRSMachineWith, Machine.closeEval_pure]
            exact ⟨mem_support_pure_snd ⟨rfl, hstC⟩, trivial⟩
          · cases stC with
            | idle =>
              simp only [crsCommitHybridAt, h1, h0, ↓reduceIte, StateT.run, evalFcrsProg_pure,
                PMF.pure_map, fixedCRSMachine, fixedCRSMachineWith, Machine.closeEval_pure]
              exact ⟨mem_support_pure_snd ⟨rfl, trivial⟩, trivial⟩
            | committed c' o' | opened c' o' =>
              by_cases hcc : c = c' <;> (
                simp only [crsCommitHybridAt, h1, h0, hcc, ↓reduceIte, StateT.run,
                  evalFcrsProg_pure, PMF.pure_map, fixedCRSMachine, fixedCRSMachineWith,
                  Machine.closeEval_pure]
                exact ⟨mem_support_pure_snd ⟨rfl, hstC⟩, trivial⟩)
        | committed _ | opened _ =>
          simp only [crsCommitHybridAt, h1, ↓reduceIte, StateT.run, evalFcrsProg_pure,
            PMF.pure_map, fixedCRSMachine, fixedCRSMachineWith, Machine.closeEval_pure]
          exact ⟨mem_support_pure_snd ⟨rfl, hstC⟩, trivial⟩
    | deliverOpen o =>
      by_cases h1 : (1 : Fin 2) ∈ C
      · simp only [crsCommitHybridAt, h1, ↓reduceIte, StateT.run, evalFcrsProg_pure,
          PMF.pure_map, fixedCRSMachine, fixedCRSMachineWith, Machine.closeEval_pure]
        exact ⟨mem_support_pure_snd ⟨rfl, hstC⟩, trivial⟩
      · cases stR with
        | committed c =>
          let openProg (o' : CRSOpenMsg) :
              ProbOracleComp (partySpec 2 Unit CRSTriple)
                (CRSCommitNetR × (CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState)) := do
            let crs? ← ProbOracleComp.query (spec := partySpec 2 Unit CRSTriple) (1, ())
            match crs? with
            | some crs =>
              if dualModeVerify F (d κ) (clampCRS (elemLenBound F (d κ)) crs) c o' then
                pure (.ack, (stC, .opened o'.bit))
              else pure (.ack, (stC, .committed c))
            | none => pure (.ack, (stC, .committed c))
          let liftOpen (o' : CRSOpenMsg) :
              PMF (RoutedNetR CommitmentOutput CRSCommitFullNetR ×
                ((CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState) × CRSTriple)) :=
            (evalFcrsProg F d κ C (openProg o') crs₀).map
              fun ((reply, st'), crs') => (.inr (.inl reply), (st', crs'))
          have hopen : ∀ o' : CRSOpenMsg,
              (∀ a s', (a, s') ∈ (liftOpen o').support → Inv s') ∧
              (liftOpen o').map (fun p => (p.1, p.2.1)) =
              Machine.closeEval
                ((if dualModeVerify F (d κ) (clampCRS (elemLenBound F (d κ)) crs₀) c o'
                  then pure (.inr (.inl .ack), (stC, .opened o'.bit))
                  else pure (.inr (.inl .ack), (stC, .committed c))) :
                  ProbOracleComp OracleSpec.empty
                    (RoutedNetR CommitmentOutput CRSCommitFullNetR ×
                      (CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState))) := by
            intro o'
            dsimp only [liftOpen, openProg]
            erw [evalFcrsProg_bind, evalFcrsProg_query_of_notMem F d κ h1, PMF.pure_bind]
            by_cases hver : dualModeVerify F (d κ) crs₀ c o' = true
            · simp only [evalFcrsProg_pure, PMF.pure_map, hclamp, hver, ↓reduceIte,
                Machine.closeEval_pure]
              exact ⟨mem_support_pure_snd ⟨rfl, hstC⟩, trivial⟩
            · simp only [evalFcrsProg_pure, PMF.pure_map, hclamp, Bool.eq_false_iff.mpr hver,
                Bool.false_eq_true, ↓reduceIte, Machine.closeEval_pure]
              exact ⟨mem_support_pure_snd ⟨rfl, hstC⟩, trivial⟩
          by_cases h0 : (0 : Fin 2) ∈ C
          · dsimp only [crsCommitHybridAt, fixedCRSMachine, fixedCRSMachineWith, StateT.run]
            simp only [h1, h0, decide_true, Bool.true_or, Bool.true_and, ↓reduceIte]
            exact hopen o
          · cases stC with
            | idle | committed _ _ =>
              simp only [crsCommitHybridAt, fixedCRSMachine, fixedCRSMachineWith, StateT.run,
                h1, h0, decide_false, Bool.false_or, Bool.false_and, Bool.false_eq_true,
                ↓reduceIte, evalFcrsProg_pure, PMF.pure_map, Machine.closeEval_pure]
              exact ⟨mem_support_pure_snd ⟨rfl, hstC⟩, trivial⟩
            | opened c' o' =>
              by_cases hoo : o = o'
              · dsimp only [crsCommitHybridAt, fixedCRSMachine, fixedCRSMachineWith, StateT.run]
                simp only [h1, h0, hoo, decide_false, decide_true, Bool.false_or, Bool.true_and,
                  ↓reduceIte]
                exact hopen o'
              · simp only [crsCommitHybridAt, fixedCRSMachine, fixedCRSMachineWith, StateT.run,
                  h1, h0, hoo, decide_false, Bool.false_or, Bool.false_and, Bool.false_eq_true,
                  ↓reduceIte, evalFcrsProg_pure, PMF.pure_map, Machine.closeEval_pure]
                exact ⟨mem_support_pure_snd ⟨rfl, hstC⟩, trivial⟩
        | waiting | opened _ =>
          simp only [crsCommitHybridAt, h1, ↓reduceIte, StateT.run, evalFcrsProg_pure,
            PMF.pure_map, fixedCRSMachine, fixedCRSMachineWith, Machine.closeEval_pure]
          exact ⟨mem_support_pure_snd ⟨rfl, hstC⟩, trivial⟩
  · -- `.inr (.inr (.inr (.inl (i, ()))))`: corrupted CRS party query
    erw [closeEval_crsCommitReal_inr_inr_inr_inl]
    by_cases hi : i ∈ C <;> (
      simp only [hi, ↓reduceIte, fixedCRSMachine, fixedCRSMachineWith, hclamp, StateT.run,
        Machine.closeEval_pure]
      exact ⟨mem_support_pure_snd ⟨rfl, hstC⟩, PMF.pure_map _ _⟩)
  · -- `.inr (.inr (.inr (.inr ())))`: CRS adversary backdoor query
    erw [closeEval_crsCommitReal_inr_inr_inr_inr]
    simp only [fixedCRSMachine, fixedCRSMachineWith, hclamp, StateT.run, Machine.closeEval_pure]
    exact ⟨mem_support_pure_snd ⟨rfl, hstC⟩, PMF.pure_map _ _⟩

/-! ### Honest completeness -/

/-- Canonical 8-step honest environment for `crsCommitProtocol`: submits `commit b` to party `0`,
reads and delivers the commitment to receiver `1`, verifies receipt, submits `openCom` to `0`,
reads and delivers the opening to `1`, and checks that `1` outputs `some (.opened b)`. -/
@[expose] def honestCRSCommitEnv (b : Bool) :
    Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
      (RoutedNetR CommitmentOutput CRSCommitFullNetR) := fun _ _ => do
  let _ ← queryParty (0 : Fin 2) (.commit b)
  let rCom ← queryAdv (.inr (.inl .readCommit))
  match rCom with
  | .inr (.inl (.commitMsg (some c))) =>
    let _ ← queryAdv (.inr (.inl (.deliverCommit c)))
    let recOut ← queryParty (1 : Fin 2) .query
    let _ ← queryParty (0 : Fin 2) .openCom
    let rOpen ← queryAdv (.inr (.inl .readOpen))
    match rOpen with
    | .inr (.inl (.openMsg (some o))) =>
      let _ ← queryAdv (.inr (.inl (.deliverOpen o)))
      let openOut ← queryParty (1 : Fin 2) .query
      return decide (recOut = some .receipt ∧ openOut = some (.opened b))
    | _ => return false
  | _ => return false

/-- Honest completeness: `honestCRSCommitEnv b` outputs `true` with probability `1` for every
security parameter `κ`, auxiliary input `z`, and bit `b`. -/
theorem eval_exec_crsCommit_honestEnv (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (b : Bool) (κ : ℕ) (z : List Bool) :
    (exec (crsCommitProtocol F d) (dummyAdversary 2 _ _) ∅ (honestCRSCommitEnv b) κ z).eval =
      PMF.pure true := by
  rw [exec_dummyAdversary, eval_exec_crsCommitProtocol_eq_fixedCRS]
  suffices h : ∀ crs ∈ (crsSample F d κ).eval.support,
      ((fixedCRSMachine F (d κ) crs κ ∅).run (honestCRSCommitEnv b κ z)).eval = PMF.pure true by
    rw [PMF.bind_congr_on_support _ _ _ h, PMF.bind_const]
  intro crs hcrs
  rw [crsSample_eval_eq] at hcrs
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hcrs
  rcases hcrs with ⟨x, _, s, _, t, _, rfl⟩
  rw [SSP.eval_run_eq_runWith_of_pure_init _ (.idle, .waiting) (ProbComp.eval_pure _)]
  have hclamp : clampCRS (elemLenBound F (d κ)) (crsOfExponents F (d κ) x s t) =
      crsOfExponents F (d κ) x s t := clampCRS_crsOfExponents F (d κ) x s t
  dsimp only [honestCRSCommitEnv]
  erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
  dsimp only [fixedCRSMachine, fixedCRSMachineWith, StateT.run]
  simp only [Finset.notMem_empty, ↓reduceIte, hclamp, Machine.closeEval_bind,
    Machine.closeEval_sample, Machine.closeEval_pure, PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
  rw [← PMF.bind_const (F.sampleExp κ (d κ)).eval (PMF.pure true)]
  refine congrArg _ (funext fun r => ?_)
  have hr' : r % F.order (d κ) < F.order (d κ) := Nat.mod_lt r (NeZero.pos _)
  have hlen := length_dualModeCommit_le F (d κ) x s t b (r % F.order (d κ))
  have hc1 : clampWord (elemLenBound F (d κ))
      (dualModeCommit F (d κ) (crsOfExponents F (d κ) x s t) b (r % F.order (d κ))).c₁ =
      (dualModeCommit F (d κ) (crsOfExponents F (d κ) x s t) b (r % F.order (d κ))).c₁ :=
    clampWord_of_le hlen.1
  have hc2 : clampWord (elemLenBound F (d κ))
      (dualModeCommit F (d κ) (crsOfExponents F (d κ) x s t) b (r % F.order (d κ))).c₂ =
      (dualModeCommit F (d κ) (crsOfExponents F (d κ) x s t) b (r % F.order (d κ))).c₂ :=
    clampWord_of_le hlen.2
  have hrmod : (r % F.order (d κ)) % F.order (d κ) = r % F.order (d κ) := Nat.mod_eq_of_lt hr'
  have hver : dualModeVerify F (d κ) (crsOfExponents F (d κ) x s t)
      (dualModeCommit F (d κ) (crsOfExponents F (d κ) x s t) b (r % F.order (d κ)))
      { bit := b, rand := r % F.order (d κ) } = true :=
    dualModeVerify_dualModeCommit F (d κ) _ b hr'
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [queryAdv, queryParty, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, h10, ↓reduceIte, hc1, hc2, hrmod, hver, Machine.closeEval_pure,
    PMF.pure_bind, PMF.pure_map, decide_false, decide_true, Bool.false_or, Bool.and_self, and_self]

private def simInitCorrupt (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (x s t : ZMod (F.order desc)) : CRSSimState :=
  let crs := crsOfExponents F desc x s t
  { x := x.val, s := s.val, wh := crs.h, wu := crs.u, wv := crs.v,
    wDelta := F.encode desc ((t - x * s) • F.generator desc) }

private theorem execIdeal_init_corrupt (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) :
    (execMachine fcom.toProtocol (crsCommitSim F d) κ C).init.eval =
      (F.sampleExp κ (d κ)).eval.bind fun x =>
        (F.sampleExp κ (d κ)).eval.bind fun s =>
          (F.sampleExp κ (d κ)).eval.bind fun t =>
            PMF.pure (simInitCorrupt F (d κ) (x : ZMod (F.order (d κ)))
              (s : ZMod (F.order (d κ))) (t : ZMod (F.order (d κ))),
              ValComState.idle) := by
  change ProbComp.eval (do
    let _ ← pure (ValComState.idle : CommitmentState)
    let sA ← (crsCommitSim F d κ C).init
    pure (sA, (ValComState.idle : CommitmentState))) = _
  simp only [crsCommitSim, crsCommitSimWith, h0, ↓reduceIte, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind, simInitCorrupt, crsOfExponents,
    F.smul_encode, natCast_delta_eq, ZMod.val_natCast]

private theorem eval_exec_crsCommitProtocol_eq_bind_exponents (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (C : Finset (Fin 2)) (prog : ProbOracleComp CRSExecSpec Bool) :
    ((corruptRouter C (crsCommitProtocol F d κ C)).run prog).eval =
      (F.sampleExp κ (d κ)).eval.bind fun x =>
        (F.sampleExp κ (d κ)).eval.bind fun s =>
          (F.sampleExp κ (d κ)).eval.bind fun t =>
            ((fixedCRSMachine F (d κ) (crsOfExponents F (d κ) x s t) κ C).run prog).eval := by
  rw [eval_exec_crsCommitProtocol_eq_fixedCRS, crsSample_eval_eq]
  simp only [PMF.bind_bind, PMF.pure_bind]

private theorem eval_execIdeal_corrupt_eq_bind_exponents (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C)
    (prog : ProbOracleComp CRSExecSpec Bool) :
    ((execMachine fcom.toProtocol (crsCommitSim F d) κ C).run prog).eval =
      (F.sampleExp κ (d κ)).eval.bind fun x =>
        (F.sampleExp κ (d κ)).eval.bind fun s =>
          (F.sampleExp κ (d κ)).eval.bind fun t =>
            (ProbOracleComp.runWith
              (fun q st => Machine.closeEval
                (((execMachine fcom.toProtocol (crsCommitSim F d) κ C).handle q).run st))
              prog (simInitCorrupt F (d κ) x s t, .idle)).map Prod.fst := by
  rw [SSP.eval_run_eq_runWith, execIdeal_init_corrupt F d κ h0]
  change ((F.sampleExp κ (d κ)).eval.bind fun x =>
      (F.sampleExp κ (d κ)).eval.bind fun s =>
        (F.sampleExp κ (d κ)).eval.bind fun t =>
          PMF.pure (simInitCorrupt F (d κ) (x : ZMod (F.order (d κ)))
            (s : ZMod (F.order (d κ))) (t : ZMod (F.order (d κ))),
            (ValComState.idle : CommitmentState))).bind
    (fun st => (ProbOracleComp.runWith
      (fun q st => Machine.closeEval
        (((execMachine fcom.toProtocol (crsCommitSim F d) κ C).handle q).run st))
      prog st).map Prod.fst) = _
  simp only [PMF.bind_bind, PMF.pure_bind]
  rfl

/-! ### Case 1: Both parties corrupted (`0 ∈ C ∧ 1 ∈ C`) -/

/-- Exact `0`-error simulation when both committer `0` and receiver `1` are corrupted,
even under approximate exponent sampling. -/
theorem eval_exec_crsCommit_corruptBoth (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∈ C)
    (Z : Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
      (RoutedNetR CommitmentOutput CRSCommitFullNetR))
    (κ : ℕ) (z : List Bool) :
    (exec (crsCommitProtocol F d) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec fcom.toProtocol (crsCommitSim F d) C Z κ z).eval := by
  let desc := d κ
  let qOrd := F.order desc
  rw [exec_dummyAdversary, eval_exec_crsCommitProtocol_eq_bind_exponents, exec,
    eval_execIdeal_corrupt_eq_bind_exponents F d κ h0]
  refine congrArg _ (funext fun x => congrArg _ (funext fun s => congrArg _ (funext fun t => ?_)))
  let crs := crsOfExponents F desc x s t
  let stS0 := simInitCorrupt F desc (x : ZMod qOrd) (s : ZMod qOrd) (t : ZMod qOrd)
  have hclamp : clampCRS (elemLenBound F desc) crs = crs := clampCRS_crsOfExponents F desc x s t
  have hsan : sanitizeSimState (elemLenBound F (d κ)) (F.order (d κ)) stS0 = stS0 := by
    have hx : ((x : ZMod qOrd).val) % (F.order (d κ)) = (x : ZMod qOrd).val :=
      Nat.mod_eq_of_lt (x : ZMod qOrd).val_lt
    have hs : ((s : ZMod qOrd).val) % (F.order (d κ)) = (s : ZMod qOrd).val :=
      Nat.mod_eq_of_lt (s : ZMod qOrd).val_lt
    have hcEnc : ∀ g, clampWord (elemLenBound F (d κ)) (F.encode (d κ) g) = F.encode (d κ) g :=
      fun g => clampWord_of_le (length_encode_le_elemLenBound F (d κ) g)
    simp only [sanitizeSimState, stS0, simInitCorrupt, crsOfExponents, desc, hx, hs, hcEnc,
      Option.map_none]
  rw [SSP.eval_run_eq_runWith_of_pure_init _ (.idle, .waiting) (ProbComp.eval_pure _)]
  refine map_fst_runWith_map_state_of_invariant
    (f₁ := fun q st => Machine.closeEval (((fixedCRSMachine F desc crs κ C).handle q).run st))
    (f₂ := fun q st => Machine.closeEval
      (((execMachine fcom.toProtocol (crsCommitSim F d) κ C).handle q).run st))
    (fun _ => (stS0, .idle)) (fun st => st = (.idle, .waiting))
    (.idle, .waiting) rfl ?_ (Z κ z)
  intro q st hst; subst hst
  rcases q with ⟨i, inp⟩ | ⟨⟨i, inp⟩ | ⟨nq | ⟨⟨i, ⟨⟩⟩ | ⟨⟩⟩⟩⟩
  · have hi : i ∈ C := by fin_cases i <;> assumption
    erw [closeEval_execIdeal_inl_of_mem _ _ hi]
    simp only [fixedCRSMachine, fixedCRSMachineWith, hi, ↓reduceIte, StateT.run,
      Machine.closeEval_pure, PMF.pure_map]
    exact ⟨mem_support_pure_snd rfl, rfl⟩
  · erw [closeEval_execIdeal_inr]
    simp only [fixedCRSMachine, fixedCRSMachineWith, StateT.run, Machine.closeEval_pure,
      crsCommitSim, crsCommitSimWith, hsan, evalFcomSimProg_pure, PMF.pure_map]
    exact ⟨mem_support_pure_snd rfl, trivial⟩
  · erw [closeEval_execIdeal_inr]
    cases nq <;> (
      simp only [fixedCRSMachine, fixedCRSMachineWith, h0, h1, ↓reduceIte, StateT.run,
        Machine.closeEval_pure, crsCommitSim, crsCommitSimWith, hsan, evalFcomSimProg_pure,
        PMF.pure_map]
      exact ⟨mem_support_pure_snd rfl, trivial⟩)
  · erw [closeEval_execIdeal_inr]
    by_cases hi : i ∈ C
    · simp only [fixedCRSMachine, fixedCRSMachineWith, hi, ↓reduceIte, hclamp, StateT.run,
        Machine.closeEval_pure, crsCommitSim, crsCommitSimWith, hsan, evalFcomSimProg_pure,
        PMF.pure_map]
      have hcrs_stS0 : ({ h := stS0.wh, u := stS0.wu, v := stS0.wv } : CRSTriple) = crs := rfl
      rw [hcrs_stS0]
      exact ⟨mem_support_pure_snd rfl, rfl⟩
    · simp only [fixedCRSMachine, fixedCRSMachineWith, hi, ↓reduceIte, StateT.run,
        Machine.closeEval_pure, crsCommitSim, crsCommitSimWith, hsan, evalFcomSimProg_pure,
        PMF.pure_map]
      exact ⟨mem_support_pure_snd rfl, trivial⟩
  · erw [closeEval_execIdeal_inr]
    simp only [fixedCRSMachine, fixedCRSMachineWith, hclamp, StateT.run, Machine.closeEval_pure,
      crsCommitSim, crsCommitSimWith, hsan, evalFcomSimProg_pure, PMF.pure_map]
    have hcrs_stS0 : ({ h := stS0.wh, u := stS0.wu, v := stS0.wv } : CRSTriple) = crs := rfl
    rw [hcrs_stS0]
    exact ⟨mem_support_pure_snd rfl, rfl⟩

/-! ### Case 2: Corrupted committer, honest receiver (`0 ∈ C ∧ 1 ∉ C`) -/

private theorem eval_fixedCRS_eq_ideal_corruptCommitter_of_ne (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    (x s t : ZMod (F.order (d κ))) (ht : t ≠ x * s) (prog : ProbOracleComp CRSExecSpec Bool) :
    ((fixedCRSMachine F (d κ) (crsOfExponents F (d κ) x s t) κ C).run prog).eval =
      (ProbOracleComp.runWith
        (fun q st => Machine.closeEval
          (((execMachine fcom.toProtocol (crsCommitSim F d) κ C).handle q).run st))
        prog (simInitCorrupt F (d κ) x s t, .idle)).map Prod.fst := by
  let crs := crsOfExponents F (d κ) x s t
  let base := simInitCorrupt F (d κ) x s t
  have hclamp : clampCRS (elemLenBound F (d κ)) crs = crs :=
    clampCRS_crsOfExponents F (d κ) x s t
  have hsan_base : ∀ (rS : CRSSimRec) (ext : Option Bool),
      (∀ c, rS = .committed (some c) →
        c.c₁.length ≤ elemLenBound F (d κ) ∧ c.c₂.length ≤ elemLenBound F (d κ)) →
      sanitizeSimState (elemLenBound F (d κ)) (F.order (d κ))
          { base with recState := rS, extracted := ext } =
        { base with recState := rS, extracted := ext } := by
    intro rS ext hrS
    have hx : x.val % F.order (d κ) = x.val := Nat.mod_eq_of_lt x.val_lt
    have hs : s.val % F.order (d κ) = s.val := Nat.mod_eq_of_lt s.val_lt
    have hcEnc : ∀ g, clampWord (elemLenBound F (d κ)) (F.encode (d κ) g) = F.encode (d κ) g :=
      fun g => clampWord_of_le (length_encode_le_elemLenBound F (d κ) g)
    cases rS with
    | waiting | opened =>
      simp only [sanitizeSimState, base, simInitCorrupt, crsOfExponents, hx, hs, hcEnc,
        Option.map_none]
    | committed c? =>
      cases c? with
      | none =>
        simp only [sanitizeSimState, base, simInitCorrupt, crsOfExponents, hx, hs, hcEnc,
          Option.map_none]
      | some c =>
        obtain ⟨h1', h2'⟩ := hrS c rfl
        simp only [sanitizeSimState, base, simInitCorrupt, crsOfExponents, hx, hs, hcEnc,
          Option.map_none, h1', h2', and_self, ↓reduceIte]
  let idealOf : CRSReceiverState → CRSSimState × CommitmentState
    | .waiting => (base, .idle)
    | .committed c =>
      let valid :=
        decide (c.c₁.length ≤ elemLenBound F (d κ) ∧ c.c₂.length ≤ elemLenBound F (d κ))
      let ext := if valid then dualModeExtract F (d κ) x.val base.wDelta c else none
      ({ base with recState := .committed (if valid then some c else none), extracted := ext },
        .committed (ext.getD false) true)
    | .opened b => ({ base with recState := .opened, extracted := some b },
      .active b { opened := true, recDelivered := true, openDelivered := true })
  have hsan_ideal : ∀ stR,
      sanitizeSimState (elemLenBound F (d κ)) (F.order (d κ)) (idealOf stR).1 =
        (idealOf stR).1 := by
    intro stR
    cases stR with
    | waiting => exact hsan_base .waiting none (by intro _ h; cases h)
    | opened b => exact hsan_base .opened (some b) (by intro _ h; cases h)
    | committed c =>
      apply hsan_base
      intro c' hc'
      by_cases hv : c.c₁.length ≤ elemLenBound F (d κ) ∧ c.c₂.length ≤ elemLenBound F (d κ)
      · rw [decide_eq_true hv] at hc'
        simp only [↓reduceIte, CRSSimRec.committed.injEq, Option.some.injEq] at hc'
        subst hc'; exact hv
      · rw [decide_eq_false hv] at hc'
        simp only [Bool.false_eq_true, ↓reduceIte, CRSSimRec.committed.injEq, reduceCtorEq] at hc'
  rw [SSP.eval_run_eq_runWith_of_pure_init _ (.idle, .waiting) (ProbComp.eval_pure _)]
  refine map_fst_runWith_map_state_of_invariant
    (f₁ := fun q st => Machine.closeEval (((fixedCRSMachine F (d κ) crs κ C).handle q).run st))
    (f₂ := fun q st => Machine.closeEval
      (((execMachine fcom.toProtocol (crsCommitSim F d) κ C).handle q).run st))
    (fun st => idealOf st.2) (fun st => st.1 = .idle)
    (.idle, .waiting) rfl ?_ prog
  intro q ⟨stC, stR⟩ hstC
  dsimp only at hstC; subst hstC
  have hsan_st := hsan_ideal stR
  have hcrs_base : ({ h := base.wh, u := base.wu, v := base.wv } : CRSTriple) = crs := rfl
  have hbase_x : base.x = x.val := rfl
  have hcrs_st :
      ({ h := (idealOf stR).1.wh, u := (idealOf stR).1.wu, v := (idealOf stR).1.wv } : CRSTriple) =
        crs := by
    cases stR <;> rfl
  rcases q with ⟨i, inp⟩ | ⟨⟨i, inp⟩ | ⟨nq | ⟨⟨i, ⟨⟩⟩ | ⟨⟩⟩⟩⟩
  · -- Party port `.inl (i, inp)`
    by_cases hi0 : i = 0
    · subst hi0
      erw [closeEval_execIdeal_inl_of_mem _ _ h0]
      simp only [fixedCRSMachine, fixedCRSMachineWith, h0, ↓reduceIte, StateT.run,
        Machine.closeEval_pure, PMF.pure_map]
      exact ⟨mem_support_pure_snd rfl, rfl⟩
    · have hi1 : i = 1 := by omega
      subst hi1
      erw [closeEval_execIdeal_inl_of_notMem _ _ h1]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      cases inp <;> cases stR <;> (
        simp only [fixedCRSMachine, fixedCRSMachineWith, h1, h10, ↓reduceIte, StateT.run,
          Machine.closeEval_pure, fcom, fcomVal, ValComState.stepInput, ValComState.receiverView,
          ValComState.committed, idealOf, ProbComp.eval_pure, Bool.false_eq_true, PMF.pure_map]
        exact ⟨mem_support_pure_snd rfl, rfl⟩)
  · -- `.inr (.inl _)`
    erw [closeEval_execIdeal_inr]
    dsimp only [crsCommitSim, crsCommitSimWith, StateT.run]
    rw [hsan_st]
    simp only [fixedCRSMachine, fixedCRSMachineWith, Machine.closeEval_pure,
      evalFcomSimProg_pure, PMF.pure_map]
    rw [hsan_st]
    exact ⟨mem_support_pure_snd rfl, rfl⟩
  · -- `.inr (.inr (.inl nq))`
    erw [closeEval_execIdeal_inr]
    cases nq with
    | readCommit | readOpen =>
      dsimp only [crsCommitSim, crsCommitSimWith, StateT.run]
      rw [hsan_st]
      simp only [fixedCRSMachine, fixedCRSMachineWith, Machine.closeEval_pure,
        h0, ↓reduceIte, evalFcomSimProg_pure, PMF.pure_map]
      rw [hsan_st]
      exact ⟨mem_support_pure_snd rfl, rfl⟩
    | deliverCommit c =>
      cases stR with
      | waiting =>
        have hsan_post := hsan_ideal (.committed c)
        dsimp only [crsCommitSim, crsCommitSimWith, StateT.run]
        rw [hsan_st]
        simp only [h0, h1, ↓reduceIte, idealOf, hbase_x]
        erw [evalFcomSimProg_bind, evalFcomSimProg_query_inl_of_mem h0]
        simp only [ValComState.stepInput, ↓reduceIte, PMF.pure_bind]
        erw [evalFcomSimProg_bind, evalFcomSimProg_query_inr]
        simp only [ValComState.stepBackdoor, ValComState.applyDeliverCommit, PMF.pure_bind,
          ValComState.committed, evalFcomSimProg_pure, fixedCRSMachine, fixedCRSMachineWith,
          h0, h1, ↓reduceIte, Machine.closeEval_pure, PMF.pure_map]
        simp only [idealOf, hbase_x] at hsan_post
        rw [hsan_post]
        exact ⟨mem_support_pure_snd rfl, rfl⟩
      | committed _ | opened _ =>
        dsimp only [crsCommitSim, crsCommitSimWith, StateT.run]
        rw [hsan_st]
        simp only [fixedCRSMachine, fixedCRSMachineWith, h1, ↓reduceIte,
          Machine.closeEval_pure, idealOf, evalFcomSimProg_pure, PMF.pure_map]
        simp only [idealOf] at hsan_st
        rw [hsan_st]
        exact ⟨mem_support_pure_snd rfl, rfl⟩
    | deliverOpen o =>
      cases stR with
      | committed c =>
        by_cases hver : dualModeVerify F (d κ) crs c o = true
        · have hlen : c.c₁.length ≤ elemLenBound F (d κ) ∧
              c.c₂.length ≤ elemLenBound F (d κ) := by
            have hv := hver
            simp only [dualModeVerify, Bool.and_eq_true, beq_iff_eq] at hv
            rw [hv.2]; exact length_dualModeCommit_le F (d κ) x s t o.bit o.rand
          have hext : dualModeExtract F (d κ) x.val base.wDelta c = some o.bit :=
            dualModeExtract_eq_some_of_verify F (d κ) x s t ht c o hver
          have hsan_o := hsan_ideal (.opened o.bit)
          dsimp only [crsCommitSim, crsCommitSimWith, StateT.run]
          rw [hsan_st]
          simp only [h0, h1, ↓reduceIte, idealOf, hlen, and_self, decide_true, hcrs_base,
            hver, hext, beq_self_eq_true, Bool.and_self, Option.getD_some]
          erw [evalFcomSimProg_bind, evalFcomSimProg_query_inl_of_mem h0]
          simp only [ValComState.stepInput, ValComState.applyOpen, ↓reduceIte, PMF.pure_bind,
            ValComState.committed]
          erw [evalFcomSimProg_bind, evalFcomSimProg_query_inr]
          simp only [ValComState.stepBackdoor, ValComState.applyDeliverOpen, Bool.and_self,
            ↓reduceIte, PMF.pure_bind, evalFcomSimProg_pure, fixedCRSMachine, fixedCRSMachineWith,
            h0, h1, hclamp, decide_true, Bool.true_or, hver, Machine.closeEval_pure,
            PMF.pure_map]
          simp only [idealOf] at hsan_o
          rw [hsan_o]
          exact ⟨mem_support_pure_snd rfl, rfl⟩
        · have hvF : dualModeVerify F (d κ) crs c o = false := Bool.eq_false_iff.mpr hver
          dsimp only [crsCommitSim, crsCommitSimWith, StateT.run]
          rw [hsan_st]
          by_cases hlen : c.c₁.length ≤ elemLenBound F (d κ) ∧
              c.c₂.length ≤ elemLenBound F (d κ)
          · simp only [fixedCRSMachine, fixedCRSMachineWith, h0, h1, ↓reduceIte, hclamp,
              decide_true, Bool.true_or, Bool.true_and, hcrs_base, hvF, Bool.false_eq_true,
              Bool.false_and, Machine.closeEval_pure, idealOf, hlen, and_self,
              evalFcomSimProg_pure, PMF.pure_map]
            simp only [idealOf, hlen, and_self, decide_true, ↓reduceIte] at hsan_st
            rw [hsan_st]
            exact ⟨mem_support_pure_snd rfl, rfl⟩
          · simp only [fixedCRSMachine, fixedCRSMachineWith, h0, h1, ↓reduceIte, hclamp,
              decide_true, Bool.true_or, Bool.true_and, hvF, Bool.false_eq_true,
              Machine.closeEval_pure, idealOf, decide_eq_false hlen, evalFcomSimProg_pure,
              PMF.pure_map]
            simp only [idealOf, decide_eq_false hlen, Bool.false_eq_true, ↓reduceIte] at hsan_st
            rw [hsan_st]
            exact ⟨mem_support_pure_snd rfl, rfl⟩
      | waiting | opened _ =>
        have hbase_rec : base.recState = .waiting := rfl
        dsimp only [crsCommitSim, crsCommitSimWith, StateT.run]
        rw [hsan_st]
        simp only [fixedCRSMachine, fixedCRSMachineWith, h1, ↓reduceIte, hbase_rec,
          Machine.closeEval_pure, idealOf, evalFcomSimProg_pure, PMF.pure_map]
        simp only [idealOf] at hsan_st
        rw [hsan_st]
        exact ⟨mem_support_pure_snd rfl, rfl⟩
  · -- CRS party query `.inr (.inr (.inr (.inl (i, ()))))`
    erw [closeEval_execIdeal_inr]
    by_cases hi : i ∈ C <;> (
      dsimp only [crsCommitSim, crsCommitSimWith, StateT.run]
      rw [hsan_st, hcrs_st]
      simp only [fixedCRSMachine, fixedCRSMachineWith, hi, ↓reduceIte, hclamp,
        Machine.closeEval_pure, evalFcomSimProg_pure, PMF.pure_map]
      rw [hsan_st]
      exact ⟨mem_support_pure_snd rfl, rfl⟩)
  · -- CRS backdoor query `.inr (.inr (.inr (.inr ())))`
    erw [closeEval_execIdeal_inr]
    dsimp only [crsCommitSim, crsCommitSimWith, StateT.run]
    rw [hsan_st, hcrs_st]
    simp only [fixedCRSMachine, fixedCRSMachineWith, hclamp, Machine.closeEval_pure,
      evalFcomSimProg_pure, PMF.pure_map]
    rw [hsan_st]
    exact ⟨mem_support_pure_snd rfl, rfl⟩

/-- Unconditional pointwise UC security when committer `0` is corrupted and receiver `1` is honest:
for every (even unbounded) environment `Z` and auxiliary input `z`, distinguishing advantage is at
most `(F.order (d κ))⁻¹ + 1 / 2 ^ κ`. -/
theorem advantage_crsCommit_corruptCommitter_le (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    (Z : Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
      (RoutedNetR CommitmentOutput CRSCommitFullNetR))
    (κ : ℕ) (z : List Bool) :
    advantage (crsCommitProtocol F d) fcom.toProtocol (dummyAdversary 2 _ _)
      (crsCommitSim F d) C Z κ z ≤
      (F.order (d κ) : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ := by
  let desc := d κ
  let qOrd := F.order desc
  rw [advantage, exec_dummyAdversary, eval_exec_crsCommitProtocol_eq_bind_exponents, exec,
    eval_execIdeal_corrupt_eq_bind_exponents F d κ h0]
  let realG : ZMod qOrd → ZMod qOrd → ZMod qOrd → Game := fun x s t =>
    ((fixedCRSMachine F desc (crsOfExponents F desc x s t) κ C).run (Z κ z)).eval
  let idealG : ZMod qOrd → ZMod qOrd → ZMod qOrd → Game := fun x s t =>
    (ProbOracleComp.runWith
      (fun q st => Machine.closeEval
        (((execMachine fcom.toProtocol (crsCommitSim F d) κ C).handle q).run st))
      (Z κ z) (simInitCorrupt F desc x s t, .idle)).map Prod.fst
  have hinner : ∀ x s : ZMod qOrd,
      Game.advantage
        ((F.sampleExp κ desc).eval.bind fun t => realG x s (t : ZMod qOrd))
        ((F.sampleExp κ desc).eval.bind fun t => idealG x s (t : ZMod qOrd)) ≤
        (qOrd : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ := by
    intro x s
    have hbad : ∀ t : ℕ, (t : ZMod qOrd) ≠ x * s →
        realG x s (t : ZMod qOrd) = idealG x s (t : ZMod qOrd) := fun t ht =>
      eval_fixedCRS_eq_ideal_corruptCommitter_of_ne F d κ h0 h1 x s t ht (Z κ z)
    have hadv_le : Game.advantage
        ((F.sampleExp κ desc).eval.bind fun t => realG x s (t : ZMod qOrd))
        ((F.sampleExp κ desc).eval.bind fun t => idealG x s (t : ZMod qOrd)) ≤
        Game.succProbability ((F.sampleExp κ desc).eval.bind fun t =>
          PMF.pure (decide ((t : ZMod qOrd) = x * s))) := by
      refine Game.advantage_bind_le_succProbability_bind _ _ _ _ fun t => ?_
      by_cases ht : (t : ZMod qOrd) = x * s
      · simp only [ht, decide_true, PMF.pure_apply, ↓reduceIte]
        exact ⟨(PMF.coe_le_one _ _).trans le_add_self, (PMF.coe_le_one _ _).trans le_add_self⟩
      · rw [hbad t ht]; exact ⟨le_self_add, le_self_add⟩
    refine hadv_le.trans ?_
    have h1_le := F.advantage_bind_sampleExp_le κ desc
      (fun t : ZMod qOrd => PMF.pure (decide (t = x * s)))
    have hunif : Game.succProbability ((PMF.uniformOfFintype (ZMod qOrd)).bind fun t =>
        PMF.pure (decide (t = x * s))) = (qOrd : ℝ≥0)⁻¹ := by
      simp only [Game.succProbability, @eq_comm _ _ (x * s),
        PMF.uniformOfFintype_bind_decide_eq_apply_true, ZMod.card, ENNReal.toNNReal_inv,
        ENNReal.toNNReal_natCast]
    have hcoe := NNReal.coe_le_coe.mpr h1_le
    rw [Game.coe_advantage, hunif] at hcoe
    rw [← NNReal.coe_le_coe, NNReal.coe_add]
    have hsub := (abs_le.mp hcoe).2
    push_cast at hsub ⊢
    linarith
  refine Game.advantage_bind_le_nnreal _ _ _ fun x => ?_
  refine Game.advantage_bind_le_nnreal _ _ _ fun s => ?_
  exact hinner (x : ZMod qOrd) (s : ZMod qOrd)

end Cslib.Crypto.Protocols.UC
