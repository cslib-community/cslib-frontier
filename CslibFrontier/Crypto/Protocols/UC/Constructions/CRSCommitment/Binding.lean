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
for a fixed group order `q` the `q⁻¹` term does not vanish). The concrete honest-committer DDH
advantage bound (`0 ∉ C`) and `fixedCRSRun` live in
`CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.Security`; the strict-PPT
word-model certificates and the emulation theorem for `Computational.EmulatesOn` are in
`CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.Certificates` and
`CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.Realize` (#5293, #8377).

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

* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: CRS model
  ($\mathcal{F}_{\mathrm{crs}}$) and Section 2.2, Figure 2 ($\mathcal{F}_{\mathrm{com}}$, p. 10 in
  Cryptology ePrint Archive, Report 2001/055); see `CRS.lean` and `Commitment.lean` for Frontier's
  eager initialization, single implicit session, pullable backdoor, and delivery API.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and hybrid models.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Probability
open Cslib.Crypto
open scoped ENNReal NNReal

/-! ### Shared execution and `runWith` helpers -/

namespace CRSCommitmentInternal

/-- Environment oracle specification for the $\mathcal{F}_{\mathrm{crs}}$-hybrid commitment
execution. -/
abbrev CRSExecSpec :=
  execSpec 2 CommitmentInput CommitmentOutput
    (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
    (RoutedNetR CommitmentOutput CRSCommitFullNetR)

/-- Closed PMF evaluator running a simulator program `p` against `corruptRouter C fcom` from ideal
state `fSt`. -/
@[expose] noncomputable def evalFcomSimProg {α : Type} (C : Finset (Fin 2))
    (p : ProbOracleComp (netSpec (RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
      (RoutedNetR CommitmentOutput (Option CommitmentOutput))) α)
    (fSt : CommitmentState) : PMF (α × CommitmentState) :=
  Machine.closeEval ((corruptRouter C (fcom.toProtocol 0 C)).runFrom
    (Machine.liftRightProgram _ p) fSt)

/-- `evalFcomSimProg` maps `pure a` to `PMF.pure (a, fSt)`. -/
theorem evalFcomSimProg_pure {α : Type} (C : Finset (Fin 2)) (a : α)
    (fSt : CommitmentState) :
    evalFcomSimProg C (pure a) fSt = PMF.pure (a, fSt) := by
  unfold evalFcomSimProg
  rfl

/-- Bind law for `evalFcomSimProg`. -/
theorem evalFcomSimProg_bind {α β : Type} (C : Finset (Fin 2))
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

/-- Backdoor query law for `evalFcomSimProg` against `fcom`. -/
theorem evalFcomSimProg_query_inr (C : Finset (Fin 2)) (bd : CommitmentBackdoor)
    (fSt : CommitmentState) :
    evalFcomSimProg C (queryNet (.inr bd)) fSt =
      PMF.pure (.inr (fSt.stepBackdoor bd).1, (fSt.stepBackdoor bd).2) := by
  have h := closeEval_ideal_queryNet_inr fcom 0 C bd fSt
  simp only [fcom, fcomVal, StateT.run, ProbComp.eval_pure, PMF.pure_map] at h
  exact h

/-- Closed PMF step of an ideal `fcom` execution on an adversary query. -/
theorem closeEval_execIdeal_inr (S : FcomAdversary
    (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
    (RoutedNetR CommitmentOutput CRSCommitFullNetR))
    (κ : ℕ) (C : Finset (Fin 2)) (q : RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
    (stS : (S κ C).State) (fSt : CommitmentState) :
    Machine.closeEval (((execMachine fcom.toProtocol S κ C).handle (.inr q)).run (stS, fSt)) =
      (evalFcomSimProg C (((S κ C).handle q).run stS) fSt).map
        fun ((reply, simState), idealState) => (reply, (simState, idealState)) :=
  Machine.closeEval_comp_handle (liftAdversary (S κ C))
    (corruptRouter C (fcom.toProtocol κ C)) (.inr q) stS fSt

/-- Closed PMF step of an ideal `fcom` execution on a corrupted party's input. -/
theorem closeEval_execIdeal_inl_of_mem (S : FcomAdversary
    (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
    (RoutedNetR CommitmentOutput CRSCommitFullNetR))
    (κ : ℕ) {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∈ C) (x : CommitmentInput)
    (stS : (S κ C).State) (fSt : CommitmentState) :
    Machine.closeEval (((execMachine fcom.toProtocol S κ C).handle (.inl (i, x))).run (stS, fSt)) =
      PMF.pure (none, (stS, fSt)) := by
  rw [execMachine_handle_inl_of_mem fcom.toProtocol S κ C hi x]
  exact Machine.closeEval_pure (none, (stS, fSt))

/-- Closed PMF step of an ideal `fcom` execution on an honest party's input. -/
theorem closeEval_execIdeal_inl_of_notMem (S : FcomAdversary
    (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
    (RoutedNetR CommitmentOutput CRSCommitFullNetR))
    (κ : ℕ) {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∉ C) (x : CommitmentInput)
    (stS : (S κ C).State) (fSt : CommitmentState) :
    Machine.closeEval (((execMachine fcom.toProtocol S κ C).handle (.inl (i, x))).run (stS, fSt)) =
      ((fcom.onInput i x fSt).eval).map fun p => (p.1, (stS, p.2)) := by
  rw [execMachine_handle_inl_of_notMem fcom.toProtocol S κ C hi x (stS, fSt),
    Machine.closeEval_map]
  exact congrArg (PMF.map _) (Machine.closeEval_sample ((fcom.onInput i x).run fSt))

/-- Every triple in the support of `crsSample F d κ` has the canonical exponent form
`crsOfExponents F (d κ) x s t`. -/
theorem mem_support_crsSample {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc} {κ : ℕ}
    {crs : CRSTriple} (hcrs : crs ∈ (crsSample F d κ).eval.support) :
    ∃ x s t : ℕ, crs = crsOfExponents F (d κ) x s t := by
  simp only [crsSample, ProbComp.eval_bind, ProbComp.eval_pure, F.smul_encode,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hcrs
  rcases hcrs with ⟨x, _, s, _, t, _, rfl⟩
  exact ⟨x, s, t, rfl⟩

/-- Closed PMF evaluator running a party-port program `p` against `corruptRouter C fcrs` from
CRS triple `crs`. -/
@[expose] noncomputable def evalFcrsProg {α : Type} (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (p : ProbOracleComp (partySpec 2 Unit CRSTriple) α)
    (crs : CRSTriple) : PMF (α × CRSTriple) :=
  Machine.closeEval
    ((corruptRouter C ((fcrs 2 (crsSample F d)).toProtocol κ C)).runFrom (liftParty p) crs)

/-- `evalFcrsProg` commutes with postprocessing on its output pair. -/
theorem evalFcrsProg_map {α β : Type} (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (f : α → β)
    (p : ProbOracleComp (partySpec 2 Unit CRSTriple) α) (crs : CRSTriple) :
    evalFcrsProg F d κ C (f <$> p) crs =
      (evalFcrsProg F d κ C p crs).map (Prod.map f _root_.id) := by
  unfold evalFcrsProg
  erw [liftParty_map, Machine.runFrom_map, Machine.closeEval_map]
  rfl

/-- Loop invariant for the single-session fixed-CRS reduction: the shared CRS triple stays
equal to `crs₀`, and any stored commitment/opening fields satisfy the length and order bounds. -/
@[expose] def fixedCRSInv (F : PrimeOrderGroupFamily) (desc : F.Desc) (crs₀ : CRSTriple)
    (st : (CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState) × CRSTriple) : Prop :=
  st.2 = crs₀ ∧ match st.1.1 with
    | .idle => True
    | .committed c o | .opened c o =>
      c.c₁.length ≤ elemLenBound F desc ∧ c.c₂.length ≤ elemLenBound F desc ∧
        o.rand < F.order desc

end CRSCommitmentInternal

open CRSCommitmentInternal

private theorem mem_support_pure_snd {α State : Type} {inv : State → Prop} {a : α} {s' : State}
    (hinv : inv s') : ∀ x s, (x, s) ∈ (PMF.pure (a, s')).support → inv s :=
  fun _ _ hp => by rw [PMF.mem_support_pure_iff] at hp; cases hp; exact hinv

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

private theorem evalFcomSimProg_ret_step {State : Type} {C : Finset (Fin 2)} {B q : ℕ}
    {represent : State → CRSSimState × CommitmentState} {inv : State → Prop}
    {r : RoutedNetR CommitmentOutput CRSCommitFullNetR} {st : State}
    {simSt : CRSSimState} {idealSt : CommitmentState}
    (hsan : sanitizeSimState B q simSt = simSt)
    (hinv : inv st) (hrep : represent st = (simSt, idealSt)) :
    (∀ a s', (a, s') ∈ (Machine.closeEval (pure (r, st))).support → inv s') ∧
    (Machine.closeEval (pure (r, st))).map (fun (a, s') => (a, represent s')) =
      (evalFcomSimProg C (pure (r, sanitizeSimState B q simSt)) idealSt).map
        fun ((reply, simState), idealState) => (reply, (simState, idealState)) := by
  simp only [hsan, evalFcomSimProg_pure, Machine.closeEval_pure, PMF.pure_map, hrep]
  exact ⟨mem_support_pure_snd hinv, trivial⟩

private theorem evalFcomSimProg_query_inl_of_mem {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∈ C)
    (inp : CommitmentInput) (fSt : CommitmentState) :
    evalFcomSimProg C (queryNet (.inl (i, inp))) fSt =
      PMF.pure (.inl (fSt.stepInput 0 i inp).1, (fSt.stepInput 0 i inp).2) := by
  have h := closeEval_ideal_queryNet_inl fcom 0 C i inp fSt
  simp only [hi, ↓reduceIte, fcom, fcomVal, StateT.run, ProbComp.eval_pure, PMF.pure_map] at h
  exact h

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

private theorem crsCommitProtocol_init_eval (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) :
    (corruptRouter C (crsCommitProtocol F d κ C)).init.eval =
      (crsSample F d κ).eval.map fun crs => ((.idle, .waiting), crs) := by
  simp only [corruptRouter, crsCommitProtocol, compose, Machine.comp, hybridWrap,
    crsCommitHybrid, crsCommitHybridAt, fcrs, IdealFunctionality.toProtocol, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.pure_bind, PMF.map, Function.comp_def]

namespace CRSCommitmentInternal

/-- Single-session party-port step invariant and `fixedCRSMachine` equivalence when `i ∉ C`. -/
theorem fixedCRS_step_party_notMem (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (x s t : ℕ) {i : Fin 2} (hi : i ∉ C)
    (inp : CommitmentInput) (st : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState)
    (hinv : fixedCRSInv F (d κ) (crsOfExponents F (d κ) x s t)
      (st, crsOfExponents F (d κ) x s t)) :
    let crs₀ := crsOfExponents F (d κ) x s t
    (∀ reply st' crs', ((reply, st'), crs') ∈ (evalFcrsProg F d κ C
        (((crsCommitHybridAt F (d κ) κ C).handle (.inl (i, inp))).run st) crs₀).support →
        fixedCRSInv F (d κ) crs₀ (st', crs')) ∧
      (evalFcrsProg F d κ C
          (((crsCommitHybridAt F (d κ) κ C).handle (.inl (i, inp))).run st) crs₀).map Prod.fst =
        Machine.closeEval (((fixedCRSMachine F (d κ) crs₀ κ C).handle (.inl (i, inp))).run st) := by
  intro crs₀
  have hclamp : clampCRS (elemLenBound F (d κ)) crs₀ = crs₀ := clampCRS_crsOfExponents _ _ x s t
  have hpure : ∀ {r : Option CommitmentOutput}
      {st' : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState},
      fixedCRSInv F (d κ) crs₀ (st', crs₀) →
      (∀ reply s' crs', ((reply, s'), crs') ∈
          (evalFcrsProg F d κ C (pure (r, st')) crs₀).support →
          fixedCRSInv F (d κ) crs₀ (s', crs')) ∧
        (evalFcrsProg F d κ C (pure (r, st')) crs₀).map Prod.fst =
          Machine.closeEval (pure (r, st')) := by
    intro r st' hst'
    simp only [evalFcrsProg_pure, PMF.mem_support_pure_iff, Prod.mk.injEq, PMF.pure_map,
      Machine.closeEval_pure]
    refine ⟨fun _ _ _ h => ?_, trivial⟩
    rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
    exact hst'
  rcases st with ⟨stC, stR⟩
  dsimp only [crsCommitHybridAt, fixedCRSMachine, fixedCRSMachineWith, StateT.run]
  by_cases hi0 : i = 0
  · subst hi0
    cases inp with
    | commit b =>
      cases stC with
      | idle =>
        simp only [hi, ↓reduceIte, hclamp]
        erw [evalFcrsProg_bind, evalFcrsProg_query_of_notMem F d κ hi, PMF.pure_bind,
          evalFcrsProg_bind, evalFcrsProg_sample, PMF.bind_map]
        simp only [evalFcrsProg_pure, Function.comp_def, PMF.map_bind, PMF.pure_map, hclamp,
          Machine.closeEval_bind, Machine.closeEval_sample, Machine.closeEval_pure]
        refine ⟨fun _ _ _ hp => ?_, trivial⟩
        erw [PMF.mem_support_bind_iff] at hp
        rcases hp with ⟨r, _, hp⟩; erw [PMF.mem_support_pure_iff] at hp; cases hp
        have hlen := length_dualModeCommit_le F (d κ) x s t b (r % F.order (d κ))
        exact ⟨rfl, hlen.1, hlen.2, Nat.mod_lt r (NeZero.pos _)⟩
      | committed _ _ | opened _ _ =>
        simp only [hi, ↓reduceIte]; exact hpure hinv
    | openCom | query =>
      cases stC <;> (simp only [hi, ↓reduceIte]; exact hpure hinv)
  · cases inp <;> cases stR <;> (simp only [hi, hi0, ↓reduceIte]; exact hpure hinv)

/-- Single-session channel-port step invariant and `fixedCRSMachine` equivalence. -/
theorem fixedCRS_step_channel (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (crs₀ : CRSTriple)
    (hclamp : clampCRS (elemLenBound F (d κ)) crs₀ = crs₀)
    (nq : CRSCommitNetQ) (st : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState)
    (hinv : fixedCRSInv F (d κ) crs₀ (st, crs₀)) :
    (∀ reply st' crs', ((reply, st'), crs') ∈ (evalFcrsProg F d κ C
        (((crsCommitHybridAt F (d κ) κ C).handle (.inr nq)).run st) crs₀).support →
        fixedCRSInv F (d κ) crs₀ (st', crs')) ∧
      (evalFcrsProg F d κ C
          (((crsCommitHybridAt F (d κ) κ C).handle (.inr nq)).run st) crs₀).map
          (fun p => ((.inr (.inl p.1.1) : RoutedNetR CommitmentOutput CRSCommitFullNetR), p.1.2)) =
        Machine.closeEval
          (((fixedCRSMachine F (d κ) crs₀ κ C).handle (.inr (.inr (.inl nq)))).run st) := by
  have hNet : ∀ {r : CRSCommitNetR} {st'}, fixedCRSInv F (d κ) crs₀ (st', crs₀) →
      (∀ reply s' crs', ((reply, s'), crs') ∈
          (evalFcrsProg F d κ C (pure (r, st')) crs₀).support →
          fixedCRSInv F (d κ) crs₀ (s', crs')) ∧
        (evalFcrsProg F d κ C (pure (r, st')) crs₀).map
          (fun p => ((.inr (.inl p.1.1) : RoutedNetR CommitmentOutput CRSCommitFullNetR), p.1.2)) =
          Machine.closeEval
            (pure ((.inr (.inl r) : RoutedNetR CommitmentOutput CRSCommitFullNetR), st')) := by
    intro r st' hst'
    simp only [evalFcrsProg_pure, PMF.mem_support_pure_iff, Prod.mk.injEq, PMF.pure_map,
      Machine.closeEval_pure]
    exact ⟨fun _ _ _ ⟨⟨rfl, rfl⟩, rfl⟩ => hst', trivial⟩
  rcases st with ⟨stC, stR⟩; rcases hinv with ⟨_, hstC⟩
  dsimp only [crsCommitHybridAt, fixedCRSMachine, fixedCRSMachineWith, StateT.run]
  cases nq with
  | readCommit =>
    cases stC with
    | idle => exact hNet ⟨rfl, trivial⟩
    | committed _ _ | opened _ _ =>
      dsimp only
      rw [clampWord_of_le hstC.1, clampWord_of_le hstC.2.1]; exact hNet ⟨rfl, hstC⟩
  | readOpen =>
    cases stC with
    | idle | committed _ _ => exact hNet ⟨rfl, hstC⟩
    | opened _ _ =>
      dsimp only
      rw [Nat.mod_eq_of_lt hstC.2.2]; exact hNet ⟨rfl, hstC⟩
  | deliverCommit c =>
    by_cases h1 : (1 : Fin 2) ∈ C
    · simp only [h1, ↓reduceIte]; exact hNet ⟨rfl, hstC⟩
    · simp only [h1, ↓reduceIte]
      cases stR with
      | committed _ | opened _ => exact hNet ⟨rfl, hstC⟩
      | waiting =>
        by_cases h0 : (0 : Fin 2) ∈ C
        · simp only [h0, ↓reduceIte]; exact hNet ⟨rfl, hstC⟩
        · simp only [h0, ↓reduceIte]
          cases stC with
          | idle => exact hNet ⟨rfl, hstC⟩
          | committed c' _ | opened c' _ =>
            by_cases hcc : c = c' <;> (simp only [hcc, ↓reduceIte]; exact hNet ⟨rfl, hstC⟩)
  | deliverOpen o =>
    by_cases h1 : (1 : Fin 2) ∈ C
    · simp only [h1, ↓reduceIte]; exact hNet ⟨rfl, hstC⟩
    · simp only [h1, ↓reduceIte]
      cases stR with
      | waiting | opened _ => exact hNet ⟨rfl, hstC⟩
      | committed c =>
        dsimp only
        by_cases hallow : (decide ((0 : Fin 2) ∈ C) ||
            match (generalizing := false) stC with
            | .opened _ o' => decide (o = o') | _ => false) = true
        · erw [hallow]
          simp only [Bool.true_and, ↓reduceIte]
          erw [evalFcrsProg_bind, evalFcrsProg_query_of_notMem F d κ h1, PMF.pure_bind]
          simp only [hclamp]
          cases dualModeVerify F (d κ) crs₀ c o <;>
            (simp only [Bool.false_eq_true, ↓reduceIte]; exact hNet ⟨rfl, hstC⟩)
        · have hallowF := Bool.eq_false_iff.mpr hallow
          erw [hallowF]
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact hNet ⟨rfl, hstC⟩

end CRSCommitmentInternal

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
  rw [SSP.eval_run_eq_runWith MReal prog, crsCommitProtocol_init_eval]
  erw [PMF.bind_map]
  refine PMF.bind_congr_on_support (crsSample F d κ).eval _ _ fun crs hcrs => ?_
  rcases mem_support_crsSample hcrs with ⟨x, s, t, rfl⟩
  let crs₀ := crsOfExponents F (d κ) x s t
  rw [SSP.eval_run_eq_runWith_of_pure_init (fixedCRSMachine F (d κ) crs₀ κ C)
    (.idle, .waiting) (ProbComp.eval_pure _)]
  have hclamp : clampCRS (elemLenBound F (d κ)) crs₀ = crs₀ := clampCRS_crsOfExponents _ _ x s t
  let f₁ := fun q st => Machine.closeEval ((MReal.handle q).run st)
  let f₂ := fun q st => Machine.closeEval (((fixedCRSMachine F (d κ) crs₀ κ C).handle q).run st)
  suffices hstep : ∀ q st, fixedCRSInv F (d κ) crs₀ st →
      (∀ a st', (a, st') ∈ (f₁ q st).support → fixedCRSInv F (d κ) crs₀ st') ∧
      (f₁ q st).map (fun (a, st') => (a, st'.1)) = f₂ q st.1 from
    ProbOracleComp.runWith_map_fst_of_invariant f₁ f₂ Prod.fst (fixedCRSInv F (d κ) crs₀)
      (fun q st hs => (hstep q st hs).1) (fun q st hs => (hstep q st hs).2)
      prog ((.idle, .waiting), crs₀) ⟨rfl, trivial⟩
  intro q ⟨st, crs'⟩ ⟨hcrs', hst⟩
  subst hcrs'; dsimp only [f₁, f₂, MReal]
  rcases q with ⟨i, inp⟩ | ⟨⟨i, inp⟩ | ⟨nq | ⟨⟨i, ⟨⟩⟩ | ⟨⟩⟩⟩⟩
  · by_cases hi : i ∈ C
    · erw [closeEval_crsCommitReal_inl_of_mem F d κ hi]
      simp only [fixedCRSMachine, fixedCRSMachineWith, hi, ↓reduceIte, StateT.run]
      exact Machine.closeEval_pure_step ⟨rfl, hst⟩ rfl
    · erw [closeEval_crsCommitReal_inl_of_notMem F d κ hi]
      have h := fixedCRS_step_party_notMem F d κ C x s t hi inp st ⟨rfl, hst⟩
      refine ⟨fun _ _ hp => ?_, ?_⟩
      · rw [PMF.mem_support_map_iff] at hp
        rcases hp with ⟨⟨⟨_, s'⟩, c'⟩, hs, hEq⟩
        cases hEq
        exact h.1 _ s' c' hs
      · simp only [PMF.map_comp, Function.comp_def]; exact h.2
  · erw [closeEval_crsCommitReal_inr_inl]; exact Machine.closeEval_pure_step ⟨rfl, hst⟩ rfl
  · erw [closeEval_crsCommitReal_inr_inr_inl]
    have h := fixedCRS_step_channel F d κ C crs₀ hclamp nq st ⟨rfl, hst⟩
    refine ⟨fun _ _ hp => ?_, ?_⟩
    · rw [PMF.mem_support_map_iff] at hp
      rcases hp with ⟨⟨⟨_, s'⟩, c'⟩, hs, hEq⟩
      cases hEq
      exact h.1 _ s' c' hs
    · simp only [PMF.map_comp, Function.comp_def]; exact h.2
  · erw [closeEval_crsCommitReal_inr_inr_inr_inl]
    by_cases hi : i ∈ C <;>
      (simp only [hi, ↓reduceIte, fixedCRSMachine, fixedCRSMachineWith, hclamp, StateT.run]
       exact Machine.closeEval_pure_step ⟨rfl, hst⟩ rfl)
  · erw [closeEval_crsCommitReal_inr_inr_inr_inr]
    simp only [fixedCRSMachine, fixedCRSMachineWith, hclamp, StateT.run]
    exact Machine.closeEval_pure_step ⟨rfl, hst⟩ rfl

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
  rcases mem_support_crsSample hcrs with ⟨x, s, t, rfl⟩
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

private theorem sanitizeSimState_simInitCorrupt (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (x s t : ZMod (F.order desc)) (rS : CRSSimRec) (ext : Option Bool)
    (hrS : ∀ c, rS = .committed (some c) →
      c.c₁.length ≤ elemLenBound F desc ∧ c.c₂.length ≤ elemLenBound F desc) :
    sanitizeSimState (elemLenBound F desc) (F.order desc)
        { simInitCorrupt F desc x s t with recState := rS, extracted := ext } =
      { simInitCorrupt F desc x s t with recState := rS, extracted := ext } := by
  have hx : x.val % F.order desc = x.val := Nat.mod_eq_of_lt x.val_lt
  have hs : s.val % F.order desc = s.val := Nat.mod_eq_of_lt s.val_lt
  have hcEnc : ∀ g, clampWord (elemLenBound F desc) (F.encode desc g) = F.encode desc g :=
    fun g => clampWord_of_le (length_encode_le_elemLenBound F desc g)
  cases rS with
  | waiting | opened =>
    simp only [sanitizeSimState, simInitCorrupt, crsOfExponents, hx, hs, hcEnc, Option.map_none]
  | committed c? =>
    cases c? with
    | none =>
      simp only [sanitizeSimState, simInitCorrupt, crsOfExponents, hx, hs, hcEnc, Option.map_none]
    | some c =>
      obtain ⟨h1', h2'⟩ := hrS c rfl
      simp only [sanitizeSimState, simInitCorrupt, crsOfExponents, hx, hs, hcEnc, Option.map_none,
        h1', h2', and_self, ↓reduceIte]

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

namespace CRSCommitmentInternal

/-- Factors the real $\mathcal{F}_{\mathrm{crs}}$-hybrid commitment execution into three
independent `F.sampleExp` setup draws feeding `fixedCRSMachine`. -/
theorem eval_exec_crsCommitProtocol_eq_bind_exponents (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (C : Finset (Fin 2)) (prog : ProbOracleComp CRSExecSpec Bool) :
    ((corruptRouter C (crsCommitProtocol F d κ C)).run prog).eval =
      (F.sampleExp κ (d κ)).eval.bind fun x =>
        (F.sampleExp κ (d κ)).eval.bind fun s =>
          (F.sampleExp κ (d κ)).eval.bind fun t =>
            ((fixedCRSMachine F (d κ) (crsOfExponents F (d κ) x s t) κ C).run prog).eval := by
  rw [eval_exec_crsCommitProtocol_eq_fixedCRS, crsSample_eval_eq]
  simp only [PMF.bind_bind, PMF.pure_bind]

end CRSCommitmentInternal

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
  have hsan : sanitizeSimState (elemLenBound F (d κ)) (F.order (d κ)) stS0 = stS0 :=
    sanitizeSimState_simInitCorrupt F (d κ) x s t .waiting none (fun _ h => by cases h)
  have hcrs_stS0 : ({ h := stS0.wh, u := stS0.wu, v := stS0.wv } : CRSTriple) = crs := rfl
  rw [SSP.eval_run_eq_runWith_of_pure_init _ (.idle, .waiting) (ProbComp.eval_pure _)]
  let f₁ := fun q st => Machine.closeEval (((fixedCRSMachine F desc crs κ C).handle q).run st)
  let f₂ := fun q st => Machine.closeEval
    (((execMachine fcom.toProtocol (crsCommitSim F d) κ C).handle q).run st)
  suffices hstep : ∀ q st, st = (.idle, .waiting) →
      (∀ a st', (a, st') ∈ (f₁ q st).support → st' = (.idle, .waiting)) ∧
      (f₁ q st).map (fun (a, _) => (a, (stS0, (ValComState.idle : CommitmentState)))) =
        f₂ q (stS0, .idle) from
    ProbOracleComp.runWith_map_fst_of_invariant f₁ f₂
      (fun _ => (stS0, (ValComState.idle : CommitmentState)))
      (fun st => st = (.idle, .waiting)) (fun q st hs => (hstep q st hs).1)
      (fun q st hs => (hstep q st hs).2) (Z κ z) (.idle, .waiting) rfl
  intro q st hst; subst hst; dsimp only [f₁, f₂]
  have hRet := fun {r} => evalFcomSimProg_ret_step (C := C)
    (represent := fun (_ : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState) =>
      (stS0, .idle))
    (inv := fun st => st = (.idle, .waiting)) (r := r) (st := (.idle, .waiting)) hsan rfl rfl
  rcases q with ⟨i, inp⟩ | qNet
  · have hi : i ∈ C := by fin_cases i <;> assumption
    erw [closeEval_execIdeal_inl_of_mem _ _ hi]
    simp only [fixedCRSMachine, fixedCRSMachineWith, hi, ↓reduceIte, StateT.run,
      Machine.closeEval_pure, PMF.pure_map]
    exact ⟨mem_support_pure_snd rfl, rfl⟩
  · erw [closeEval_execIdeal_inr]
    rcases qNet with ⟨i, inp⟩ | (⟨⟩ | ⟨⟩ | c | o) | ⟨i, ⟨⟩⟩ | ⟨⟩ <;>
      (dsimp only [fixedCRSMachine, fixedCRSMachineWith, crsCommitSim, crsCommitSimWith,
        StateT.run]; rw [hsan])
    · exact hRet
    · simp only [h0, ↓reduceIte]; exact hRet
    · simp only [h0, ↓reduceIte]; exact hRet
    · simp only [h1, ↓reduceIte]; exact hRet
    · simp only [h1, ↓reduceIte]; exact hRet
    · rw [hcrs_stS0, hclamp]; by_cases hi : i ∈ C <;> (simp only [hi, ↓reduceIte]; exact hRet)
    · rw [hcrs_stS0, hclamp]; exact hRet

/-! ### Case 2: Corrupted committer, honest receiver (`0 ∈ C ∧ 1 ∉ C`) -/

private noncomputable def corruptCommitterIdeal (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (x s t : ZMod (F.order desc)) : CRSReceiverState → CRSSimState × CommitmentState
  | .waiting => (simInitCorrupt F desc x s t, .idle)
  | .committed c =>
    let base := simInitCorrupt F desc x s t
    let valid := decide (c.c₁.length ≤ elemLenBound F desc ∧ c.c₂.length ≤ elemLenBound F desc)
    let ext := if valid then dualModeExtract F desc x.val base.wDelta c else none
    ({ base with recState := .committed (if valid then some c else none), extracted := ext },
      .committed (ext.getD false) true)
  | .opened b => ({ simInitCorrupt F desc x s t with recState := .opened, extracted := some b },
    .active b { opened := true, recDelivered := true, openDelivered := true })

private theorem sanitizeSimState_corruptCommitterIdeal (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (x s t : ZMod (F.order desc)) (stR : CRSReceiverState) :
    sanitizeSimState (elemLenBound F desc) (F.order desc)
        (corruptCommitterIdeal F desc x s t stR).1 =
      (corruptCommitterIdeal F desc x s t stR).1 := by
  cases stR with
  | waiting => exact sanitizeSimState_simInitCorrupt F desc x s t _ _ (fun _ h => by cases h)
  | opened _ => exact sanitizeSimState_simInitCorrupt F desc x s t _ _ (fun _ h => by cases h)
  | committed c =>
    refine sanitizeSimState_simInitCorrupt F desc x s t _ _ fun c' hc' => ?_
    split_ifs at hc' with hv <;> cases hc'
    exact of_decide_eq_true hv

private theorem corruptCommitterIdeal_crs (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (x s t : ZMod (F.order desc)) (stR : CRSReceiverState) :
    ({ h := (corruptCommitterIdeal F desc x s t stR).1.wh
       u := (corruptCommitterIdeal F desc x s t stR).1.wu
       v := (corruptCommitterIdeal F desc x s t stR).1.wv } : CRSTriple) =
      crsOfExponents F desc x s t := by
  cases stR <;> rfl

private theorem corruptCommitterIdeal_recState (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (x s t : ZMod (F.order desc)) (stR : CRSReceiverState) :
    (corruptCommitterIdeal F desc x s t stR).1.recState = match stR with
      | .waiting => .waiting
      | .committed c => .committed (if decide (c.c₁.length ≤ elemLenBound F desc ∧
          c.c₂.length ≤ elemLenBound F desc) then some c else none)
      | .opened _ => .opened := by
  cases stR <;> rfl

private theorem eval_fixedCRS_eq_ideal_corruptCommitter_of_ne (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    (x s t : ZMod (F.order (d κ))) (ht : t ≠ x * s) (prog : ProbOracleComp CRSExecSpec Bool) :
    ((fixedCRSMachine F (d κ) (crsOfExponents F (d κ) x s t) κ C).run prog).eval =
      (ProbOracleComp.runWith
        (fun q st => Machine.closeEval
          (((execMachine fcom.toProtocol (crsCommitSim F d) κ C).handle q).run st))
        prog (simInitCorrupt F (d κ) x s t, .idle)).map Prod.fst := by
  have hclamp := clampCRS_crsOfExponents F (d κ) x s t
  rw [SSP.eval_run_eq_runWith_of_pure_init _ (.idle, .waiting) (ProbComp.eval_pure _)]
  let f₁ := fun q (st : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState) =>
    Machine.closeEval
      (((fixedCRSMachine F (d κ) (crsOfExponents F (d κ) x s t) κ C).handle q).run st)
  let f₂ := fun q (st : CRSSimState × CommitmentState) =>
    Machine.closeEval
      (((execMachine fcom.toProtocol (crsCommitSim F d) κ C).handle q).run st)
  let rep : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState →
      CRSSimState × CommitmentState := fun st =>
    ((corruptCommitterIdeal F (d κ) x s t st.2).1, (corruptCommitterIdeal F (d κ) x s t st.2).2)
  suffices hstep : ∀ q st, st.1 = .idle →
      (∀ a st', (a, st') ∈ (f₁ q st).support → st'.1 = .idle) ∧
      (f₁ q st).map (fun (a, st') => (a, rep st')) = f₂ q (rep st) from
    ProbOracleComp.runWith_map_fst_of_invariant f₁ f₂ rep (fun st => st.1 = .idle)
      (fun q st hs => (hstep q st hs).1) (fun q st hs => (hstep q st hs).2)
      prog (.idle, .waiting) rfl
  intro q ⟨stC, stR⟩ hstC; dsimp only [f₁, f₂, rep] at hstC ⊢; subst hstC
  have hsan_st := sanitizeSimState_corruptCommitterIdeal F (d κ) x s t stR
  have hcrs_st := corruptCommitterIdeal_crs F (d κ) x s t stR
  have hrec_st := corruptCommitterIdeal_recState F (d κ) x s t stR
  have hRet := fun {r} => evalFcomSimProg_ret_step (C := C)
    (represent := fun (st : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState) =>
      ((corruptCommitterIdeal F (d κ) x s t st.2).1,
        (corruptCommitterIdeal F (d κ) x s t st.2).2))
    (inv := fun st => st.1 = .idle) (r := r) (st := (.idle, stR)) hsan_st rfl rfl
  rcases q with ⟨i, inp⟩ | qNet
  · by_cases hi0 : i = 0
    · subst hi0; erw [closeEval_execIdeal_inl_of_mem _ _ h0]
      simp only [fixedCRSMachine, fixedCRSMachineWith, h0, ↓reduceIte, StateT.run,
        Machine.closeEval_pure, PMF.pure_map]
      exact ⟨mem_support_pure_snd rfl, rfl⟩
    · have hi1 : i = 1 := by omega
      subst hi1; erw [closeEval_execIdeal_inl_of_notMem _ _ h1]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      cases inp <;> cases stR <;> (
        simp only [fixedCRSMachine, fixedCRSMachineWith, h1, h10, ↓reduceIte, StateT.run,
          Machine.closeEval_pure, fcom, fcomVal, ValComState.stepInput, ValComState.receiverView,
          ValComState.committed, corruptCommitterIdeal, ProbComp.eval_pure,
          Bool.false_eq_true, PMF.pure_map]
        exact ⟨mem_support_pure_snd rfl, rfl⟩)
  · erw [closeEval_execIdeal_inr]
    rcases qNet with ⟨i, inp⟩ | (⟨⟩ | ⟨⟩ | c | o) | ⟨i, ⟨⟩⟩ | ⟨⟩ <;>
      (dsimp only [fixedCRSMachine, fixedCRSMachineWith, crsCommitSim, crsCommitSimWith,
        StateT.run]; rw [hsan_st])
    · exact hRet
    · simp only [h0, ↓reduceIte]; exact hRet
    · simp only [h0, ↓reduceIte]; exact hRet
    · cases stR with
      | waiting =>
        have hsan_post := sanitizeSimState_corruptCommitterIdeal F (d κ) x s t (.committed c)
        have hbase_x : (simInitCorrupt F (d κ) x s t).x = x.val := rfl
        simp only [h0, h1, ↓reduceIte, corruptCommitterIdeal, hbase_x]
        erw [evalFcomSimProg_bind, evalFcomSimProg_query_inl_of_mem h0]
        simp only [ValComState.stepInput, ↓reduceIte, PMF.pure_bind]
        erw [evalFcomSimProg_bind, evalFcomSimProg_query_inr]
        simp only [ValComState.stepBackdoor, ValComState.applyDeliverCommit, PMF.pure_bind,
          ValComState.committed, evalFcomSimProg_pure, Machine.closeEval_pure, PMF.pure_map]
        simp only [corruptCommitterIdeal, hbase_x] at hsan_post
        rw [hsan_post]; exact ⟨mem_support_pure_snd rfl, rfl⟩
      | committed _ | opened _ =>
        rw [hrec_st]; simp only [h1, ↓reduceIte]; exact hRet
    · cases stR with
      | waiting | opened _ =>
        rw [hrec_st]; simp only [h1, ↓reduceIte]; exact hRet
      | committed c =>
        by_cases hver : dualModeVerify F (d κ) (crsOfExponents F (d κ) x s t) c o = true
        · have hcc : c = dualModeCommit F (d κ) (crsOfExponents F (d κ) x s t) o.bit o.rand :=
            beq_iff_eq.mp (Bool.and_eq_true_iff.mp hver).2
          have hlen := hcc ▸ length_dualModeCommit_le F (d κ) x s t o.bit o.rand
          have hext : dualModeExtract F (d κ) x.val (simInitCorrupt F (d κ) x s t).wDelta c =
              some o.bit := dualModeExtract_eq_some_of_verify F (d κ) x s t ht c o hver
          have hsan_o := sanitizeSimState_corruptCommitterIdeal F (d κ) x s t (.opened o.bit)
          rw [hcrs_st]
          simp only [h0, h1, ↓reduceIte, corruptCommitterIdeal, hlen, and_self,
            decide_true, hclamp, Bool.true_or, hver, hext, beq_self_eq_true, Bool.and_self,
            Option.getD_some]
          erw [evalFcomSimProg_bind, evalFcomSimProg_query_inl_of_mem h0]
          simp only [ValComState.stepInput, ValComState.applyOpen, ↓reduceIte, PMF.pure_bind,
            ValComState.committed]
          erw [evalFcomSimProg_bind, evalFcomSimProg_query_inr]
          simp only [ValComState.stepBackdoor, ValComState.applyDeliverOpen, Bool.and_self,
            ↓reduceIte, PMF.pure_bind, evalFcomSimProg_pure, Machine.closeEval_pure, PMF.pure_map]
          simp only [corruptCommitterIdeal] at hsan_o
          rw [hsan_o]; exact ⟨mem_support_pure_snd rfl, rfl⟩
        · have hvF := Bool.eq_false_iff.mpr hver
          rw [hrec_st, hcrs_st]
          simp only [h0, h1, hclamp, decide_true, Bool.true_or, Bool.true_and, hvF,
            Bool.false_eq_true, ↓reduceIte]
          cases decide (c.c₁.length ≤ elemLenBound F (d κ) ∧
              c.c₂.length ≤ elemLenBound F (d κ)) with
          | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hRet
          | true => simp only [hvF, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact hRet
    · rw [hcrs_st, hclamp]; by_cases hi : i ∈ C <;> (simp only [hi, ↓reduceIte]; exact hRet)
    · rw [hcrs_st, hclamp]; exact hRet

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
