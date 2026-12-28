/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.BitOTExecCut
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.ProtocolWord.PPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimWord.PPT
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.LinearReplyComposition
import CslibFrontier.Tactic.RealizePPT

/-!
# Execution-Capped UC Emulation for `hComProtocol0Word`

`HCom.WordRealize` emulates `fHComWord 0 cap` by `hComProtocol0Word cap` in the dynamic-SID
`fotFixedLen (hComOTLen cap)` hybrid model into the uncapped targets `hComTarget` and
`hComRuntimeTarget`, which impose no `Computational.ExecCap` on the untruncated ideal execution
(#10521). This module restates both the `Computational.RuntimeBudget`-indexed concrete emulation and
the asymptotic emulation into the shared `Computational.Profile.execCut` target
`hComBitOTExecCutTarget` (publicly re-exported from `HCom.BitOTExecCut`) and its runtime-indexed
counterpart `hComExecCutRuntimeTarget`, and certifies uniform closed strict-PPT output laws
(`IsPPT encBool`) for both untruncated executions without requiring `SteadyAdversaryAdmissible`
(#1212, #10521).

## Where the caps come from

* **Ideal `ProtocolCap` and `ExecCap`.** Because `fHComWord sender cap` echoes queried slot indices
  and index lists (via `HComOutput.committed` and `HComOutput.openedLin`), it is not globally
  `Machine.IsReplyBounded`, and `Computational.Profile.tests_execCut_iff` on
  `hComBitOTExecCutTarget` retains both `Computational.AdversaryCap` and
  `Computational.ProtocolCap`. Reusing `protocolCap_fHComWord` and `execCap_fHComWord_of_cost`
  (publicly re-exported from `HCom.BitOTExecCut`, where every routed reply of
  `fHComWord sender cap` is bounded by `2 * |q| + 7` bits of its query word `q`) supplies
  ideal-side caps for every `sender : Fin 2` and every `cap : ℕ → ℕ`, with no computability or
  growth hypothesis on `cap`.
* **Steadiness-free composed ideal `ExecCap`.** `execCap_fHComWord_compSim_of_cost` pairs
  `Computational.adversaryCap_compSim_of_cost` with `protocolCap_fHComWord`,
  `AdversaryRequestCostBounded.compSim`, and `hasPolyRequestCost_absorbAdversary`, giving full
  `Computational.ExecCap` for `compSim S A` from strict PPT and `AdversaryRequestCostBounded` of
  `S` and `A` alone (no `SteadyAdversaryAdmissible`, no `Environment.IsPPT`, and no assumption on
  `cap`).
* **Simulator request cost.** In `hComSim0Word cap`, party queries and `fotFixedLen` subroutine
  queries issue zero calls to `hComIdealNetPort`, while outer queries are forwarded unchanged by
  `hComBitOTSimWord cap`. Pulling back `adversaryRequestCostBounded_hComBitOTSimWord` therefore
  yields `adversaryRequestCostBounded_hComSim0Word` for every `cap : ℕ → ℕ`.
* **Environment restriction and `AdversaryCap`.** Because a strict-PPT certificate bounds a reply
  only relative to the incoming request and stored state, an environment feeding replies back as
  requests can double their length per round. `hComExecCutSource` adds a polynomial-time computable
  unary-encoded bound on the environment's total `WordInterface.requestCost` over
  `WordInterface.exec hcomPartyPort control` (definitionally equal to `HasPolyRequestCost`, written
  out inline so `UC.PPT.Concrete` stays a private import). The predicate depends only on the
  environment and mentions neither the adversary, simulator, protocol, capacity schedule, nor
  corruption set.
* **Real `ExecCap` and closed output laws.** `execCap_hComProtocol0Word_of_cost` transports the
  environment's request-cost bound through any strict-PPT `AdversaryRequestCostBounded` adversary
  via `hasPolyRequestCost_absorbAdversary` and applies `Machine.IsPPTFamily.replyCapOn_of_cost` to
  `hComProtocol0Word_isPPT`. Both `isPPT_ideal_exec_hComWord_execCut` and
  `isPPT_real_exec_hComWord_execCut` require only `Adversary.IsPPT` and
  `AdversaryRequestCostBounded` on `A` (not `SteadyAdversaryAdmissible`): on the ideal side,
  rewriting along `exec_compSim` absorbs `A` into `Z` via
  `Environment.IsPPT.absorbAdversary_of_reachable` before calling `isPPT_exec_of_reachable` on
  `hComSim0Word cap`, so `compSim (hComSim0Word cap) A` itself need not be strict PPT.

The protocol `hComProtocol0Word cap`, simulator `hComSim0Word cap`, and pointwise distinguishing
advantage bound `(κ + 1) * 2⁻¹ ^ κ` (independent of `cap` and of the query count; exact `0`
whenever `0 ∉ C ∨ 1 ∈ C` via `eval_exec_hCom0_dummy_eq_of_not_corruptCommitter`,
`eval_exec_hComProtocol0Word_eq`, and `eval_exec_fHComWord_hComSim0Word_eq`) are unchanged from
`HCom.WordRealize`.

## Model boundary

Every result is an intermediate step toward #1212, neither `Computational.Realizes` nor
`Computational.BoundedEmulation`, in this library's two-party, single-session, static-corruption
(`C : Finset (Fin 2)`), pull-based, uniform strict-PPT word-port UC model, with no computational
hardness assumption. No equivalence with interactive Turing machine UC [Canetti2020] is claimed.

* **Hybrid functionality and outer channel (#1212).** String OT remains the local ideal
  `fotFixedLen (hComOTLen cap)` stored in a finite association list via `composeDynWord` (the
  bit-OT realization is `HCom.BitOTExecCut`). Messages between honest parties on `HCom.HComNetQ`
  are authenticated inline rather than factored over an explicit authenticated-channel
  functionality.
* **Adversaries (#5293).** `hComExecCutSource` and `hComExecCutRuntimeSource` retain
  `SteadyAdversaryAdmissible` from `hComSource` so `isPPT_compSim_hComSim0Word` proves target
  eligibility (`hComSource_eligible_dummy` applies definitionally to `dummyAdversary`). The
  standalone cap theorems and both closed strict-PPT output-law theorems drop
  `SteadyAdversaryAdmissible` and require at most `Adversary.IsPPT` and
  `AdversaryRequestCostBounded`.
* **Environments (#10521).** The uniform polynomial-time unary `WordInterface.requestCost` bound
  holds over every sequence of oracle replies, not only reachable ones, excluding reply-feedback
  strict-PPT environments that `hComSource` admits.
* **Ideal endpoint.** Only the word-state `fHComWord 0 cap` is targeted, matching
  `hComBitOTExecCutTarget`; the abstract functionality `fHCom 0 cap` stores function-valued
  `HComState` and carries no `WordCodec` or `IdealFunctionality.IsPPT` certificate (its execution
  law agrees with `fHComWord 0 cap` via `eval_exec_fHComWord_eq`).
* **Capacity schedule.** `adversaryRequestCostBounded_hComSim0Word`, `protocolCap_fHComWord`,
  `execCap_fHComWord_of_cost`, and `execCap_fHComWord_compSim_of_cost` hold for an arbitrary
  `cap : ℕ → ℕ`. The real-side cap, concrete and asymptotic witnesses and emulation, and closed
  output-law theorems assume `ComputableInPolyTime cap encUnary encUnary` (which implies
  `PolynomiallyBounded cap`, matching the string width `cap κ + κ`; on
  `execCap_hComProtocol0Word_of_cost` computability is taken to invoke `hComProtocol0Word_isPPT`,
  matching `execCap_hComBitOTWordProtocol_of_cost`).
* **Static corruption, auxiliary input, and computability.** `C : Finset (Fin 2)` is static (not
  adaptive), and `Computational.Close` quantifies over uniform strict-PPT auxiliary-input samplers
  rather than non-uniform advice. `hComExecCutSource` and `hComExecCutRuntimeSource` are
  `noncomputable` (inheriting from `hComSource` and `hComRealNetPort`), while
  `hComExecCutRuntimeTarget`, `hComBitOTExecCutTarget`, `hComProtocol0Word`, and `hComSim0Word` are
  computable.

## Main definitions

All declarations below live in `Cslib.Crypto.Protocols.UC`:

* `hComExecCutSource`: `hComSource` restricted to environments with a polynomial-time computable
  unary `WordInterface.requestCost` bound (paired with `hComBitOTExecCutTarget` from
  `HCom.BitOTExecCut`).
* `hComExecCutRuntimeSource`, `hComExecCutRuntimeTarget`: `Computational.RuntimeBudget`-indexed
  forms of `hComExecCutSource` and `hComBitOTExecCutTarget` with reply-cap floor `0`.

## Main results

All declarations below live in `Cslib.Crypto.Protocols.UC`:

* `adversaryRequestCostBounded_hComSim0Word`: ideal-network request-cost bound for
  `hComSim0Word cap` for arbitrary `cap : ℕ → ℕ`.
* `execCap_fHComWord_compSim_of_cost`: steadiness-free ideal-side `Computational.ExecCap` for
  composed simulators `compSim S A` for arbitrary `sender : Fin 2` and `cap : ℕ → ℕ` (reusing
  `protocolCap_fHComWord` and `execCap_fHComWord_of_cost` from `HCom.BitOTExecCut`).
* `execCap_hComProtocol0Word_of_cost`: real-side `Computational.ExecCap` without
  `SteadyAdversaryAdmissible` or `Environment.IsPPT`.
* `hComWord_execCut_concreteWitness`, `hComWord_execCut_concreteEmulates`:
  `Computational.RuntimeBudget`-indexed concrete emulation into `hComExecCutRuntimeTarget` with the
  identity budget map and error `(κ + 1) * 2⁻¹ ^ κ`.
* `hComWord_execCut_dummy_witness`, `hComWord_execCut_admissible_witness`,
  `hComWord_emulatesOn_execCut_admissible`: asymptotic `Computational.Profile.execCut` witnesses
  and `Computational.EmulatesOn` into `hComBitOTExecCutTarget`.
* `isPPT_ideal_exec_hComWord_execCut`, `isPPT_real_exec_hComWord_execCut`: uniform closed
  strict-PPT output laws for the untruncated ideal and real executions without
  `SteadyAdversaryAdmissible`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC realization in the
  hybrid model, adapted here to this library's static-corruption pull-based word-port framework.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2:
  UC commitment interface, extended by the linear openings of `fHCom`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Execution-capped profiles -/

/-- Library definition (no cited definition): `hComSource control` restricted to environments whose
total `WordInterface.requestCost` on `WordInterface.exec hcomPartyPort control` is at most a
polynomial-time computable unary function of `(1^κ, z)`, whatever replies they receive (#10521,
#5293). It retains `SteadyAdversaryAdmissible` on adversaries (so `hComSource_eligible_dummy`
applies definitionally), and its `tester` is independent of the adversary, simulator, protocol,
capacity schedule, and corruption set. -/
@[expose] noncomputable def hComExecCutSource {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 HComInput HComOutput HComCompNetQ HComCompNetR Q R :=
  { hComSource control with
    tester := fun _ _ Z => ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
        ∀ κ z, OracleComp.IsCostBounded
          (WordInterface.exec hcomPartyPort control).requestCost (Z κ z) (B (κ, z)) }

/-- Library definition (no cited definition): `hComExecCutSource control` indexed by
`Computational.RuntimeBudget` with reply-cap floor `0` (#11047, #1212, #10521). -/
@[expose] noncomputable def hComExecCutRuntimeSource {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile 2 HComInput HComOutput HComCompNetQ HComCompNetR Q R
      Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime hcomPartyPort control (hComExecCutSource control)
    (fun _ => 0)

/-- Library definition (no cited definition): `hComBitOTExecCutTarget cap control` indexed by
`Computational.RuntimeBudget` with reply-cap floor `0` (#11047, #1212, #10521). -/
@[expose] def hComExecCutRuntimeTarget (cap : ℕ → ℕ) {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile 2 HComInput HComOutput HComBackdoor (Option HComOutput) Q R
      Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime hcomPartyPort control
    (hComBitOTExecCutTarget cap control) (fun _ => 0)

/-! ### 2. Simulator request-cost bound -/

/-- `hComSim0Word cap` satisfies `AdversaryRequestCostBounded` over `hComIdealNetPort` and
`hComRealNetPort` for every capacity schedule `cap : ℕ → ℕ`, with no computability or growth
assumption on `cap`. Party queries and `fotFixedLen` subroutine queries emit zero ideal-network
calls, and outer queries are pulled back from `adversaryRequestCostBounded_hComBitOTSimWord`. -/
theorem adversaryRequestCostBounded_hComSim0Word (cap : ℕ → ℕ) :
    AdversaryRequestCostBounded hComIdealNetPort hComRealNetPort (hComSim0Word cap) := by
  obtain ⟨budget, hbudget, hsends⟩ := adversaryRequestCostBounded_hComBitOTSimWord cap
  let norm (x : PPTParam 2 × List Bool) : PPTParam 2 × List Bool :=
    (x.1, hComRealNetPort.query (hComRealNetPort.queryDecoder.decode x.2))
  have hnorm : ComputableInPolyTime norm (encProd (encPPTParam 2) encBits)
      (encProd (encPPTParam 2) encBits) := by
    have _ := hComRealNetPort.queryDecoder.computableInPolyTime.encoding_comp
    realize_ppt [norm]
  refine ⟨fun p req => budget p (norm (p, req)).2, hbudget.comp hnorm.polyBounded_length,
    fun p req s => ?_⟩
  dsimp only [norm]
  generalize hComRealNetPort.queryDecoder.decode req = q
  rcases q with _ | nq | ⟨sid, rq⟩
  · exact .pure _ _
  · have h := hsends p (hComBitOTRoutedNetPort.query (.inr (.outer nq))) ([], s)
    rw [hComBitOTRoutedNetPort.queryDecoder.decode_enc] at h
    change OracleComp.IsCostBounded _ (Equiv.prodAssoc _ _ _ <$>
      (hComSim0Word cap p.secParam p.corrupted).runFrom
        (((dynHybridSimWord (stringOTSimWord (hComOTLen cap)) p.secParam p.corrupted).handle
          (.inr (.outer nq))).run []) s) _ at h
    dsimp only [dynHybridSimWord, dynHybridSimWordMachine] at h
    rw [StateT.run_lift, bind_pure_comp, Functor.map_map, Machine.runFrom_map,
      Machine.runFrom_query, Functor.map_map] at h
    exact (OracleComp.isCostBounded_map_iff _ _ _).mp h
  · dsimp only [hComSim0Word, StateT.run]
    split_ifs
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((ProbOracleComp.isCostBounded_sample _ _).mono (Nat.zero_le _))
    · exact .pure _ _

/-! ### 3. Ideal- and real-side execution caps -/

/-- Steadiness-free ideal-side execution cap for composed simulators (#10521, #5293): for every
strict-PPT `AdversaryRequestCostBounded` simulator `S` and adversary `A` (without requiring
`SteadyAdversaryAdmissible` or strict PPT of `compSim S A`), and every environment `Z` with a
polynomial-time computable unary `WordInterface.requestCost` bound (without requiring
`Environment.IsPPT`), `compSim S A` carries full `Computational.ExecCap` against
`(fHComWord sender cap).toProtocol`, for every `sender : Fin 2` and every `cap : ℕ → ℕ`. -/
theorem execCap_fHComWord_compSim_of_cost (sender : Fin 2) (cap : ℕ → ℕ)
    {NetQ NetR Q R : Type} {net : WordPort NetQ NetR} {control : WordPort Q R}
    {S : ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput) NetQ NetR}
    {A : Adversary 2 Q R NetQ NetR}
    (hS : S.IsPPT hComIdealNetPort net)
    (hScost : AdversaryRequestCostBounded hComIdealNetPort net S)
    (hA : A.IsPPT net control)
    (hAcost : AdversaryRequestCostBounded net control A)
    (C : Finset (Fin 2)) (Z : Environment 2 HComInput HComOutput Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomPartyPort control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap hcomPartyPort hcomBackPort control
      (fHComWord sender cap).toProtocol (compSim S A) C Z :=
  ⟨Computational.adversaryCap_compSim_of_cost hcomPartyPort net hComIdealNetPort control
      hS hA hAcost C Z hcost,
    protocolCap_fHComWord sender cap C Z
      (hasPolyRequestCost_absorbAdversary hcomPartyPort hComIdealNetPort control
        (hScost.compSim hAcost) C Z hcost)⟩

/-- For an `AdversaryRequestCostBounded` strict-PPT adversary `A` (without requiring
`SteadyAdversaryAdmissible`) and an environment `Z` with a polynomial-time computable unary
`WordInterface.requestCost` bound (without requiring `Environment.IsPPT`), the untruncated real
execution of `hComProtocol0Word cap` carries full `Computational.ExecCap` across every static
corruption set (#10521, #5293). The premise `hcap` supplies `hComProtocol0Word_isPPT`. -/
theorem execCap_hComProtocol0Word_of_cost {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 HComInput HComOutput HComCompNetQ HComCompNetR Q R}
    (hA : A.IsPPT hComRealNetPort control)
    (hAcost : AdversaryRequestCostBounded hComRealNetPort control A)
    (C : Finset (Fin 2)) (Z : Environment 2 HComInput HComOutput Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomPartyPort control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap hcomPartyPort hComCompNetPort control
      (hComProtocol0Word cap) A C Z :=
  ⟨(hA.liftAdversary (party := hcomPartyPort)).replyCapOn_of_cost C Z hcost,
    ((hComProtocol0Word_isPPT hcap).corruptRouter
      (WordPort.computable_partyIndex hcomIn)).replyCapOn_of_cost C _
      (hasPolyRequestCost_absorbAdversary hcomPartyPort hComRealNetPort control
        hAcost C Z hcost)⟩

/-! ### 4. Concrete and asymptotic emulation into the execution-capped target -/

/-- Intermediate step toward `#1212` (two-party, single-session, static-corruption, pull-based
word-port UC over ideal `fotFixedLen (hComOTLen cap)` with inline authenticated outer channels;
`SteadyAdversaryAdmissible` adversaries `#5293` and polynomial-time unary environment
`WordInterface.requestCost` bound `#10521`; neither `Computational.BoundedEmulation`,
`Computational.Realizes`, nor ITM UC [Canetti2020]): `Computational.RuntimeBudget`-indexed
`Computational.ConcreteWitness` pairing every `hComExecCutSource`-eligible adversary `A` with
`compSim (hComSim0Word cap) A` into `hComExecCutRuntimeTarget cap control`, with the identity
budget map and error `(κ + 1) * 2⁻¹ ^ κ`. -/
theorem hComWord_execCut_concreteWitness {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComInput HComOutput HComCompNetQ HComCompNetR Q R}
    (hA : (hComExecCutSource control).Eligible control A) :
    Computational.ConcreteWitness (hComExecCutRuntimeSource control)
      (hComExecCutRuntimeTarget cap control) (hComProtocol0Word cap)
      (fHComWord 0 cap).toProtocol A (compSim (hComSim0Word cap) A)
      (fun _ b => b) (fun κ _ => ((κ + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) where
  eligible := ⟨isPPT_compSim_hComSim0Word hcap hA.2, trivial⟩
  carry _ _ C Z _ h :=
    ⟨execCap_fHComWord_compSim_of_cost 0 cap (hComSim0Word_isPPT hcap)
      (adversaryRequestCostBounded_hComSim0Word cap) hA.1 hA.2.requestCostBounded C Z h.1, h.2⟩
  bound κ b C Z draw h :=
    (hComWord_concreteWitness hcap control hA).bound κ b C Z draw ⟨trivial, h.2⟩

/-- Intermediate step toward `#1212` (same model boundary as `hComWord_execCut_concreteWitness`:
ideal `fotFixedLen (hComOTLen cap)`, inline authenticated outer channels, static corruption,
`SteadyAdversaryAdmissible` `#5293`, polynomial-time unary environment `WordInterface.requestCost`
bound `#10521`; neither `Computational.BoundedEmulation`, `Computational.Realizes`, nor ITM UC
[Canetti2020]): `Computational.ConcreteEmulates` of `(fHComWord 0 cap).toProtocol` by
`hComProtocol0Word cap` into `hComExecCutRuntimeTarget cap control` over any control port, with the
identity budget map and error `(κ + 1) * 2⁻¹ ^ κ`. -/
theorem hComWord_execCut_concreteEmulates {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates (hComExecCutRuntimeSource control)
      (hComExecCutRuntimeTarget cap control) (hComProtocol0Word cap)
      (fHComWord 0 cap).toProtocol
      (fun _ b => b) (fun κ _ => ((κ + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) :=
  fun _ hA => ⟨_, hComWord_execCut_concreteWitness hcap control hA⟩

/-- Intermediate step toward `#1212` (two-party, single-session, static-corruption, pull-based
word-port UC over ideal `fotFixedLen (hComOTLen cap)` with inline authenticated outer channels and
polynomial-time unary environment `WordInterface.requestCost` bound `#10521`; neither
`Computational.BoundedEmulation`, `Computational.Realizes`, nor ITM UC [Canetti2020]):
`hComSim0Word cap` simulates `dummyAdversary` against `hComProtocol0Word cap` and carries full
`Computational.ExecCap` into `hComBitOTExecCutTarget cap hComRealNetPort`. -/
theorem hComWord_execCut_dummy_witness {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    Computational.Witness hcomPartyPort hComRealNetPort
      (hComExecCutSource hComRealNetPort) (hComBitOTExecCutTarget cap hComRealNetPort)
      (hComProtocol0Word cap) (fHComWord 0 cap).toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 HComInput HComCompNetQ)
        (RoutedNetR HComOutput HComCompNetR))
      (hComSim0Word cap) where
  eligible := ⟨hComSim0Word_isPPT hcap, trivial⟩
  carry C Z hZ := ⟨hZ.1, execCap_fHComWord_of_cost 0 cap (hComSim0Word_isPPT hcap)
    (adversaryRequestCostBounded_hComSim0Word cap) C Z hZ.2⟩
  close C Z hZ := (hComWordDummyWitness hcap).close C Z ⟨hZ.1, trivial⟩

/-- Intermediate step toward `#1212` (same model boundary as `hComWord_execCut_dummy_witness`, plus
`SteadyAdversaryAdmissible` adversaries `#5293` and polynomial-time unary environment
`WordInterface.requestCost` bound `#10521`; neither `Computational.BoundedEmulation`,
`Computational.Realizes`, nor ITM UC [Canetti2020]): `compSim (hComSim0Word cap) A` simulates every
`hComExecCutSource`-eligible adversary `A` for every static `C : Finset (Fin 2)` and carries full
`Computational.ExecCap` into `hComBitOTExecCutTarget cap control`. -/
theorem hComWord_execCut_admissible_witness {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComInput HComOutput HComCompNetQ HComCompNetR Q R}
    (hA : (hComExecCutSource control).Eligible control A) :
    Computational.Witness hcomPartyPort control
      (hComExecCutSource control) (hComBitOTExecCutTarget cap control)
      (hComProtocol0Word cap) (fHComWord 0 cap).toProtocol
      A (compSim (hComSim0Word cap) A) where
  eligible := ⟨isPPT_compSim_hComSim0Word hcap hA.2, trivial⟩
  carry C Z hZ := ⟨hZ.1, execCap_fHComWord_compSim_of_cost 0 cap (hComSim0Word_isPPT hcap)
    (adversaryRequestCostBounded_hComSim0Word cap) hA.1 hA.2.requestCostBounded C Z hZ.2⟩
  close C Z hZ := (hComWordWitness hcap control hA).close C Z ⟨hZ.1, trivial⟩

/-- Intermediate step toward `#1212` (two-party, single-session, static-corruption, pull-based
word-port UC over ideal `fotFixedLen (hComOTLen cap)` with inline authenticated outer channels,
`SteadyAdversaryAdmissible` adversaries `#5293`, and polynomial-time unary environment
`WordInterface.requestCost` bound `#10521`; neither `Computational.BoundedEmulation`,
`Computational.Realizes`, nor ITM UC [Canetti2020]): uniform strict-PPT emulation of
`(fHComWord 0 cap).toProtocol` by `hComProtocol0Word cap` into `hComBitOTExecCutTarget cap control`,
for every static corruption set `C : Finset (Fin 2)` and every control port, with no computational
hardness assumption. -/
theorem hComWord_emulatesOn_execCut_admissible {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn hcomPartyPort control
      (hComExecCutSource control) (hComBitOTExecCutTarget cap control)
      (hComProtocol0Word cap) (fHComWord 0 cap).toProtocol :=
  fun _ hA => ⟨_, hComWord_execCut_admissible_witness hcap control hA⟩

/-! ### 5. Strict-PPT output laws of the untruncated executions -/

/-- For every strict-PPT `AdversaryRequestCostBounded` adversary `A` (without requiring
`SteadyAdversaryAdmissible`) and every strict-PPT environment `Z` with a polynomial-time computable
unary `WordInterface.requestCost` bound, one uniform closed strict-PPT machine in `(1^κ, z)`
realizes the output law of the untruncated ideal execution of `(fHComWord 0 cap).toProtocol` with
`compSim (hComSim0Word cap) A` across every static corruption set (#1212, #10521, #5293; not ITM UC
[Canetti2020]). Absorbs `A` into `Z` along `exec_compSim` so `compSim (hComSim0Word cap) A` itself
need not be strict PPT. -/
theorem isPPT_ideal_exec_hComWord_execCut {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComInput HComOutput HComCompNetQ HComCompNetR Q R}
    (hA : A.IsPPT hComRealNetPort control)
    (hAcost : AdversaryRequestCostBounded hComRealNetPort control A)
    (C : Finset (Fin 2)) {Z : Environment 2 HComInput HComOutput Q R}
    (hZ : Z.IsPPT hcomPartyPort control)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomPartyPort control).requestCost (Z κ z) (B (κ, z))) :
    IsPPT encBool fun κ z =>
      exec (fHComWord 0 cap).toProtocol (compSim (hComSim0Word cap) A) C Z κ z := by
  have hS := hComSim0Word_isPPT hcap
  have hcaps := execCap_fHComWord_of_cost 0 cap hS
    (adversaryRequestCostBounded_hComSim0Word cap) C (absorbAdversary C A Z)
    (hasPolyRequestCost_absorbAdversary hcomPartyPort hComRealNetPort control hAcost C Z hcost)
  simp only [exec_compSim]
  exact isPPT_exec_of_reachable (WordPort.computable_partyIndex hcomIn)
    (fHComWord_isPPT 0 (ComputableInPolyTime.unary_to_binary.comp hcap)).toProtocol hS
    (hZ.absorbAdversary_of_reachable hA C
      ((hA.liftAdversary (party := hcomPartyPort)).replyCapOn_of_cost C Z hcost))
    C hcaps.1 hcaps.2

/-- For every strict-PPT `AdversaryRequestCostBounded` adversary `A` (without requiring
`SteadyAdversaryAdmissible`) and every strict-PPT environment `Z` with a polynomial-time computable
unary `WordInterface.requestCost` bound, one uniform closed strict-PPT machine in `(1^κ, z)`
realizes the output law of the untruncated real execution of `hComProtocol0Word cap` with `A`
across every static corruption set (#1212, #10521, #5293; not ITM UC [Canetti2020]). -/
theorem isPPT_real_exec_hComWord_execCut {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComInput HComOutput HComCompNetQ HComCompNetR Q R}
    (hA : A.IsPPT hComRealNetPort control)
    (hAcost : AdversaryRequestCostBounded hComRealNetPort control A)
    (C : Finset (Fin 2)) {Z : Environment 2 HComInput HComOutput Q R}
    (hZ : Z.IsPPT hcomPartyPort control)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec hcomPartyPort control).requestCost (Z κ z) (B (κ, z))) :
    IsPPT encBool fun κ z => exec (hComProtocol0Word cap) A C Z κ z :=
  have hcaps := execCap_hComProtocol0Word_of_cost hcap hA hAcost C Z hcost
  isPPT_exec_of_reachable (WordPort.computable_partyIndex hcomIn)
    (hComProtocol0Word_isPPT hcap) hA hZ C hcaps.1 hcaps.2

end Cslib.Crypto.Protocols.UC

end
