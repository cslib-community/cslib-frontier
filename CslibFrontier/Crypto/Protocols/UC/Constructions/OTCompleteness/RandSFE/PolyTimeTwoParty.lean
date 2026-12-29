/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.PolyTime
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.TwoParty
import CslibFrontier.Crypto.Protocols.UC.PPT.RepliesFitPost
import CslibFrontier.Crypto.Protocols.UC.PPT.RequestCostCalls
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Tactic.RealizePPT

/-!
# Two-Party Randomized Polynomial-Time SFE over Malicious GMW Hybrids

Original library step toward `#1212` and `#5285` (supporting `#5293`, `#10521`, and `#11047`).
Lifts all three two-party randomized circuit-family SFE endpoints in `RandSFE.TwoParty` directly to
the circuit-free ideal functionality `fsfeRandPolyTime 2 wIn wRand wOut F` by compiling `F` once
with `exists_circuitFamily_eval_exec_eq_fsfeRandPolyTime` and transporting execution output laws and
`Computational.Profile.execCut` caps via `eval_exec_fsfeRandCircuitFamily_eq_fsfeRandPolyTime` and
`witness_fsfeRandCircuitFamily_fsfeRandPolyTime`:

* `randSFE2ProtocolOfBitOT`, whose only ideal subroutine is local bit OT `fot Bool`;
* `randSFE2ProtocolOfHCom2`, over ideal homomorphic commitments `fHCom2Word` and string OT
  `fMulOTWord`;
* `randSFE2ProtocolOfHComAnd`, over ideal committed AND `fHComAndWord` and string OT `fMulOTWord`,
  with exact execution equality whenever both parties share corruption status (`∅` or `{0, 1}`).

Also supplies `witness_fsfeRandPolyTime_fsfePolyTime`, transporting `Computational.Profile.execCut`
from `fsfeRandPolyTime` to deterministic `fsfePolyTime` whenever `wRand κ = 0` for all `κ` (for any
fixed `n ≥ 1`, keeping the simulator unchanged).

## Model boundary

Every result is an intermediate step toward `#1212` (supporting `#5285`, `#5293`, `#10521`, and
`#11047`), with no computational hardness assumptions; neither `Computational.Realizes` nor
`Computational.BoundedEmulation` nor equivalence with interactive Turing machine UC [Canetti2020] is
claimed. The circuit family `C` is chosen from `F` and the widths alone, before the control port,
adversary, corruption set, environment, and auxiliary-input sampler.

* **Synchronous barriers and hybrids (`#1212`).** Theorems carrying `_of_syncBarrier` inherit from
  `RandSFE.TwoParty` the monolithic `AGMWNetQ.finalizeWire` activation, `AGMWNetQ.abort` gated on
  `Cset.Nonempty`, inline authenticated point-to-point channels, and adversary-supplied challenge
  bit lists, over local `fot Bool` (bit-OT endpoint), `(fHCom2Word, fMulOTWord)`
  (homomorphic-commitment endpoint), or `(fHComAndWord, fMulOTWord)` (committed-AND endpoint).
* **Uniform-tape one-shot functions, fixed party count (`#1212`, `#5285`).** `F` is a deterministic
  polynomial-time function of `(1^κ, x₀ ‖ x₁ ‖ r)` for a single uniform tape `r` of polynomial
  length `wRand κ`; reactive functionalities and non-dyadic distributions are not treated.
  Corruption is static for fixed `n = 2` (general `n ≥ 1` for
  `witness_fsfeRandPolyTime_fsfePolyTime`) in a single session over pull-based binary word ports.
* **Adversaries, environments, and targets (`#5293`, `#10521`, `#11047`).** Emulation and concrete
  witnesses require strict-PPT `SteadyAdversaryAdmissible` adversaries (at `Finset.univ`, each
  simulator runs the real protocol locally). Pointwise advantage and exact-equality statements hold
  for arbitrary (possibly unbounded) adversaries and environments; closed untruncated strict-PPT
  output laws drop steadiness and require only strict PPT and `AdversaryRequestCostBounded`.
  `Computational.Profile.execCut` profiles require `HasPolyRequestCost` of the environment;
  `Computational.ConcreteProfile.ofRuntime` bounds only the environment and sampler with reply-cap
  floor `0`, and `Computational.Close` quantifies over uniform strict-PPT samplers.
* **Computability.** `fsfeRandPolyTime`, `fsfePolyTime`, `randSFE2ProtocolOfHCom2`,
  `randSFE2SimOfHCom2`, `randSFE2ProtocolOfHComAnd`, and `randSFE2SimOfHComAnd` are computable; the
  bit-OT protocol and simulator, network ports, error schedules, and profiles inherit
  `noncomputable` from `RandSFE.TwoParty` and `ℝ≥0`.

## Main results

* `Cslib.Crypto.Protocols.UC.witness_fsfeRandPolyTime_fsfePolyTime`: simulator-preserving
  execution-cut transport to deterministic `fsfePolyTime` whenever `∀ κ, wRand κ = 0`.
* `Cslib.Crypto.Protocols.UC.exists_randSFE2OfBitOT_emulatesOn_fsfeRandPolyTime_of_syncBarrier`:
  two-party randomized polynomial-time SFE over local ideal bit OT `fot Bool`.
* `Cslib.Crypto.Protocols.UC.exists_randSFE2OfHCom2_emulatesOn_fsfeRandPolyTime_of_syncBarrier`:
  two-party randomized polynomial-time SFE over ideal `fHCom2Word` and `fMulOTWord`.
* `Cslib.Crypto.Protocols.UC.exists_randSFE2OfHComAnd_emulatesOn_fsfeRandPolyTime_of_syncBarrier`:
  two-party randomized polynomial-time SFE over ideal `fHComAndWord` and `fMulOTWord`, with exact
  error `0` when both parties share corruption status.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: context for the
  UC execution, composition, and emulation model.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.3.1 (Proposition 7.3.4, pp. 639–640) and Section 7.5.2.4 (Eq. 7.48, p. 707): coin
  shares reducing randomized to deterministic functionalities.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Shared transport helpers -/

section TransportHelpers

variable {n : ℕ} [NeZero n] {wIn wRand wOut : ℕ → ℕ}
  {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)}
  {F : ℕ × List Bool → List Bool} {NQ NR AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}

private theorem execCap_of_eval_exec_eq
    {π₁ π₂ : Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n)}
    {S : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR} {Cset : Finset (Fin n)}
    {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (heq : ∀ (κ : ℕ) p,
      (exec π₁ (dummyAdversary n _ _) Cset (fun _ _ => p) κ []).eval =
        (exec π₂ (dummyAdversary n _ _) Cset (fun _ _ => p) κ []).eval)
    (h : Computational.ExecCap (sfeFamilyPartyPort n) (sfeBackPort n) ctl π₁ S Cset Z) :
    Computational.ExecCap (sfeFamilyPartyPort n) (sfeBackPort n) ctl π₂ S Cset Z := by
  obtain ⟨hA, cap, hcap, hfit⟩ := h
  refine ⟨hA, cap, hcap, fun e σ oracle t s hs => ?_⟩
  apply RepliesFitOn.of_eval_run_eq
    (M₂ := corruptRouter Cset (π₁ e.secParam Cset)) _ hs (hfit e σ oracle t)
  intro p
  simpa only [exec_dummyAdversary] using (heq e.secParam p).symm

private theorem execCut_tests_fsfeRandPolyTime
    (hC : ∀ κ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {S : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR}
    (hS : S.IsPPT (sfeFamilyIdealNetPort n) ctl) {Cset : Finset (Fin n)}
    {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : (randSFEExecCutTarget n wIn wRand wOut C ctl).Tests (sfeFamilyPartyPort n) ctl S Cset Z) :
    (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl
      (fsfeRandPolyTime n wIn wRand wOut F).toProtocol).Tests
        (sfeFamilyPartyPort n) ctl S Cset Z :=
  (witness_fsfeRandCircuitFamily_fsfeRandPolyTime hC ⟨hS, trivial⟩).carry Cset Z hZ

omit [NeZero n] in
private theorem concreteWitness_fsfeRandPolyTime
    (hC : ∀ κ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {Res₁ Res₂ : Type*}
    {p : Computational.ConcreteProfile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      NQ NR AdvQ AdvR Res₁}
    {t : Computational.ConcreteProfile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR Res₂}
    {π : Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool)) NQ NR}
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool)) NQ NR AdvQ AdvR}
    {S : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR}
    {Φ : ℕ → Res₁ → Res₂} {ε : ℕ → Res₁ → ℝ≥0}
    (w : Computational.ConcreteWitness p t π
      (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol A S Φ ε) :
    Computational.ConcreteWitness p t π
      (fsfeRandPolyTime n wIn wRand wOut F).toProtocol A S Φ ε :=
  ⟨w.eligible, w.carry, fun κ r Cset Z draw h => by
    simpa only [Computational.sampled, eval_exec_fsfeRandCircuitFamily_eq_fsfeRandPolyTime κ (hC κ)]
      using w.bound κ r Cset Z draw h⟩

private theorem ofRuntime_execCut_concreteWitness_fsfeRandPolyTime
    (hC : ∀ κ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {src : Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool)) NQ NR AdvQ AdvR}
    {π : Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool)) NQ NR}
    {A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool)) NQ NR AdvQ AdvR}
    {S : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR}
    {ε : ℕ → Computational.RuntimeBudget → ℝ≥0}
    (w : Computational.ConcreteWitness
      (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort n) ctl src (fun _ => 0))
      (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort n) ctl
        (randSFEExecCutTarget n wIn wRand wOut C ctl) (fun _ => 0))
      π (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol A S (fun _ b => b) ε) :
    Computational.ConcreteWitness
      (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort n) ctl src (fun _ => 0))
      (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort n) ctl
        (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl
          (fsfeRandPolyTime n wIn wRand wOut F).toProtocol) (fun _ => 0))
      π (fsfeRandPolyTime n wIn wRand wOut F).toProtocol A S (fun _ b => b) ε where
  eligible := w.eligible
  carry κ b Cset Z draw h :=
    let hc := w.carry κ b Cset Z draw h
    ⟨execCap_of_eval_exec_eq (fun κ' p =>
      eval_exec_fsfeRandCircuitFamily_eq_fsfeRandPolyTime κ' (hC κ')
        (dummyAdversary n _ _) Cset (fun _ _ => p) []) hc.1, hc.2⟩
  bound κ b Cset Z draw h := by
    simpa only [Computational.sampled, eval_exec_fsfeRandCircuitFamily_eq_fsfeRandPolyTime κ (hC κ)]
      using w.bound κ b Cset Z draw h

private theorem witness_dummy_fsfeRandPolyTime
    (hC : ∀ κ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    (hwOut : PolynomiallyBounded wOut)
    {net : WordPort (RoutedNetQ n (SFEInput (List Bool)) NQ)
      (RoutedNetR (SFEOutput (List Bool)) NR)}
    {src : Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool)) NQ NR
      (RoutedNetQ n (SFEInput (List Bool)) NQ) (RoutedNetR (SFEOutput (List Bool)) NR)}
    {π : Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool)) NQ NR}
    {D : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n)
      (RoutedNetQ n (SFEInput (List Bool)) NQ) (RoutedNetR (SFEOutput (List Bool)) NR)}
    (hD : D.IsPPT (sfeFamilyIdealNetPort n) net)
    (hsrc : ∀ Cset Z, src.Tests (sfeFamilyPartyPort n) net (dummyAdversary n _ _) Cset Z →
      HasPolyRequestCost (sfeFamilyPartyPort n) net Z)
    (hclose : ∀ Cset Z, src.Tests (sfeFamilyPartyPort n) net (dummyAdversary n _ _) Cset Z →
      Computational.Close (exec π (dummyAdversary n _ _) Cset Z)
        (exec (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
          (compSim D (dummyAdversary n _ _)) Cset Z)) :
    Computational.Witness (sfeFamilyPartyPort n) net src
      (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) net
        (fsfeRandPolyTime n wIn wRand wOut F).toProtocol)
      π (fsfeRandPolyTime n wIn wRand wOut F).toProtocol (dummyAdversary n _ _) D where
  eligible := ⟨hD, trivial⟩
  carry Cset Z hZ :=
    let hcost := hsrc Cset Z hZ
    execCut_tests_fsfeRandPolyTime hC hD
      ⟨hZ.1, execCap_fsfeRandCircuitFamily_of_cost C hwOut hD Cset hcost⟩
  close Cset Z hZ := (hclose Cset Z hZ).trans (Computational.Close.of_eval_eq fun κ z => by
    rw [eval_exec_fsfeRandCircuitFamily_eq_fsfeRandPolyTime κ (hC κ),
      exec_compSim, absorbAdversary_dummy])

end TransportHelpers

/-! ### Deterministic specialization (`wRand = 0`) -/

/-- Exact simulator-preserving `Computational.Witness` from `Computational.Profile.execCut` of
`fsfeRandPolyTime` to `Computational.Profile.execCut` of deterministic `fsfePolyTime` whenever
`wRand κ = 0` for all `κ`. Holds for every fixed `n ≥ 1`, with no computability or width-bound
premise beyond `S.IsPPT`. -/
theorem witness_fsfeRandPolyTime_fsfePolyTime {n : ℕ} [NeZero n]
    {wIn wRand wOut : ℕ → ℕ} {F : ℕ × List Bool → List Bool} (hwRand : ∀ κ, wRand κ = 0)
    {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {S : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR}
    (hS : S.IsPPT (sfeFamilyIdealNetPort n) ctl) :
    Computational.Witness (sfeFamilyPartyPort n) ctl
      (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl
        (fsfeRandPolyTime n wIn wRand wOut F).toProtocol)
      (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl
        (fsfePolyTime n wIn wOut F).toProtocol)
      (fsfeRandPolyTime n wIn wRand wOut F).toProtocol
      (fsfePolyTime n wIn wOut F).toProtocol S S where
  eligible := ⟨hS, trivial⟩
  carry _ _ hZ := hZ.imp_right (execCap_of_eval_exec_eq fun κ _ =>
    eval_exec_fsfeRandPolyTime_eq_fsfePolyTime_of_wRand_eq_zero F (hwRand κ) _ _ _ _)
  close Cset Z _ := Computational.Close.of_eval_eq fun κ =>
    eval_exec_fsfeRandPolyTime_eq_fsfePolyTime_of_wRand_eq_zero F (hwRand κ) S Cset Z

/-! ### Two-party randomized polynomial-time SFE over malicious GMW hybrids -/

section TwoPartyProtocols

variable {wIn wRand wOut : ℕ → ℕ} {F : ℕ × List Bool → List Bool}

private theorem close_randSFE2OfBitOT_of_cost {AdvQ AdvR : Type}
    {wIn wRand wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    {F : ℕ × List Bool → List Bool} {ctl : WordPort AdvQ AdvR}
    (hcap : PolynomiallyBounded (gmwCircuitFamilyCap 2 (fun κ => wIn κ + wRand κ) wOut
      (xorRandCircuit 2 wIn wRand wOut C)))
    (hexec : ∀ {Q R : Type}
      (A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
        (SFEBackdoor 2) (SFEBackdoorReply 2) Q R) (Cset : Finset (Fin 2))
      (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R)
      (κ : ℕ) (z : List Bool),
      (exec (fsfeRandCircuitFamily 2 wIn wRand wOut C).toProtocol A Cset Z κ z).eval =
        (exec (fsfeRandPolyTime 2 wIn wRand wOut F).toProtocol A Cset Z κ z).eval)
    {A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      RandSFE2OfBitOTNetQ RandSFE2OfBitOTNetR AdvQ AdvR}
    (hcostA : AdversaryRequestCostBounded randSFE2OfBitOTRealNetPort ctl A)
    (Cset : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (hZ : HasPolyRequestCost (sfeFamilyPartyPort 2) ctl Z) :
    Computational.Close (exec (randSFE2ProtocolOfBitOT wIn wRand wOut C) A Cset Z)
      (exec (fsfeRandCircuitFamily 2 wIn wRand wOut C).toProtocol
        (compSim (randSFE2SimOfBitOT wIn wRand wOut C) A) Cset Z) ∧
    Computational.Close (exec (randSFE2ProtocolOfBitOT wIn wRand wOut C) A Cset Z)
      (exec (fsfeRandPolyTime 2 wIn wRand wOut F).toProtocol
        (compSim (randSFE2SimOfBitOT wIn wRand wOut C) A) Cset Z) := by
  have hc : Computational.Close (exec (randSFE2ProtocolOfBitOT wIn wRand wOut C) A Cset Z)
      (exec (fsfeRandCircuitFamily 2 wIn wRand wOut C).toProtocol
        (compSim (randSFE2SimOfBitOT wIn wRand wOut C) A) Cset Z) := fun draw hdraw => by
    obtain ⟨q, hq, hcalls⟩ := exists_polynomiallyBounded_calls_of_requestCost
      (hasPolyRequestCost_absorbAdversary (sfeFamilyPartyPort 2) randSFE2OfBitOTRealNetPort
        ctl hcostA Cset Z hZ) hdraw
    exact negligible_of_le (negligible_randSFE2OfBitOTErr C hcap hq) fun κ =>
      Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz =>
        advantage_randSFE2OfBitOT_compSim_le wIn wRand wOut C A Cset Z κ (q κ) z (hcalls κ z hz)
  exact ⟨hc, hc.trans (Computational.Close.of_eval_eq (hexec _ Cset Z))⟩

/-- **Intermediate two-party step toward `#1212` and `#5285` over local ideal bit OT** under the
module's model boundary (`_of_syncBarrier` stand-ins inherited from `RandSFE.TwoParty`; static
corruption, `n = 2`, one session, `SteadyAdversaryAdmissible` adversaries `#5293`,
`HasPolyRequestCost` environments `#10521`; neither `Computational.Realizes` nor
`Computational.BoundedEmulation` nor ITM UC [Canetti2020]).

For every polynomial-time `F` with unary-computable input, tape, and output widths there is a
uniform De Morgan circuit family `C` computing the padded bits of `F` such that
`randSFE2ProtocolOfBitOT wIn wRand wOut C`, whose only ideal subroutine is local `fot Bool`:

1. is uniform strict PPT with negligible error `randSFE2OfBitOTErr` at every polynomially bounded
   call schedule;
2. satisfies both the call-indexed and downward-closed call-independent pointwise advantage bounds
   against `fsfeRandPolyTime 2 wIn wRand wOut F` for arbitrary (possibly unbounded) adversaries and
   environments;
3. is simulated directly against `dummyAdversary` by `randSFE2SimOfBitOT wIn wRand wOut C` into
   `Computational.Profile.execCut` of `fsfeRandPolyTime 2 wIn wRand wOut F`;
4. emulates `fsfeRandPolyTime 2 wIn wRand wOut F` over every control port and static corruption set
   in both the uncapped and `Computational.Profile.execCut` profiles, with call-indexed
   `Computational.ConcreteWitness` bounds into both `maliciousGMWCircuitFamilyCallTarget` and the
   execution-cut call target; and
5. has uniform strict-PPT untruncated real and ideal output laws for every strict-PPT
   `AdversaryRequestCostBounded` adversary (no steadiness required) and strict-PPT
   `HasPolyRequestCost` environment. -/
theorem exists_randSFE2OfBitOT_emulatesOn_fsfeRandPolyTime_of_syncBarrier
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwRand : ComputableInPolyTime wRand encUnary encUnary)
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ),
      let π := randSFE2ProtocolOfBitOT wIn wRand wOut C
      let D := randSFE2SimOfBitOT wIn wRand wOut C
      let ideal := (fsfeRandPolyTime 2 wIn wRand wOut F).toProtocol
      let net := randSFE2OfBitOTRealNetPort
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j, (C κ).eval Boolean.interpretation x j =
        (F (κ, List.ofFn x)).getD j.val false) ∧
      π.IsPPT (sfeFamilyPartyPort 2) randSFE2OfBitOTNetPort ∧
      (∀ q, PolynomiallyBounded q →
        Negligible fun κ => randSFE2OfBitOTErr wIn wRand wOut C κ (q κ)) ∧
      (∀ {AdvQ AdvR : Type}
        (A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
          RandSFE2OfBitOTNetQ RandSFE2OfBitOTNetR AdvQ AdvR)
        (Cset : Finset (Fin 2))
        (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
        (κ q : ℕ) (z : List Bool),
        ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q →
        advantage π ideal A (compSim D A) Cset Z κ z ≤ randSFE2OfBitOTErr wIn wRand wOut C κ q) ∧
      (∀ {AdvQ AdvR : Type}
        (A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
          RandSFE2OfBitOTNetQ RandSFE2OfBitOTNetR AdvQ AdvR)
        {Cset : Finset (Fin 2)}, ((0 : Fin 2) ∈ Cset ∨ (1 : Fin 2) ∉ Cset) →
        ∀ (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
          (κ : ℕ) (z : List Bool),
          advantage π ideal A (compSim D A) Cset Z κ z ≤
            authGMW2OfBitOTErr (gmwCircuitFamilyCap 2 (fun κ => wIn κ + wRand κ) wOut
              (xorRandCircuit 2 wIn wRand wOut C)) κ) ∧
      Computational.Witness (sfeFamilyPartyPort 2) net
        (randSFE2OfBitOTExecCutSource net)
        (Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) net ideal)
        π ideal (dummyAdversary 2 _ _) D ∧
      ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR),
        let src := randSFE2OfBitOTExecCutSource ctl
        let tgt := Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) ctl ideal
        let tgtCall : Computational.ConcreteProfile 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
            (SFEBackdoor 2) (SFEBackdoorReply 2) AdvQ AdvR ℕ :=
          { adversary := tgt.Eligible ctl
            tester := fun _ _ S Cset Z _ => tgt.Tests (sfeFamilyPartyPort 2) ctl S Cset Z }
        Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl
          (randSFE2OfBitOTSource ctl) (maliciousGMWCircuitFamilyTarget 2 AdvQ AdvR) π ideal ∧
        Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl src tgt π ideal ∧
        (∀ A, src.Eligible ctl A →
          Computational.Witness (sfeFamilyPartyPort 2) ctl src tgt π ideal A (compSim D A) ∧
          Computational.ConcreteWitness (randSFE2OfBitOTCallSource ctl)
            (maliciousGMWCircuitFamilyCallTarget 2 ctl)
            π ideal A (compSim D A) (fun _ q => q) (randSFE2OfBitOTErr wIn wRand wOut C) ∧
          Computational.ConcreteWitness (randSFE2OfBitOTExecCutCallSource ctl) tgtCall
            π ideal A (compSim D A) (fun _ q => q) (randSFE2OfBitOTErr wIn wRand wOut C)) ∧
        ∀ A, A.IsPPT net ctl → AdversaryRequestCostBounded net ctl A →
          ∀ Cset Z, Z.IsPPT (sfeFamilyPartyPort 2) ctl →
            HasPolyRequestCost (sfeFamilyPartyPort 2) ctl Z →
            IsPPT encBool (fun κ z => exec π A Cset Z κ z) ∧
            IsPPT encBool (fun κ z => exec ideal (compSim D A) Cset Z κ z) := by
  obtain ⟨C, hcode, hC, hexec⟩ :=
    exists_circuitFamily_eval_exec_eq_fsfeRandPolyTime 2 hwIn hwRand hwOut hF
  have hcap := polynomiallyBounded_randSFECap C hwIn hwRand hcode
  have hD := randSFE2SimOfBitOT_isPPT C hwIn hwRand hcode
  have hdA : (randSFE2OfBitOTExecCutSource randSFE2OfBitOTRealNetPort).Eligible
      randSFE2OfBitOTRealNetPort (dummyAdversary 2 _ _) :=
    ⟨Adversary.isPPT_dummyAdversary 2 _, steadyAdversaryAdmissible_dummy 2 _⟩
  refine ⟨C, hcode, hC, randSFE2ProtocolOfBitOT_isPPT C hwIn hwRand hcode,
    fun _ hq => negligible_randSFE2OfBitOTErr C hcap hq,
    fun A Cset Z κ q z hq => by
      rw [advantage, ← hexec _ Cset Z κ z]
      exact advantage_randSFE2OfBitOT_compSim_le wIn wRand wOut C A Cset Z κ q z hq,
    fun A _ hCset Z κ z => by
      rw [advantage, ← hexec _ _ Z κ z]
      exact advantage_randSFE2OfBitOT_compSim_le_of_exact wIn wRand wOut C A hCset Z κ z,
    witness_dummy_fsfeRandPolyTime hC hwOut.polynomiallyBounded hD (fun _ _ hZ => hZ.2)
      (fun Cset Z hZ => (close_randSFE2OfBitOT_of_cost C hcap hexec
        hdA.2.requestCostBounded Cset Z hZ.2).1),
    fun ctl => ?_⟩
  let src := randSFE2OfBitOTExecCutSource ctl
  let tgt := Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) ctl
    (fsfeRandPolyTime 2 wIn wRand wOut F).toProtocol
  let tgtCall : Computational.ConcreteProfile 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor 2) (SFEBackdoorReply 2) _ _ ℕ :=
    { adversary := tgt.Eligible ctl
      tester := fun _ _ S Cset Z _ => tgt.Tests (sfeFamilyPartyPort 2) ctl S Cset Z }
  have hcwP {A} (hA : src.Eligible ctl A) :
      Computational.ConcreteWitness (randSFE2OfBitOTExecCutCallSource ctl) tgtCall
        (randSFE2ProtocolOfBitOT wIn wRand wOut C)
        (fsfeRandPolyTime 2 wIn wRand wOut F).toProtocol
        A (compSim (randSFE2SimOfBitOT wIn wRand wOut C) A)
        (fun _ q => q) (randSFE2OfBitOTErr wIn wRand wOut C) :=
    let cw := randSFE2OfBitOT_execCut_concreteWitness_of_syncBarrier C hwIn hwRand hcode hA
    ⟨cw.eligible, fun κ q Cset Z draw h =>
      execCut_tests_fsfeRandPolyTime hC cw.eligible.1 (cw.carry κ q Cset Z draw h),
      fun κ q Cset Z draw h => by
        simpa only [Computational.sampled, hexec] using cw.bound κ q Cset Z draw h⟩
  have hwitP {A} (hA : src.Eligible ctl A) :
      Computational.Witness (sfeFamilyPartyPort 2) ctl src tgt
        (randSFE2ProtocolOfBitOT wIn wRand wOut C)
        (fsfeRandPolyTime 2 wIn wRand wOut F).toProtocol
        A (compSim (randSFE2SimOfBitOT wIn wRand wOut C) A) :=
    ⟨(hcwP hA).eligible, fun Cset _ hZ => execCut_tests_fsfeRandPolyTime hC (hcwP hA).eligible.1
      ⟨hZ.1, execCap_fsfeRandCircuitFamily_of_cost C hwOut.polynomiallyBounded
        (hcwP hA).eligible.1 Cset hZ.2⟩,
      fun Cset Z hZ => (close_randSFE2OfBitOT_of_cost C hcap hexec
        hA.2.requestCostBounded Cset Z hZ.2).2⟩
  refine ⟨(Computational.emulatesOn_congr_exec (fun _ _ _ _ _ => rfl) hexec).mp
      (randSFE2OfBitOT_emulatesOn_of_syncBarrier C hwIn hwRand hcode),
    fun _ hA => ⟨_, hwitP hA⟩,
    fun _ hA => ⟨hwitP hA,
      concreteWitness_fsfeRandPolyTime hC
        (randSFE2OfBitOT_concreteWitness_of_syncBarrier C hwIn hwRand hcode hA), hcwP hA⟩,
    fun A hA hcostA Cset Z hZ hcostZ =>
      ⟨isPPT_real_exec_randSFE2OfBitOT_of_cost C hwIn hwRand hcode hA hcostA Cset hZ hcostZ,
        (isPPT_ideal_exec_randSFE2OfBitOT_of_cost
          C hwIn hwRand hcode hA hcostA Cset hZ hcostZ).congr (hexec _ Cset Z)⟩⟩

/-- **Intermediate two-party step toward `#1212` and `#5285` over ideal `fHCom2Word` and
`fMulOTWord`** under the module's model boundary (`_of_syncBarrier` stand-ins inherited from
`RandSFE.TwoParty`; static corruption, `n = 2`, one session, `SteadyAdversaryAdmissible`
adversaries `#5293`, `HasPolyRequestCost` environments `#10521`, `ConcreteProfile.ofRuntime`
reply-cap floor `0` `#11047`; neither `Computational.Realizes` nor `Computational.BoundedEmulation`
nor ITM UC [Canetti2020]).

For every polynomial-time `F` with unary-computable input, tape, and output widths there is a
uniform De Morgan circuit family `C` computing the padded bits of `F` such that
`randSFE2ProtocolOfHCom2 wIn wRand wOut C`:

1. is uniform strict PPT with negligible call-independent error `randSFE2OfHCom2Err`;
2. satisfies the call-independent pointwise advantage bound against
   `fsfeRandPolyTime 2 wIn wRand wOut F` for arbitrary (possibly unbounded) adversaries and
   environments;
3. is simulated directly against `dummyAdversary` by `randSFE2SimOfHCom2 wIn wRand wOut C` into
   `Computational.Profile.execCut` of `fsfeRandPolyTime 2 wIn wRand wOut F`;
4. emulates `fsfeRandPolyTime 2 wIn wRand wOut F` over every control port and static corruption set
   in both the uncapped and `Computational.Profile.execCut` profiles, with `RuntimeBudget`-indexed
   `Computational.ConcreteWitness` bounds into both `maliciousGMWCircuitFamilyRuntimeTarget` and
   `Computational.ConcreteProfile.ofRuntime` of `Computational.Profile.execCut`; and
5. has uniform strict-PPT untruncated real and ideal output laws for every strict-PPT
   `AdversaryRequestCostBounded` adversary (no steadiness required) and strict-PPT
   `HasPolyRequestCost` environment. -/
theorem exists_randSFE2OfHCom2_emulatesOn_fsfeRandPolyTime_of_syncBarrier
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwRand : ComputableInPolyTime wRand encUnary encUnary)
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ),
      let π := randSFE2ProtocolOfHCom2 wIn wRand wOut C
      let D := randSFE2SimOfHCom2 wIn wRand wOut C
      let ideal := (fsfeRandPolyTime 2 wIn wRand wOut F).toProtocol
      let net := randSFE2OfHCom2RealNetPort
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j, (C κ).eval Boolean.interpretation x j =
        (F (κ, List.ofFn x)).getD j.val false) ∧
      π.IsPPT (sfeFamilyPartyPort 2) randSFE2OfHCom2NetPort ∧
      Negligible (randSFE2OfHCom2Err wIn wRand wOut C) ∧
      (∀ {AdvQ AdvR : Type}
        (A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
          RandSFE2OfHCom2NetQ RandSFE2OfHCom2NetR AdvQ AdvR)
        (Cset : Finset (Fin 2))
        (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
        (κ : ℕ) (z : List Bool),
        advantage π ideal A (compSim D A) Cset Z κ z ≤ randSFE2OfHCom2Err wIn wRand wOut C κ) ∧
      Computational.Witness (sfeFamilyPartyPort 2) net
        (randSFE2OfHCom2ExecCutSource net)
        (Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) net ideal)
        π ideal (dummyAdversary 2 _ _) D ∧
      ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR),
        let src := randSFE2OfHCom2ExecCutSource ctl
        let tgt := Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) ctl ideal
        Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl
          (randSFE2OfHCom2Source ctl) (maliciousGMWCircuitFamilyTarget 2 AdvQ AdvR) π ideal ∧
        Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl src tgt π ideal ∧
        (∀ A, (randSFE2OfHCom2Source ctl).Eligible ctl A →
          Computational.ConcreteWitness (randSFE2OfHCom2RuntimeSource ctl)
            (maliciousGMWCircuitFamilyRuntimeTarget 2 ctl)
            π ideal A (compSim D A) (fun _ b => b)
            (fun κ _ => randSFE2OfHCom2Err wIn wRand wOut C κ)) ∧
        (∀ A, src.Eligible ctl A →
          Computational.ConcreteWitness
            (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) ctl src (fun _ => 0))
            (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) ctl tgt (fun _ => 0))
            π ideal A (compSim D A) (fun _ b => b)
            (fun κ _ => randSFE2OfHCom2Err wIn wRand wOut C κ)) ∧
        ∀ A, A.IsPPT net ctl → AdversaryRequestCostBounded net ctl A →
          ∀ Cset Z, Z.IsPPT (sfeFamilyPartyPort 2) ctl →
            HasPolyRequestCost (sfeFamilyPartyPort 2) ctl Z →
            IsPPT encBool (fun κ z => exec π A Cset Z κ z) ∧
            IsPPT encBool (fun κ z => exec ideal (compSim D A) Cset Z κ z) := by
  obtain ⟨C, hcode, hC, hexec⟩ :=
    exists_circuitFamily_eval_exec_eq_fsfeRandPolyTime 2 hwIn hwRand hwOut hF
  have hcap := polynomiallyBounded_randSFECap C hwIn hwRand hcode
  have hD := randSFE2SimOfHCom2_isPPT C hwIn hwRand hcode
  refine ⟨C, hcode, hC, randSFE2ProtocolOfHCom2_isPPT C hwIn hwRand hcode,
    negligible_randSFE2OfHCom2Err C hcap,
    fun A Cset Z κ z => by
      rw [advantage, ← hexec _ Cset Z κ z]
      exact advantage_randSFE2OfHCom2_compSim_le wIn wRand wOut C A Cset Z κ z,
    witness_dummy_fsfeRandPolyTime hC hwOut.polynomiallyBounded hD (fun _ _ hZ => hZ.2)
      (fun Cset Z _ draw _ => negligible_of_le (negligible_randSFE2OfHCom2Err C hcap) fun κ =>
        Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
          advantage_randSFE2OfHCom2_compSim_le wIn wRand wOut C (dummyAdversary 2 _ _) Cset Z κ z),
    fun ctl => ?_⟩
  refine ⟨(Computational.emulatesOn_congr_exec (fun _ _ _ _ _ => rfl) hexec).mp
      (randSFE2OfHCom2_emulatesOn_of_syncBarrier C hwIn hwRand hcode),
    (randSFE2OfHCom2_emulatesOn_execCut_of_syncBarrier C hwIn hwRand hcode).trans
      (fun _ hS => ⟨_, witness_fsfeRandCircuitFamily_fsfeRandPolyTime hC hS⟩),
    fun A hA => concreteWitness_fsfeRandPolyTime hC
      (randSFE2OfHCom2_concreteWitness_of_syncBarrier C hwIn hwRand hcode hA),
    fun A hA => ofRuntime_execCut_concreteWitness_fsfeRandPolyTime hC
      (randSFE2OfHCom2_execCut_concreteWitness_of_syncBarrier C hwIn hwRand hcode hA),
    fun A hA hcostA Cset Z hZ hcostZ =>
      ⟨isPPT_real_exec_randSFE2OfHCom2_of_cost C hwIn hwRand hcode hA hcostA Cset hZ hcostZ,
        (isPPT_ideal_exec_randSFE2OfHCom2_of_cost
          C hwIn hwRand hcode hA hcostA Cset hZ hcostZ).congr (hexec _ Cset Z)⟩⟩

/-- **Intermediate two-party step toward `#1212` and `#5285` over ideal `fHComAndWord` and
`fMulOTWord`** under the module's model boundary (`_of_syncBarrier` stand-ins inherited from
`RandSFE.TwoParty`; static corruption, `n = 2`, one session, `SteadyAdversaryAdmissible`
adversaries `#5293`, `HasPolyRequestCost` environments `#10521`, `ConcreteProfile.ofRuntime`
reply-cap floor `0` `#11047`; neither `Computational.Realizes` nor `Computational.BoundedEmulation`
nor ITM UC [Canetti2020]).

Same guarantees as `exists_randSFE2OfHCom2_emulatesOn_fsfeRandPolyTime_of_syncBarrier` for
`randSFE2ProtocolOfHComAnd`, plus exact zero-error equality of output distributions whenever both
parties share corruption status (`∅` or `{0, 1}`) for arbitrary (possibly unbounded) adversaries and
environments. -/
theorem exists_randSFE2OfHComAnd_emulatesOn_fsfeRandPolyTime_of_syncBarrier
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwRand : ComputableInPolyTime wRand encUnary encUnary)
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ),
      let π := randSFE2ProtocolOfHComAnd wIn wRand wOut C
      let D := randSFE2SimOfHComAnd wIn wRand wOut C
      let ideal := (fsfeRandPolyTime 2 wIn wRand wOut F).toProtocol
      let net := randSFE2OfHComAndRealNetPort
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j, (C κ).eval Boolean.interpretation x j =
        (F (κ, List.ofFn x)).getD j.val false) ∧
      π.IsPPT (sfeFamilyPartyPort 2) randSFE2OfHComAndNetPort ∧
      Negligible (randSFE2OfHComAndErr wIn wRand wOut C) ∧
      (∀ {AdvQ AdvR : Type}
        (A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
          RandSFE2OfHComAndNetQ RandSFE2OfHComAndNetR AdvQ AdvR)
        {Cset : Finset (Fin 2)}, ((0 : Fin 2) ∈ Cset ↔ (1 : Fin 2) ∈ Cset) →
        ∀ (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
          (κ : ℕ) (z : List Bool),
          (exec π A Cset Z κ z).eval = (exec ideal (compSim D A) Cset Z κ z).eval) ∧
      (∀ {AdvQ AdvR : Type}
        (A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
          RandSFE2OfHComAndNetQ RandSFE2OfHComAndNetR AdvQ AdvR)
        (Cset : Finset (Fin 2))
        (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
        (κ : ℕ) (z : List Bool),
        advantage π ideal A (compSim D A) Cset Z κ z ≤ randSFE2OfHComAndErr wIn wRand wOut C κ) ∧
      Computational.Witness (sfeFamilyPartyPort 2) net
        (randSFE2OfHComAndExecCutSource net)
        (Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) net ideal)
        π ideal (dummyAdversary 2 _ _) D ∧
      ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR),
        let src := randSFE2OfHComAndExecCutSource ctl
        let tgt := Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) ctl ideal
        Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl
          (randSFE2OfHComAndSource ctl) (maliciousGMWCircuitFamilyTarget 2 AdvQ AdvR) π ideal ∧
        Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl src tgt π ideal ∧
        (∀ A, (randSFE2OfHComAndSource ctl).Eligible ctl A →
          Computational.ConcreteWitness (randSFE2OfHComAndRuntimeSource ctl)
            (maliciousGMWCircuitFamilyRuntimeTarget 2 ctl)
            π ideal A (compSim D A) (fun _ b => b)
            (fun κ _ => randSFE2OfHComAndErr wIn wRand wOut C κ)) ∧
        (∀ A, src.Eligible ctl A →
          Computational.ConcreteWitness
            (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) ctl src (fun _ => 0))
            (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort 2) ctl tgt (fun _ => 0))
            π ideal A (compSim D A) (fun _ b => b)
            (fun κ _ => randSFE2OfHComAndErr wIn wRand wOut C κ)) ∧
        ∀ A, A.IsPPT net ctl → AdversaryRequestCostBounded net ctl A →
          ∀ Cset Z, Z.IsPPT (sfeFamilyPartyPort 2) ctl →
            HasPolyRequestCost (sfeFamilyPartyPort 2) ctl Z →
            IsPPT encBool (fun κ z => exec π A Cset Z κ z) ∧
            IsPPT encBool (fun κ z => exec ideal (compSim D A) Cset Z κ z) := by
  obtain ⟨C, hcode, hC, hexec⟩ :=
    exists_circuitFamily_eval_exec_eq_fsfeRandPolyTime 2 hwIn hwRand hwOut hF
  have hcap := polynomiallyBounded_randSFECap C hwIn hwRand hcode
  have hD := randSFE2SimOfHComAnd_isPPT C hwIn hwRand hcode
  refine ⟨C, hcode, hC, randSFE2ProtocolOfHComAnd_isPPT C hwIn hwRand hcode,
    negligible_randSFE2OfHComAndErr C hcap,
    fun A _ hCset Z κ z =>
      (eval_exec_randSFE2OfHComAnd_compSim_eq wIn wRand wOut C A hCset Z κ z).trans
        (hexec _ _ Z κ z),
    fun A Cset Z κ z => by
      rw [advantage, ← hexec _ Cset Z κ z]
      exact advantage_randSFE2OfHComAnd_compSim_le wIn wRand wOut C A Cset Z κ z,
    witness_dummy_fsfeRandPolyTime hC hwOut.polynomiallyBounded hD (fun _ _ hZ => hZ.2)
      (fun Cset Z _ draw _ => negligible_of_le (negligible_randSFE2OfHComAndErr C hcap) fun κ =>
        Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
          advantage_randSFE2OfHComAnd_compSim_le wIn wRand wOut C (dummyAdversary 2 _ _)
            Cset Z κ z),
    fun ctl => ?_⟩
  refine ⟨(Computational.emulatesOn_congr_exec (fun _ _ _ _ _ => rfl) hexec).mp
      (randSFE2OfHComAnd_emulatesOn_of_syncBarrier C hwIn hwRand hcode),
    (randSFE2OfHComAnd_emulatesOn_execCut_of_syncBarrier C hwIn hwRand hcode).trans
      (fun _ hS => ⟨_, witness_fsfeRandCircuitFamily_fsfeRandPolyTime hC hS⟩),
    fun A hA => concreteWitness_fsfeRandPolyTime hC
      (randSFE2OfHComAnd_concreteWitness_of_syncBarrier C hwIn hwRand hcode hA),
    fun A hA => ofRuntime_execCut_concreteWitness_fsfeRandPolyTime hC
      (randSFE2OfHComAnd_execCut_concreteWitness_of_syncBarrier C hwIn hwRand hcode hA),
    fun A hA hcostA Cset Z hZ hcostZ =>
      ⟨isPPT_real_exec_randSFE2OfHComAnd_of_cost C hwIn hwRand hcode hA hcostA Cset hZ hcostZ,
        (isPPT_ideal_exec_randSFE2OfHComAnd_of_cost
          C hwIn hwRand hcode hA hcostA Cset hZ hcostZ).congr (hexec _ Cset Z)⟩⟩

end TwoPartyProtocols

/-! ### Inline witnesses -/

section Witnesses

private def randShareAnd2 (p : ℕ × List Bool) : List Bool :=
  let w := p.1 + 1
  let r := (p.2.drop (2 * w)).take w
  r ++ List.zipWith Bool.xor r (List.zipWith Bool.and (p.2.take w) ((p.2.drop w).take w))

private def detXor2 (p : ℕ × List Bool) : List Bool :=
  let w := p.1 + 1
  let out := List.zipWith Bool.xor (p.2.take w) ((p.2.drop w).take w)
  out ++ out

private def echoPort : WordPort (List Bool) (List Bool) where
  query := encBits
  queryDecoder := Decoder.bits
  reply := encBits
  replyDecoder := Decoder.bits

private def echoDoubleAdv (Q R : Type) : Adversary 2 (List Bool) (List Bool) Q R := fun _ _ =>
  { State := PUnit, init := pure PUnit.unit, handle := fun w _ => pure (w ++ w, PUnit.unit) }

private theorem echoDoubleAdv_eligible {Q R : Type} (net : WordPort Q R) :
    (echoDoubleAdv Q R).IsPPT net echoPort ∧
      SteadyAdversaryAdmissible net echoPort (echoDoubleAdv Q R) := by
  have hreq : ComputableInPolyTime (fun x : PPTParam 2 × (Unit × List Bool) × List Bool => x.2.1.2)
      (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits) encBits := by
    unfold encHandlerCall
    fun_prop
  have hcert : (echoDoubleAdv Q R).IsPPT net echoPort :=
    ⟨{ codec := fun _ _ => punitWordCodec
       init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
       handle := (((hreq.bitsAppend hreq).prod
         (ComputableInPolyTime.const ([] : List Bool))).isOraclePPTOn).congr
           fun _ _ _ _ => rfl
       normalize := ComputableInPolyTime.const []
       growth := fun _ _ => 0
       growth_poly := PolyBounded.const 0
       preserve := fun _ _ _ _ hx => by
         obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
         exact le_rfl }⟩
  obtain ⟨cert⟩ := hcert
  exact ⟨⟨cert⟩, cert.exists_steady_of_subsingleton fun _ _ => inferInstanceAs (Subsingleton PUnit),
    ⟨fun _ _ => 0, .const 0, fun _ _ _ => OracleComp.IsCostBounded.pure _ 0⟩⟩

private def echoFeedbackEnv : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
    (List Bool) (List Bool) := fun κ _ =>
  OracleComp.iterate (κ + 1) (fun w => ProbOracleComp.query
    (spec := execSpec 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) (List Bool) (List Bool))
    (.inr w)) [true] >>= fun _ => pure true

private theorem echoFeedbackEnv_isPPT :
    echoFeedbackEnv.IsPPT (sfeFamilyPartyPort 2) echoPort := by
  let iE := WordInterface.exec (sfeFamilyPartyPort 2) echoPort
  let step (e : EnvParam) (w : List Bool) : FunctionOracleComp iE.Channel (List Bool) :=
    List.take e.replyBound <$> ProbOracleComp.query
      (spec := fun _ : iE.Channel × List Bool => List Bool) (.inr (), w)
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hstep : IsOraclePPTOn (Operation := iE.Channel) (encProd encEnvParam encBits) encBits
      (fun p => step p.1 p.2) :=
    IsOraclePPTOn.query_take (Sum.inr () : iE.Channel) (.snd encEnvParam encBits)
      (hlim.comp (.fst encEnvParam encBits))
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth
    (count := fun e : EnvParam => e.secParam + 1) (by fun_prop) (.const [true]) hstep
    (by simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
      hlim.polyBounded_length)
    (fun _ _ _ hnext => by
      obtain ⟨u, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      exact (List.length_take_le _ u).trans (Nat.le_add_left _ _))
  refine (hloop.map (.const true)).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  rw [echoFeedbackEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]
  refine congrArg (fun p => p >>= fun _ => pure true) (congrArg
    (fun f => OracleComp.iterate (e.secParam + 1) f [true]) (funext fun _ => ?_))
  rw [← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate,
    ProbOracleComp.simulate_query]
  rfl

private theorem not_adversaryCap_echoFeedbackEnv {NQ NR : Type} {net : WordPort NQ NR}
    {S : Adversary 2 (List Bool) (List Bool) NQ NR} (Cset : Finset (Fin 2))
    (hS : ∀ κ w s, ((S κ Cset).handle w).run s = pure (w ++ w, s)) :
    ¬ Computational.AdversaryCap (sfeFamilyPartyPort 2) net echoPort S Cset echoFeedbackEnv := by
  rintro ⟨cap, hcap, hreach⟩
  have hp : ComputableInPolyTime (fun κ : ℕ => (⟨κ, 0, []⟩ : EnvParam)) encUnary encEnvParam := by
    have : ComputableInPolyTime (fun _ : ℕ => ([] : List Bool)) encUnary encBits := .const []
    fun_prop
  obtain ⟨c, d, hcd⟩ := (hcap.comp hp).polyBounded_length.exists_le
  obtain ⟨κ, hκR⟩ := Filter.eventually_atTop.mp
    (Cslib.ForMathlib.eventually_mul_add_one_pow_lt_pow (c : ℝ) d (by norm_num : (1 : ℝ) < 2))
  have hκ : c * (κ + 1) ^ d < 2 ^ κ := by exact_mod_cast hκR κ le_rfl
  have hle : cap ⟨κ, 0, []⟩ ≤ c * (κ + 1) ^ d := by
    simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using hcd κ
  obtain ⟨s₀, hs₀⟩ := (S κ Cset).init.eval.support_nonempty
  let M := liftAdversary (n := 2) (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
    (S κ Cset)
  have hstep : ∀ w s, (M.handle (.inr w)).run s = pure (w ++ w, s) := fun w s => by
    have hs := hS κ w s
    dsimp only [M, liftAdversary, Machine.liftRight, StateT.run] at hs ⊢
    rw [hs, Machine.liftRightProgram_pure]
  have hfit_le : ∀ k (_ : 0 < k) (w : List Bool) (s : M.State),
      RepliesFitOn M (WordInterface.exec (sfeFamilyPartyPort 2) net)
        (WordInterface.exec (sfeFamilyPartyPort 2) echoPort) 0 (cap ⟨κ, 0, []⟩)
        (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
        (OracleComp.iterate k (fun u => ProbOracleComp.query
          (spec := execSpec 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
            (List Bool) (List Bool)) (.inr u)) w >>= fun _ => pure true)
        s PUnit.unit → 2 ^ k * w.length ≤ cap ⟨κ, 0, []⟩ := by
    intro k hk w s hfit
    induction k generalizing w with
    | zero => omega
    | succ k ih =>
      rw [OracleComp.iterate_succ_bind, bind_assoc] at hfit
      generalize hp' : (ProbOracleComp.query _ >>= _) = prog at hfit
      cases hfit with
      | pure _ _ _ | coin _ => cases hp'
      | query fits next =>
        cases hp'
        have hmem : ((w ++ w, s), PUnit.unit) ∈ (ProbOracleComp.runWith
            (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
            (ProbOracleComp.lowerWith (WordInterface.exec (sfeFamilyPartyPort 2) net) 0
              ((M.handle (.inr w)).run s)) PUnit.unit).support :=
          (hstep w s).symm ▸ (PMF.mem_support_pure_iff _ _).mpr rfl
        rcases k.eq_zero_or_pos with rfl | hk
        · exact (show (w ++ w).length ≤ _ from fits _ hmem).trans_eq' (by simp [two_mul])
        · exact (ih hk (w ++ w) (next _ hmem)).trans_eq'
            (by rw [List.length_append, ← two_mul, ← mul_assoc, ← pow_succ])
  have h := hfit_le (κ + 1) κ.succ_pos [true] s₀
    (hreach ⟨κ, 0, []⟩ PUnit (fun _ => pure []) PUnit.unit s₀ hs₀)
  simp only [List.length_singleton, mul_one, pow_succ] at h
  omega

-- Positive witness: growing-width `randShareAnd2` (strict tape sensitivity) realized over all
-- three two-party hybrids into `Computational.Profile.execCut`, including `OfHComAnd` exact error
-- `0` at `∅` and `Finset.univ` and `dummyAdversary` realization on all `Cset : Finset (Fin 2)`.
private example :
    let w : ℕ → ℕ := fun κ => κ + 1
    let ideal := (fsfeRandPolyTime 2 w w w randShareAnd2).toProtocol
    polyTimeSFEEval 2 1 (fun u => randShareAnd2 (0, u ++ [false])) ![[true], [true]] ≠
      polyTimeSFEEval 2 1 (fun u => randShareAnd2 (0, u ++ [true])) ![[true], [true]] ∧
    (∃ C, (∀ q, PolynomiallyBounded q →
        Negligible fun κ => randSFE2OfBitOTErr w w w C κ (q κ)) ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 2) randSFE2OfBitOTRealNetPort
        (randSFE2OfBitOTExecCutSource randSFE2OfBitOTRealNetPort)
        (Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2)
          randSFE2OfBitOTRealNetPort ideal)
        (randSFE2ProtocolOfBitOT w w w C) ideal) ∧
    (∃ C, Negligible (randSFE2OfHCom2Err w w w C) ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 2) randSFE2OfHCom2RealNetPort
        (randSFE2OfHCom2ExecCutSource randSFE2OfHCom2RealNetPort)
        (Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2)
          randSFE2OfHCom2RealNetPort ideal)
        (randSFE2ProtocolOfHCom2 w w w C) ideal) ∧
    (∃ C, Negligible (randSFE2OfHComAndErr w w w C) ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 2) randSFE2OfHComAndRealNetPort
        (randSFE2OfHComAndExecCutSource randSFE2OfHComAndRealNetPort)
        (Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2)
          randSFE2OfHComAndRealNetPort ideal)
        (randSFE2ProtocolOfHComAnd w w w C) ideal ∧
      ∀ (Cset : Finset (Fin 2)), ((0 : Fin 2) ∈ Cset ↔ (1 : Fin 2) ∈ Cset) →
        ∀ (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) _ _)
          (κ : ℕ) (z : List Bool),
          (exec (randSFE2ProtocolOfHComAnd w w w C) (dummyAdversary 2 _ _) Cset Z κ z).eval =
            (exec ideal (compSim (randSFE2SimOfHComAnd w w w C)
              (dummyAdversary 2 _ _)) Cset Z κ z).eval) := by
  intro w ideal
  have hw : ComputableInPolyTime w encUnary encUnary := by realize_ppt
  have hF : ComputableInPolyTime randShareAnd2 (encProd encUnary encBits) encBits := by
    unfold randShareAnd2
    realize_ppt
  obtain ⟨C₁, -, -, -, herr₁, -, -, -, hall₁⟩ :=
    exists_randSFE2OfBitOT_emulatesOn_fsfeRandPolyTime_of_syncBarrier hw hw hw hF
  obtain ⟨C₂, -, -, -, herr₂, -, -, hall₂⟩ :=
    exists_randSFE2OfHCom2_emulatesOn_fsfeRandPolyTime_of_syncBarrier hw hw hw hF
  obtain ⟨C₃, -, -, -, herr₃, heq₃, -, -, hall₃⟩ :=
    exists_randSFE2OfHComAnd_emulatesOn_fsfeRandPolyTime_of_syncBarrier hw hw hw hF
  exact ⟨by decide, ⟨C₁, herr₁, (hall₁ _).2.1⟩, ⟨C₂, herr₂, (hall₂ _).2.1⟩,
    ⟨C₃, herr₃, (hall₃ _).2.1, fun Cset hCset Z κ z => heq₃ _ hCset Z κ z⟩⟩

-- Boundary witness (`wRand = 0`): composing `witness_fsfeRandPolyTime_fsfePolyTime` lifts all
-- three endpoints directly to deterministic `fsfePolyTime 2 w w detXor2` into `Profile.execCut`,
-- with exact error `0` over `OfHComAnd` at `∅` and `Finset.univ`.
private example :
    let w : ℕ → ℕ := fun κ => κ + 1
    let w0 : ℕ → ℕ := fun _ => 0
    let idealD := (fsfePolyTime 2 w w detXor2).toProtocol
    (∃ C, Computational.EmulatesOn (sfeFamilyPartyPort 2) randSFE2OfBitOTRealNetPort
        (randSFE2OfBitOTExecCutSource randSFE2OfBitOTRealNetPort)
        (Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2)
          randSFE2OfBitOTRealNetPort idealD)
        (randSFE2ProtocolOfBitOT w w0 w C) idealD) ∧
    (∃ C, Computational.EmulatesOn (sfeFamilyPartyPort 2) randSFE2OfHCom2RealNetPort
        (randSFE2OfHCom2ExecCutSource randSFE2OfHCom2RealNetPort)
        (Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2)
          randSFE2OfHCom2RealNetPort idealD)
        (randSFE2ProtocolOfHCom2 w w0 w C) idealD) ∧
    (∃ C, Computational.EmulatesOn (sfeFamilyPartyPort 2) randSFE2OfHComAndRealNetPort
        (randSFE2OfHComAndExecCutSource randSFE2OfHComAndRealNetPort)
        (Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2)
          randSFE2OfHComAndRealNetPort idealD)
        (randSFE2ProtocolOfHComAnd w w0 w C) idealD ∧
      ∀ (Cset : Finset (Fin 2)), ((0 : Fin 2) ∈ Cset ↔ (1 : Fin 2) ∈ Cset) →
        ∀ (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) _ _)
          (κ : ℕ) (z : List Bool),
          (exec (randSFE2ProtocolOfHComAnd w w0 w C) (dummyAdversary 2 _ _) Cset Z κ z).eval =
            (exec idealD (compSim (randSFE2SimOfHComAnd w w0 w C)
              (dummyAdversary 2 _ _)) Cset Z κ z).eval) := by
  intro w w0 idealD
  have hw : ComputableInPolyTime w encUnary encUnary := by realize_ppt
  have hF : ComputableInPolyTime detXor2 (encProd encUnary encBits) encBits := by
    unfold detXor2
    realize_ppt
  have hdet {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
      (S : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
        (SFEBackdoor 2) (SFEBackdoorReply 2) AdvQ AdvR)
      (hS : S.IsPPT (sfeFamilyIdealNetPort 2) ctl) :=
    witness_fsfeRandPolyTime_fsfePolyTime (wIn := w) (wRand := w0) (wOut := w) (F := detXor2)
      (fun _ => rfl) hS
  obtain ⟨C₁, -, -, -, -, -, -, -, hall₁⟩ :=
    exists_randSFE2OfBitOT_emulatesOn_fsfeRandPolyTime_of_syncBarrier hw (.const 0) hw hF
  obtain ⟨C₂, -, -, -, -, -, -, hall₂⟩ :=
    exists_randSFE2OfHCom2_emulatesOn_fsfeRandPolyTime_of_syncBarrier hw (.const 0) hw hF
  obtain ⟨C₃, -, -, -, -, heq₃, -, -, hall₃⟩ :=
    exists_randSFE2OfHComAnd_emulatesOn_fsfeRandPolyTime_of_syncBarrier hw (.const 0) hw hF
  exact ⟨⟨C₁, (hall₁ _).2.1.trans fun _ hS => ⟨_, hdet _ _ hS.1⟩⟩,
    ⟨C₂, (hall₂ _).2.1.trans fun _ hS => ⟨_, hdet _ _ hS.1⟩⟩,
    ⟨C₃, (hall₃ _).2.1.trans fun _ hS => ⟨_, hdet _ _ hS.1⟩, fun Cset hCset Z κ z =>
      (heq₃ _ hCset Z κ z).trans
        (eval_exec_fsfeRandPolyTime_eq_fsfePolyTime_of_wRand_eq_zero detXor2 rfl _ Cset Z z)⟩⟩

-- Negative witness (`#10521` echo-doubling separation): uncapped `randSFE2OfHCom2Source` and
-- `maliciousGMWCircuitFamilyTarget` admit `(echoDoubleAdv, echoFeedbackEnv)`, whereas
-- `randSFE2OfHCom2ExecCutSource`, `ExecCap`, and `Profile.execCut` of `fsfeRandPolyTime` reject
-- them, blocking any `Computational.Witness` into `Profile.execCut` for `compSim D echoDoubleAdv`.
private example (Cset : Finset (Fin 2)) :
    let w : ℕ → ℕ := fun κ => κ + 1
    let ideal := (fsfeRandPolyTime 2 w w w randShareAnd2).toProtocol
    let A := echoDoubleAdv
      (RoutedNetQ 2 (SFEInput (List Bool)) RandSFE2OfHCom2NetQ)
      (RoutedNetR (SFEOutput (List Bool)) RandSFE2OfHCom2NetR)
    let tgt := Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) echoPort ideal
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (2 * w κ + w κ) (2 * w κ),
      let π := randSFE2ProtocolOfHCom2 w w w C
      let S := compSim (randSFE2SimOfHCom2 w w w C) A
      (randSFE2OfHCom2Source echoPort).Eligible echoPort A ∧
      (randSFE2OfHCom2Source echoPort).Tests (sfeFamilyPartyPort 2) echoPort A Cset
        echoFeedbackEnv ∧
      (maliciousGMWCircuitFamilyTarget 2 (List Bool) (List Bool)).Tests
        (sfeFamilyPartyPort 2) echoPort S Cset echoFeedbackEnv ∧
      ¬ (randSFE2OfHCom2ExecCutSource echoPort).Tests (sfeFamilyPartyPort 2) echoPort A Cset
        echoFeedbackEnv ∧
      ¬ Computational.ExecCap (sfeFamilyPartyPort 2) randSFE2OfHCom2NetPort echoPort
        π A Cset echoFeedbackEnv ∧
      ¬ tgt.Tests (sfeFamilyPartyPort 2) echoPort S Cset echoFeedbackEnv ∧
      ¬ Computational.Witness (sfeFamilyPartyPort 2) echoPort
        (randSFE2OfHCom2Source echoPort) tgt π ideal A S := by
  intro w ideal A tgt
  have hw : ComputableInPolyTime w encUnary encUnary := by realize_ppt
  have hF : ComputableInPolyTime randShareAnd2 (encProd encUnary encBits) encBits := by
    unfold randShareAnd2
    realize_ppt
  obtain ⟨C, -, -, -, -, -, -, hall⟩ :=
    exists_randSFE2OfHCom2_emulatesOn_fsfeRandPolyTime_of_syncBarrier hw hw hw hF
  let S := compSim (randSFE2SimOfHCom2 w w w C) A
  have hA : (randSFE2OfHCom2Source echoPort).Eligible echoPort A :=
    echoDoubleAdv_eligible randSFE2OfHCom2RealNetPort
  have hZ : echoFeedbackEnv.IsPPT (sfeFamilyPartyPort 2) echoPort := echoFeedbackEnv_isPPT
  have hnoS : ¬ tgt.Tests (sfeFamilyPartyPort 2) echoPort S Cset echoFeedbackEnv := fun h =>
    not_adversaryCap_echoFeedbackEnv Cset (fun _ _ _ => by
      simp only [S, A, compSim, Machine.comp, echoDoubleAdv, StateT.run, Machine.runFrom_pure,
        map_pure]
      rfl) h.2.1
  have hnoA : ¬ Computational.AdversaryCap (sfeFamilyPartyPort 2) randSFE2OfHCom2RealNetPort
      echoPort A Cset echoFeedbackEnv :=
    not_adversaryCap_echoFeedbackEnv Cset fun _ _ _ => rfl
  obtain ⟨-, -, -, hcw, -⟩ := hall echoPort
  obtain ⟨budget, -, -, hrun⟩ := Computational.exists_polyRuntimeSchedule hZ
    (ComputableInPolyTime.const ([] : List Bool)).isPPTOn (fun _ => 0) (.const 0)
  exact ⟨C, hA, ⟨hZ, trivial⟩, ⟨hZ, trivial⟩,
    fun h => hnoS ⟨hZ, (hcw A hA).carry 0 (budget 0) Cset echoFeedbackEnv (fun _ => pure [])
      ⟨h.2, Nat.zero_le _, hrun 0⟩ |>.1⟩,
    fun h => hnoA h.1, hnoS, fun h => hnoS (h.carry Cset echoFeedbackEnv ⟨hZ, trivial⟩)⟩

end Witnesses

end Cslib.Crypto.Protocols.UC
