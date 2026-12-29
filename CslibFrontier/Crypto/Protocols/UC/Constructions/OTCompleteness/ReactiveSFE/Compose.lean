/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Realize
public import CslibFrontier.Crypto.Protocols.UC.RuntimeConcrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.SimPPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Simulation
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Tactic.PolyTime

/-!
# Shared Composition Infrastructure for Multi-Round Reactive SFE

Original library infrastructure (no cited external theorem; intermediate step toward `#1212`,
`#5285`, and `#10521`) factored out for composing `reactiveSFEHybrid` with multi-party
`fAuthGMWWord` realizations. Given any protocol `π` over `authGMWPartyPort n` with dummy-adversary
simulator `S` targeting `fAuthGMWWord n (reactiveSFECap n cfg C)`, the outer reactive hybrid
contributes zero distinguishing advantage, so pointwise advantage transfers verbatim to `π` against
the hybrid-absorbing environment, and strict-PPT certificates, `Computational.ExecCap`, closed
strict-PPT output laws, and `RuntimeBudget` / `Profile.execCut` witnesses all factor uniformly.

## Model boundary

Intermediate library infrastructure in this library's constant-party, single-session,
static-corruption, pull-based, uniform strict-PPT word-port UC model; no equivalence with
interactive Turing machine UC [Canetti2020] is claimed.

* **Party count and uniformity.** Call-budget and pointwise advantage transfer lemmas hold for
  every `n : ℕ` (including `n = 0`) and arbitrary (possibly non-uniform) circuit families at a
  single security parameter `κ`. Word ports, strict-PPT certificates, execution caps, and UC
  profiles fix a constant `n ≥ 1` (`[NeZero n]`).
* **Tight round-count hypotheses.** `computableInPolyTime_reactiveSFECap_binary`,
  `reactiveSFECompose_isPPT`, `execCap_reactiveSFECompose_of_cost`,
  `isPPT_real_exec_reactiveSFECompose_of_cost`, and `isPPT_ideal_exec_reactiveSFECompose_of_cost`
  require only unary-to-binary `cfg.maxRounds` (admitting super-polynomial `maxRounds` when
  `hS` is supplied externally). Only `reactiveSFEComposeSim_isPPT` requires unary-to-unary
  `cfg.maxRounds` (inherited from `reactiveSFESim_isPPT`).
* **Profiles and execution caps (`#5293`, `#10521`).** `reactiveSFEComposeSteadySource`,
  `reactiveSFEComposeRuntimeSource`, and `reactiveSFEComposeExecCutSource` restrict general
  adversaries to `SteadyAdversaryAdmissible` (`dummyAdversary` is eligible). Uncapped
  `reactiveSFERuntimeTarget` carries no `Computational.ExecCap` and bounds only `(Z, draw)` with
  reply-cap floor `0`. Execution-cap and closed strict-PPT output laws require only
  `Adversary.IsPPT` and `AdversaryRequestCostBounded` on the adversary (no steadiness), alongside
  `[NeZero n]`, environment `IsPPT`/`HasPolyRequestCost`, and polynomial-time parameter/circuit
  hypotheses.

## Main definitions

In `Cslib.Crypto.Protocols.UC`:

* `ReactiveSFEComposeNetQ`, `ReactiveSFEComposeNetR`, `reactiveSFEComposeNetPort`,
  `reactiveSFEComposeRealNetPort`: composed raw and routed network types and word ports.
* `reactiveSFERuntimeTarget`, `reactiveSFEComposeSteadySource`,
  `reactiveSFEComposeRuntimeSource`, `reactiveSFEComposeExecCutSource`: uncapped `RuntimeBudget`
  target and shared source profiles.

## Main results

In `Cslib.Crypto.Protocols.UC`:

* `reactiveSFEComposeSteadySource_eligible_dummy`, `computableInPolyTime_reactiveSFECap_binary`,
  `polynomiallyBounded_reactiveSFEHybridBudget`, `isBounded_reactiveSFEHybrid`: dummy eligibility,
  binary capacity computability, and hybrid query budgets.
* `reactiveSFECompose_isPPT`, `reactiveSFEComposeSim_isPPT`: protocol and simulator strict-PPT
  certificates.
* `advantage_reactiveSFECompose_dummy_eq`, `advantage_reactiveSFECompose_compSim_eq`: exact
  pointwise advantage transfer across `reactiveSFEHybrid`.
* `execCap_reactiveSFECompose_of_cost`, `isPPT_real_exec_reactiveSFECompose_of_cost`,
  `isPPT_ideal_exec_reactiveSFECompose_of_cost`: steadiness-free `ExecCap` and closed output laws.
* `reactiveSFECompose_dummy_concreteWitness`, `reactiveSFECompose_concreteWitness`,
  `reactiveSFECompose_execCut_dummy_witness`, `reactiveSFECompose_execCut_witness`,
  `reactiveSFECompose_execCut_dummy_witness_of_runtime`,
  `reactiveSFECompose_execCut_witness_of_runtime`: shared `RuntimeBudget` and `Profile.execCut`
  witness builders.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: UC emulation
  and composition context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Composed ports and shared profiles -/

/-- Raw network query type of `compose (reactiveSFEHybrid n cfg C) π`. -/
abbrev ReactiveSFEComposeNetQ (n : ℕ) (NQ : Type) : Type :=
  Unit ⊕ RoutedNetQ n (AuthGMWInput n) NQ

/-- Raw network reply type of `compose (reactiveSFEHybrid n cfg C) π`. -/
abbrev ReactiveSFEComposeNetR (NR : Type) : Type :=
  Unit ⊕ RoutedNetR AuthGMWOutput NR

/-- Word port of the raw composed network `ReactiveSFEComposeNetQ n NQ` /
`ReactiveSFEComposeNetR NR`. -/
noncomputable abbrev reactiveSFEComposeNetPort (n : ℕ) [NeZero n] {NQ NR : Type}
    (net : WordPort NQ NR) :
    WordPort (ReactiveSFEComposeNetQ n NQ) (ReactiveSFEComposeNetR NR) :=
  WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
    (WordPort.sum (authGMWPartyPort n) net)

/-- Routed real-world network word port of `compose (reactiveSFEHybrid n cfg C) π`. -/
noncomputable abbrev reactiveSFEComposeRealNetPort (n : ℕ) [NeZero n] {NQ NR : Type}
    (net : WordPort NQ NR) :
    WordPort (RoutedNetQ n ReactiveSFEInput (ReactiveSFEComposeNetQ n NQ))
      (RoutedNetR (SFEOutput (List Bool)) (ReactiveSFEComposeNetR NR)) :=
  WordPort.sum (reactiveSFEPartyPort n) (reactiveSFEComposeNetPort n net)

/-- Uncapped `Computational.RuntimeBudget`-indexed ideal target profile for `fReactiveSFE` over
`reactiveSFEIdealNetPort n` with reply-cap floor `0` (`#10521`). -/
@[expose] noncomputable def reactiveSFERuntimeTarget (n : ℕ) [NeZero n] {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteProfile n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (reactiveSFEPartyPort n) ctl
    (Computational.Profile.all (reactiveSFEIdealNetPort n)) fun _ => 0

/-- Uncapped asymptotic source profile for a `reactiveSFEHybrid` composition over subroutine port
`net`, restricting general adversaries to `SteadyAdversaryAdmissible` (`#5293`). -/
@[expose] noncomputable def reactiveSFEComposeSteadySource (n : ℕ) [NeZero n]
    {NQ NR AdvQ AdvR : Type} (net : WordPort NQ NR) (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEComposeNetQ n NQ) (ReactiveSFEComposeNetR NR) AdvQ AdvR where
  network := reactiveSFEComposeRealNetPort n net
  adversary := SteadyAdversaryAdmissible (reactiveSFEComposeRealNetPort n net) ctl
  tester _ _ _ := True

/-- `Computational.RuntimeBudget`-indexed form of `reactiveSFEComposeSteadySource` with reply-cap
floor `0` (`#5293`, `#10521`). -/
@[expose] noncomputable def reactiveSFEComposeRuntimeSource (n : ℕ) [NeZero n]
    {NQ NR AdvQ AdvR : Type} (net : WordPort NQ NR) (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteProfile n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEComposeNetQ n NQ) (ReactiveSFEComposeNetR NR) AdvQ AdvR
      Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (reactiveSFEPartyPort n) ctl
    (reactiveSFEComposeSteadySource n net ctl) fun _ => 0

/-- Execution-cut source profile for a `reactiveSFEHybrid` composition over subroutine port `net`:
`SteadyAdversaryAdmissible` adversaries (`#5293`) and `HasPolyRequestCost` environments (`#10521`),
with no explicit call bound. -/
@[expose] noncomputable def reactiveSFEComposeExecCutSource (n : ℕ) [NeZero n]
    {NQ NR AdvQ AdvR : Type} (net : WordPort NQ NR) (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEComposeNetQ n NQ) (ReactiveSFEComposeNetR NR) AdvQ AdvR :=
  { reactiveSFEComposeSteadySource n net ctl with
    tester := fun _ _ Z => HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z }

/-- `dummyAdversary` is eligible in `reactiveSFEComposeSteadySource` (and definitionally in
`reactiveSFEComposeExecCutSource`) over `reactiveSFEComposeRealNetPort n net`. -/
theorem reactiveSFEComposeSteadySource_eligible_dummy (n : ℕ) [NeZero n] {NQ NR : Type}
    (net : WordPort NQ NR) :
    (reactiveSFEComposeSteadySource n net (reactiveSFEComposeRealNetPort n net)).Eligible
      (reactiveSFEComposeRealNetPort n net) (dummyAdversary n _ _) :=
  ⟨Adversary.isPPT_dummyAdversary n _, steadyAdversaryAdmissible_dummy n _⟩

/-! ### Capacity computability and hybrid query budgets -/

/-- `reactiveSFECap n cfg C` is unary-to-binary polynomial-time computable whenever `cfg.maxRounds`
is unary-to-binary computable (all `n : ℕ`). -/
theorem computableInPolyTime_reactiveSFECap_binary (n : ℕ) {cfg : ReactiveSFEParams}
    {C : ReactiveSFECircuitFamily n cfg}
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encNat)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    ComputableInPolyTime (reactiveSFECap n cfg C) encUnary encNat := by
  have := computableInPolyTime_reactiveSFECodeStride n hwS hwI hC
  unfold reactiveSFECap
  polytime

/-- `reactiveSFEHybridBudget n cfg C` is polynomially bounded whenever `reactiveSFECap n cfg C` is
(all `n : ℕ`, including `n = 0` and `cfg.maxRounds κ = 0`). -/
theorem polynomiallyBounded_reactiveSFEHybridBudget (n : ℕ) {cfg : ReactiveSFEParams}
    (C : ReactiveSFECircuitFamily n cfg) (hcap : PolynomiallyBounded (reactiveSFECap n cfg C)) :
    PolynomiallyBounded (reactiveSFEHybridBudget n cfg C) :=
  (((PolynomiallyBounded.const 2).mul hcap).add (.const n)).mono_of_le fun κ => by
    dsimp only [reactiveSFEHybridBudget, reactiveSFECap]
    split_ifs with hR
    · exact Nat.zero_le _
    · have h1 : reactiveSFECodeStride n (cfg.wState κ) (cfg.wIn κ) (C κ).code ≤
          cfg.maxRounds κ * reactiveSFECodeStride n (cfg.wState κ) (cfg.wIn κ) (C κ).code :=
        Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hR)
      have h2 := reactiveSFECodeStride_eq (C κ)
      rw [Nat.mul_add, Nat.mul_one]
      omega

/-- Every corruption set over `n ≤ 1` parties is either empty or full. -/
theorem corruptSet_empty_or_univ_of_le_one {n : ℕ} (hn : n ≤ 1) (Cset : Finset (Fin n)) :
    Cset = ∅ ∨ Cset = Finset.univ := by
  by_cases hne : Cset.Nonempty
  · right
    obtain ⟨a, ha⟩ := hne
    ext i
    have hi : i = a := Fin.ext (by omega)
    simp [hi, ha]
  · exact .inl (Finset.not_nonempty_iff_eq_empty.mp hne)

/-- Every activation of `reactiveSFEHybrid n cfg C κ Cset` makes at most
`reactiveSFEHybridBudget n cfg C κ` subroutine queries (all `n : ℕ`). -/
theorem isBounded_reactiveSFEHybrid (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (κ : ℕ) (Cset : Finset (Fin n)) :
    (reactiveSFEHybrid n cfg C κ Cset).IsBounded (reactiveSFEHybridBudget n cfg C κ) :=
  ⟨.pure _ _, isQueryBounded_reactiveSFEHybridHandle n cfg C κ⟩

/-! ### Pointwise advantage transfer and strict-PPT certificates -/

/-- Exact pointwise advantage transfer across `reactiveSFEHybrid` for `dummyAdversary` at a single
security parameter `κ` (all `n : ℕ`). -/
theorem advantage_reactiveSFECompose_dummy_eq (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) {F : ℕ × List Bool → List Bool} {NQ NR : Type}
    (π : Protocol n (AuthGMWInput n) AuthGMWOutput NQ NR)
    (S : Adversary n (RoutedNetQ n (AuthGMWInput n) NQ) (RoutedNetR AuthGMWOutput NR)
      (RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (RoutedNetR AuthGMWOutput (AuthGMWBackR n)))
    (κ : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    (Cset : Finset (Fin n))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool))
      (RoutedNetQ n ReactiveSFEInput (ReactiveSFEComposeNetQ n NQ))
      (RoutedNetR (SFEOutput (List Bool)) (ReactiveSFEComposeNetR NR)))
    (z : List Bool) :
    advantage (compose (reactiveSFEHybrid n cfg C) π) (fReactiveSFE n cfg F).toProtocol
        (dummyAdversary n _ _) (compSim (reactiveSFESim n cfg C) (hybridSim S)) Cset Z κ z =
      advantage π (fAuthGMWWord n (reactiveSFECap n cfg C)).toProtocol
        (dummyAdversary n _ _) S Cset (absorbHybrid Cset (reactiveSFEHybrid n cfg C) Z) κ z := by
  rw [advantage, ← eval_exec_reactiveSFE_compSim_eq n cfg C κ hCeval, ← advantage,
    reactiveSFEProtocol, advantage_compose]

/-- Exact pointwise advantage transfer across `reactiveSFEHybrid` for any adversary `A` with
`compSim (compSim (reactiveSFESim n cfg C) (hybridSim S)) A` at a single `κ` (all `n : ℕ`). -/
theorem advantage_reactiveSFECompose_compSim_eq (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) {F : ℕ × List Bool → List Bool} {NQ NR AdvQ AdvR : Type}
    (π : Protocol n (AuthGMWInput n) AuthGMWOutput NQ NR)
    (S : Adversary n (RoutedNetQ n (AuthGMWInput n) NQ) (RoutedNetR AuthGMWOutput NR)
      (RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (RoutedNetR AuthGMWOutput (AuthGMWBackR n)))
    (κ : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEComposeNetQ n NQ) (ReactiveSFEComposeNetR NR) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR) (z : List Bool) :
    advantage (compose (reactiveSFEHybrid n cfg C) π) (fReactiveSFE n cfg F).toProtocol A
        (compSim (compSim (reactiveSFESim n cfg C) (hybridSim S)) A) Cset Z κ z =
      advantage π (fAuthGMWWord n (reactiveSFECap n cfg C)).toProtocol (dummyAdversary n _ _) S
        Cset (absorbHybrid Cset (reactiveSFEHybrid n cfg C) (absorbAdversary Cset A Z)) κ z := by
  rw [advantage_compSim, advantage_reactiveSFECompose_dummy_eq n cfg C π S κ hCeval]

/-- Composing `reactiveSFEHybrid n cfg C` with any strict-PPT protocol `π` over `authGMWPartyPort n`
yields a uniform strict-PPT protocol (requires only unary-to-binary `cfg.maxRounds`). -/
theorem reactiveSFECompose_isPPT (n : ℕ) [NeZero n] {cfg : ReactiveSFEParams}
    (C : ReactiveSFECircuitFamily n cfg)
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encNat)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {NQ NR : Type} {net : WordPort NQ NR} {π : Protocol n (AuthGMWInput n) AuthGMWOutput NQ NR}
    (hπ : π.IsPPT (authGMWPartyPort n) net) :
    (compose (reactiveSFEHybrid n cfg C) π).IsPPT (reactiveSFEPartyPort n)
      (reactiveSFEComposeNetPort n net) :=
  reactiveSFEHybrid_isPPT_compose n C hR hwS hwI hC hπ

/-- Layering `reactiveSFESim n cfg C` over `hybridSim S` is uniform strict PPT whenever `S` is
strict PPT over `(authGMWIdealNetPort n, WordPort.sum (authGMWPartyPort n) net)`. -/
theorem reactiveSFEComposeSim_isPPT (n : ℕ) [NeZero n] {cfg : ReactiveSFEParams}
    (C : ReactiveSFECircuitFamily n cfg)
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {NQ NR : Type} {net : WordPort NQ NR}
    {S : Adversary n (RoutedNetQ n (AuthGMWInput n) NQ) (RoutedNetR AuthGMWOutput NR)
      (RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (RoutedNetR AuthGMWOutput (AuthGMWBackR n))}
    (hS : S.IsPPT (authGMWIdealNetPort n) (WordPort.sum (authGMWPartyPort n) net)) :
    (compSim (reactiveSFESim n cfg C) (hybridSim S)).IsPPT
      (reactiveSFEIdealNetPort n) (reactiveSFEComposeRealNetPort n net) :=
  isPPT_compSim_reactiveSFESim n C hR hwS hwI hC _
    (hS.hybridSim (reactiveSFEPartyPort n) (WordPort.ofDecoder Decoder.unit Decoder.unit))

/-! ### Steadiness-free execution caps, closed output laws, and witness builders -/

section CapsAndWitnesses

variable (n : ℕ) [NeZero n] {cfg : ReactiveSFEParams} (C : ReactiveSFECircuitFamily n cfg)
  {NQ NR AdvQ AdvR : Type} {net : WordPort NQ NR} {ctl : WordPort AdvQ AdvR}

/-- Real-side `Computational.ExecCap` of `compose (reactiveSFEHybrid n cfg C) π` from protocol
strict PPT, `A.IsPPT`, `AdversaryRequestCostBounded`, and `HasPolyRequestCost` (no steadiness,
only unary-to-binary `cfg.maxRounds`; `#10521`). -/
theorem execCap_reactiveSFECompose_of_cost
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encNat)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {π : Protocol n (AuthGMWInput n) AuthGMWOutput NQ NR}
    (hπ : π.IsPPT (authGMWPartyPort n) net)
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEComposeNetQ n NQ) (ReactiveSFEComposeNetR NR) AdvQ AdvR}
    (hA : A.IsPPT (reactiveSFEComposeRealNetPort n net) ctl)
    (hcostA : AdversaryRequestCostBounded (reactiveSFEComposeRealNetPort n net) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    Computational.ExecCap (reactiveSFEPartyPort n) (reactiveSFEComposeNetPort n net) ctl
      (compose (reactiveSFEHybrid n cfg C) π) A Cset Z :=
  Computational.execCap_of_cost (reactiveSFEPartyPort n) (reactiveSFEComposeNetPort n net) ctl
    (WordPort.computable_partyIndex reactiveSFEInputPort)
    (reactiveSFECompose_isPPT n C hR hwS hwI hC hπ) hA hcostA Cset Z hZ

/-- Uniform closed strict-PPT output law of the untruncated real execution of
`compose (reactiveSFEHybrid n cfg C) π` (no steadiness, only unary-to-binary `cfg.maxRounds`;
`#10521`). -/
theorem isPPT_real_exec_reactiveSFECompose_of_cost
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encNat)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {π : Protocol n (AuthGMWInput n) AuthGMWOutput NQ NR}
    (hπ : π.IsPPT (authGMWPartyPort n) net)
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEComposeNetQ n NQ) (ReactiveSFEComposeNetR NR) AdvQ AdvR}
    (hA : A.IsPPT (reactiveSFEComposeRealNetPort n net) ctl)
    (hcostA : AdversaryRequestCostBounded (reactiveSFEComposeRealNetPort n net) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (reactiveSFEPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z => exec (compose (reactiveSFEHybrid n cfg C) π) A Cset Z κ z) :=
  isPPT_exec_of_cost (WordPort.computable_partyIndex reactiveSFEInputPort)
    (reactiveSFECompose_isPPT n C hR hwS hwI hC hπ) hA hcostA Cset hZ hcostZ

/-- Uniform closed strict-PPT output law of the untruncated ideal execution of
`fReactiveSFE n cfg F` with `compSim S A`, requiring only `S.IsPPT`, `A.IsPPT`,
`AdversaryRequestCostBounded`, `Z.IsPPT`, and `HasPolyRequestCost` (no steadiness and no separate
`F` computability premise; `#10521`). -/
theorem isPPT_ideal_exec_reactiveSFECompose_of_cost {F : ℕ × List Bool → List Bool}
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encNat)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encNat)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (F (κ, List.ofFn x)).getD j.val false)
    {S : Adversary n
      (RoutedNetQ n ReactiveSFEInput (ReactiveSFEComposeNetQ n NQ))
      (RoutedNetR (SFEOutput (List Bool)) (ReactiveSFEComposeNetR NR))
      (ReactiveSFEIdealQ n) (ReactiveSFEIdealR n)}
    (hS : S.IsPPT (reactiveSFEIdealNetPort n) (reactiveSFEComposeRealNetPort n net))
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEComposeNetQ n NQ) (ReactiveSFEComposeNetR NR) AdvQ AdvR}
    (hA : A.IsPPT (reactiveSFEComposeRealNetPort n net) ctl)
    (hcostA : AdversaryRequestCostBounded (reactiveSFEComposeRealNetPort n net) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (reactiveSFEPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z => exec (fReactiveSFE n cfg F).toProtocol
      (compSim S A) Cset Z κ z) := by
  have hcaps := execCap_fReactiveSFE_of_cost n cfg
    (fun p => Cslib.Complexity.evalCircuitOutputs (C p.1).code p.2)
    (computable_reactiveSFE_wOut_of_code n hwS hC).polynomiallyBounded hS Cset
    (hasPolyRequestCost_absorbAdversary (reactiveSFEPartyPort n)
      (reactiveSFEComposeRealNetPort n net) ctl hcostA Cset Z hcostZ)
  refine (isPPT_exec_of_reachable (WordPort.computable_partyIndex reactiveSFEInputPort)
    (fReactiveSFECircuitFamily_isPPT n C hR hwS hwI hC).toProtocol
    hS (hZ.absorbAdversary_of_reachable hA Cset
      ((hA.liftAdversary (party := reactiveSFEPartyPort n)).replyCapOn_of_cost Cset Z
        hcostZ))
    Cset hcaps.1 hcaps.2).congr fun κ z => ?_
  rw [← exec_compSim]
  exact eval_exec_fReactiveSFECircuitFamily_eq_fReactiveSFE (C := C) κ (hCeval κ) _ Cset Z z

/-- Shared `RuntimeBudget`-indexed `Computational.ConcreteWitness` for `dummyAdversary` against
`fReactiveSFE n cfg F` from a uniform pointwise advantage bound `ε`. -/
theorem reactiveSFECompose_dummy_concreteWitness {F : ℕ × List Bool → List Bool}
    {π : Protocol n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEComposeNetQ n NQ) (ReactiveSFEComposeNetR NR)}
    {S : Adversary n
      (RoutedNetQ n ReactiveSFEInput (ReactiveSFEComposeNetQ n NQ))
      (RoutedNetR (SFEOutput (List Bool)) (ReactiveSFEComposeNetR NR))
      (ReactiveSFEIdealQ n) (ReactiveSFEIdealR n)}
    (hS : S.IsPPT (reactiveSFEIdealNetPort n) (reactiveSFEComposeRealNetPort n net))
    {ε : ℕ → ℝ≥0}
    (hadv : ∀ κ Cset Z z,
      advantage π (fReactiveSFE n cfg F).toProtocol (dummyAdversary n _ _) S Cset Z κ z ≤ ε κ) :
    Computational.ConcreteWitness
      (reactiveSFEComposeRuntimeSource n net (reactiveSFEComposeRealNetPort n net))
      (reactiveSFERuntimeTarget n (reactiveSFEComposeRealNetPort n net))
      π (fReactiveSFE n cfg F).toProtocol (dummyAdversary n _ _) S
      (fun _ b => b) (fun κ _ => ε κ) where
  eligible := ⟨hS, trivial⟩
  carry _ _ _ _ _ ht := ht
  bound κ _ Cset Z draw _ := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
    hadv κ Cset Z z

/-- Shared `RuntimeBudget`-indexed `Computational.ConcreteWitness` for any eligible adversary `A`
with `compSim S A` against `fReactiveSFE n cfg F` from a uniform pointwise advantage bound `ε`. -/
theorem reactiveSFECompose_concreteWitness {F : ℕ × List Bool → List Bool}
    {π : Protocol n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEComposeNetQ n NQ) (ReactiveSFEComposeNetR NR)}
    {S : Adversary n
      (RoutedNetQ n ReactiveSFEInput (ReactiveSFEComposeNetQ n NQ))
      (RoutedNetR (SFEOutput (List Bool)) (ReactiveSFEComposeNetR NR))
      (ReactiveSFEIdealQ n) (ReactiveSFEIdealR n)}
    (hS : S.IsPPT (reactiveSFEIdealNetPort n) (reactiveSFEComposeRealNetPort n net))
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEComposeNetQ n NQ) (ReactiveSFEComposeNetR NR) AdvQ AdvR}
    (hA : (reactiveSFEComposeSteadySource n net ctl).Eligible ctl A)
    {ε : ℕ → ℝ≥0}
    (hadv : ∀ κ Cset Z z,
      advantage π (fReactiveSFE n cfg F).toProtocol A (compSim S A) Cset Z κ z ≤ ε κ) :
    Computational.ConcreteWitness
      (reactiveSFEComposeRuntimeSource n net ctl) (reactiveSFERuntimeTarget n ctl)
      π (fReactiveSFE n cfg F).toProtocol A (compSim S A) (fun _ b => b) (fun κ _ => ε κ) where
  eligible := ⟨hA.2.isPPT_compSim hS, trivial⟩
  carry _ _ _ _ _ ht := ht
  bound κ _ Cset Z draw _ := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
    hadv κ Cset Z z

/-- Shared `Profile.execCut` `Computational.Witness` builder for `dummyAdversary` against
`fReactiveSFE n cfg F`. -/
theorem reactiveSFECompose_execCut_dummy_witness {F : ℕ × List Bool → List Bool}
    (hwOut : PolynomiallyBounded cfg.wOut)
    {π : Protocol n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEComposeNetQ n NQ) (ReactiveSFEComposeNetR NR)}
    {S : Adversary n
      (RoutedNetQ n ReactiveSFEInput (ReactiveSFEComposeNetQ n NQ))
      (RoutedNetR (SFEOutput (List Bool)) (ReactiveSFEComposeNetR NR))
      (ReactiveSFEIdealQ n) (ReactiveSFEIdealR n)}
    (hS : S.IsPPT (reactiveSFEIdealNetPort n) (reactiveSFEComposeRealNetPort n net))
    (hclose : ∀ Cset Z, Z.IsPPT (reactiveSFEPartyPort n) (reactiveSFEComposeRealNetPort n net) →
      HasPolyRequestCost (reactiveSFEPartyPort n) (reactiveSFEComposeRealNetPort n net) Z →
      Computational.Close (exec π (dummyAdversary n _ _) Cset Z)
        (exec (fReactiveSFE n cfg F).toProtocol S Cset Z)) :
    Computational.Witness (reactiveSFEPartyPort n) (reactiveSFEComposeRealNetPort n net)
      (reactiveSFEComposeExecCutSource n net (reactiveSFEComposeRealNetPort n net))
      (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n)
        (reactiveSFEComposeRealNetPort n net) (fReactiveSFE n cfg F).toProtocol)
      π (fReactiveSFE n cfg F).toProtocol (dummyAdversary n _ _) S where
  eligible := ⟨hS, trivial⟩
  carry Cset _ hZ := ⟨hZ.1, execCap_fReactiveSFE_of_cost n cfg F hwOut hS Cset hZ.2⟩
  close Cset Z hZ := hclose Cset Z hZ.1 hZ.2

/-- Shared `Profile.execCut` `Computational.Witness` builder for any eligible adversary `A` with
`compSim S A` against `fReactiveSFE n cfg F`. -/
theorem reactiveSFECompose_execCut_witness {F : ℕ × List Bool → List Bool}
    (hwOut : PolynomiallyBounded cfg.wOut)
    {π : Protocol n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEComposeNetQ n NQ) (ReactiveSFEComposeNetR NR)}
    {S : Adversary n
      (RoutedNetQ n ReactiveSFEInput (ReactiveSFEComposeNetQ n NQ))
      (RoutedNetR (SFEOutput (List Bool)) (ReactiveSFEComposeNetR NR))
      (ReactiveSFEIdealQ n) (ReactiveSFEIdealR n)}
    (hS : S.IsPPT (reactiveSFEIdealNetPort n) (reactiveSFEComposeRealNetPort n net))
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEComposeNetQ n NQ) (ReactiveSFEComposeNetR NR) AdvQ AdvR}
    (hA : (reactiveSFEComposeExecCutSource n net ctl).Eligible ctl A)
    (hclose : ∀ Cset Z, Z.IsPPT (reactiveSFEPartyPort n) ctl →
      HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z →
      Computational.Close (exec π A Cset Z)
        (exec (fReactiveSFE n cfg F).toProtocol (compSim S A) Cset Z)) :
    Computational.Witness (reactiveSFEPartyPort n) ctl
      (reactiveSFEComposeExecCutSource n net ctl)
      (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n) ctl
        (fReactiveSFE n cfg F).toProtocol)
      π (fReactiveSFE n cfg F).toProtocol A (compSim S A) where
  eligible := ⟨hA.2.isPPT_compSim hS, trivial⟩
  carry Cset _ hZ :=
    ⟨hZ.1, execCap_fReactiveSFE_of_cost n cfg F hwOut (hA.2.isPPT_compSim hS) Cset hZ.2⟩
  close Cset Z hZ := hclose Cset Z hZ.1 hZ.2

/-- Shared `Profile.execCut` `Computational.Witness` builder for `dummyAdversary` from a
`RuntimeBudget` concrete witness with negligible error `ε`. -/
theorem reactiveSFECompose_execCut_dummy_witness_of_runtime {F : ℕ × List Bool → List Bool}
    (hwOut : PolynomiallyBounded cfg.wOut)
    {π : Protocol n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEComposeNetQ n NQ) (ReactiveSFEComposeNetR NR)}
    {S : Adversary n
      (RoutedNetQ n ReactiveSFEInput (ReactiveSFEComposeNetQ n NQ))
      (RoutedNetR (SFEOutput (List Bool)) (ReactiveSFEComposeNetR NR))
      (ReactiveSFEIdealQ n) (ReactiveSFEIdealR n)}
    {ε : ℕ → ℝ≥0}
    (hcw : Computational.ConcreteWitness
      (reactiveSFEComposeRuntimeSource n net (reactiveSFEComposeRealNetPort n net))
      (reactiveSFERuntimeTarget n (reactiveSFEComposeRealNetPort n net))
      π (fReactiveSFE n cfg F).toProtocol (dummyAdversary n _ _) S
      (fun _ b => b) (fun κ _ => ε κ))
    (hneg : Negligible ε) :
    Computational.Witness (reactiveSFEPartyPort n) (reactiveSFEComposeRealNetPort n net)
      (reactiveSFEComposeExecCutSource n net (reactiveSFEComposeRealNetPort n net))
      (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n)
        (reactiveSFEComposeRealNetPort n net) (fReactiveSFE n cfg F).toProtocol)
      π (fReactiveSFE n cfg F).toProtocol (dummyAdversary n _ _) S :=
  have hw := hcw.toWitness_runtime (.const 0) fun _ _ => hneg
  reactiveSFECompose_execCut_dummy_witness n hwOut hw.eligible.1 fun Cset Z hZ _ =>
    hw.close Cset Z ⟨hZ, trivial⟩

/-- Shared `Profile.execCut` `Computational.Witness` builder for any eligible adversary `A` with
`compSim S A` from a `RuntimeBudget` concrete witness with negligible error `ε`. -/
theorem reactiveSFECompose_execCut_witness_of_runtime {F : ℕ × List Bool → List Bool}
    (hwOut : PolynomiallyBounded cfg.wOut)
    {π : Protocol n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEComposeNetQ n NQ) (ReactiveSFEComposeNetR NR)}
    {S : Adversary n
      (RoutedNetQ n ReactiveSFEInput (ReactiveSFEComposeNetQ n NQ))
      (RoutedNetR (SFEOutput (List Bool)) (ReactiveSFEComposeNetR NR))
      (ReactiveSFEIdealQ n) (ReactiveSFEIdealR n)}
    (hS : S.IsPPT (reactiveSFEIdealNetPort n) (reactiveSFEComposeRealNetPort n net))
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEComposeNetQ n NQ) (ReactiveSFEComposeNetR NR) AdvQ AdvR}
    (hA : (reactiveSFEComposeExecCutSource n net ctl).Eligible ctl A)
    {ε : ℕ → ℝ≥0}
    (hcw : Computational.ConcreteWitness
      (reactiveSFEComposeRuntimeSource n net ctl) (reactiveSFERuntimeTarget n ctl)
      π (fReactiveSFE n cfg F).toProtocol A (compSim S A)
      (fun _ b => b) (fun κ _ => ε κ))
    (hneg : Negligible ε) :
    Computational.Witness (reactiveSFEPartyPort n) ctl
      (reactiveSFEComposeExecCutSource n net ctl)
      (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n) ctl
        (fReactiveSFE n cfg F).toProtocol)
      π (fReactiveSFE n cfg F).toProtocol A (compSim S A) :=
  have hw := hcw.toWitness_runtime (.const 0) fun _ _ => hneg
  reactiveSFECompose_execCut_witness n hwOut hS hA fun Cset Z hZ _ =>
    hw.close Cset Z ⟨hZ, trivial⟩

end CapsAndWitnesses

end Cslib.Crypto.Protocols.UC

end
