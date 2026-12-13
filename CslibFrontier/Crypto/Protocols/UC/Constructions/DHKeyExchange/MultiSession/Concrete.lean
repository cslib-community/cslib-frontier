/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession
public import CslibFrontier.Crypto.Protocols.UC.MultiSessionConcrete
public import CslibFrontier.Crypto.Protocols.UC.RuntimeConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete Multi-Session Security, Runtime Extraction, and Separations for UC DH Key Exchange

This module extends
`CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Concrete` and
`CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession` with concrete
call-budget bounds, `composeMulti` vs. shared-setup comparisons, `RuntimeBudget` concrete security
and reply-invariant query-bound extraction, and concrete `ucWithinCalls` / runtime impossibility
separations (#11047, #8377, #6043).

## Model and scope

* **Original concrete infrastructure (no new cited theorem endpoint):** All definitions and
  theorems here operate in `cslib-frontier`'s static-corruption (`C : Finset (Fin 2)`),
  pull-based, two-party word-port UC model without claiming ITM UC equivalence ([Canetti2020]).
* **Non-duplication with
  `CslibFrontier/Crypto/Protocols/UC/Constructions/DHKeyExchange/Concrete.lean`:**
  `dhSim_isBounded`, `dhMultiSim_isBounded`, `dhMulti_corrupt_indistinguishableWithin`, and the
  all-honest `C = ∅` conditional `WithinDDH` transfers
  (`dhMulti_dummy_indistinguishableWithin_of_ddh_of_reduction_within`,
  `dhMulti_indistinguishableWithin_of_ddh_of_reduction_within`) live in
  `CslibFrontier/Crypto/Protocols/UC/Constructions/DHKeyExchange/Concrete.lean`; this module
  builds on them without duplicating them.
* **Call-budgeted protocols and `composeMulti` vs. shared-setup comparison:**
  `compSim_dhMultiSim_isBounded`, `fkeGroup_isBounded`, `dhReal_isBounded`,
  `fkeGroupMulti_isBounded`, `dhMultiReal_init_isQueryBounded`, and
  `dhMultiReal_handle_isQueryBounded_of_secParam` establish exact per-activation call budgets.
  Combining `MultiSessionConcrete.composeMulti` with
  `dh_dummy_indistinguishableWithin_of_ddh_of_reduction_within` yields simulator call budget
  `ucMultiSimBound m (dhSimBound κ orderBits) = m * (2 * (κ + orderBits) + 3) + 1` and
  linear-`m` DDH loss `m * (εDDH + 4 / 2 ^ κ)`
  (`dhComposeMulti_dummy_indistinguishableWithin_of_ddh_of_reduction_within`,
  `dhComposeMulti_indistinguishableWithin_of_ddh_of_reduction_within`), contrasting directly with
  shared-setup `dhMultiReal`'s session-independent `O(1)` simulator budget `dhSimBound κ orderBits`
  and factor-`1` DDH loss (`dhMulti_all_indistinguishableWithin_of_ddh_of_reduction_within`).
* **Runtime-aware concrete UC (`RuntimeBudget` / `ConcreteProfile.ofRuntime`):**
  1. Unconditional `0`-error corrupted-session runtime security
     (`dhMulti_corrupt_dummy_concreteWitness`,
     `dhMulti_corrupt_concreteWitness`, `dhMulti_corrupt_concreteEmulates`) without DDH or reduction
     mapping hypotheses.
  2. Explicit all-honest (`C = ∅`) wire reply-length invariant (`dhMultiDummyReplyCap`) and
     runtime-to-query-bounded extraction via `exists_queryBounded_equiv_of_withinEnvControlTime`
     (`advantage_dhMulti_dummy_withinRuntime_le`, `advantage_dhMulti_withinRuntime_le`), eliminating
     any `ucWithinCalls` assumption on TM environments `Z`.
  3. Conditional `RuntimeBudget` `ConcreteWitness` and `ConcreteEmulates` reduction-transfer steps
     (`dhMulti_dummy_concreteWitness_of_ddh_of_reduction_within`,
     `dhMulti_concreteWitness_of_ddh_of_reduction_within`,
     `dhMulti_concreteEmulates_of_ddh_of_reduction_within`, marked `..._of_ddh_of_reduction_within`
     as intermediate concrete steps) recovering asymptotic `Computational.Witness` / `EmulatesOn`
     via `ConcreteWitness.toWitness_runtime` and `ConcreteEmulates.toEmulatesOn_runtime`.
* **Multi-session `7`-query and runtime separations:** `dhMultiKeyCheckEnv` makes `7` calls on one
  session `sid₀`, achieving success probability `1` against `dhMultiReal` and at most
  `E[1 / F.order d]` against `fkeGroupMulti` for every simulator `S`, refuting statistical
  `ucWithinCalls` (`not_dhMulti_indistinguishableWithin_ucWithinCalls`) and—whenever the DDH check
  is `ComputableInPolyTime`—refuting `ConcreteWitness` / `ConcreteEmulates` along a
  `RuntimeBudget.IsPolynomial` schedule (`isPPT_dhMultiKeyCheckEnv`,
  `not_dhMulti_concreteWitness_of_check`, `not_dhMulti_concreteEmulates_of_check`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.dhSimBound`: closed per-activation call budget
  `2 * (κ + orderBits) + 3` for `dhSim` and `dhMultiSim`.
* `Cslib.Crypto.Protocols.UC.dhMultiDummyReplyCap`: wire reply bit-length cap
  `max (descBits + 3) (elemBits + 4)` on `keGroupMultiPartyPort` and `dhMultiRealNetPort` at
  `C = ∅`.
* `Cslib.Crypto.Protocols.UC.dhMultiConcreteSource`,
  `Cslib.Crypto.Protocols.UC.dhMultiCorruptConcreteSource`,
  `Cslib.Crypto.Protocols.UC.dhMultiConcreteTarget`: `ConcreteProfile.ofRuntime` endpoints around
  `dhMultiSource` and `dhMultiTarget`.
* `Cslib.Crypto.Protocols.UC.dhMultiKeyCheckEnv`: explicit `7`-call multi-session separating
  environment probing a fixed session `sid₀`.

## Main results

* `Cslib.Crypto.Protocols.UC.compSim_dhMultiSim_isBounded`,
  `Cslib.Crypto.Protocols.UC.fkeGroup_isBounded`,
  `Cslib.Crypto.Protocols.UC.dhReal_isBounded`,
  `Cslib.Crypto.Protocols.UC.fkeGroupMulti_isBounded`,
  `Cslib.Crypto.Protocols.UC.dhMultiReal_init_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.dhMultiReal_handle_isQueryBounded_of_secParam`: concrete per-activation
  call budgets.
* `Cslib.Crypto.Protocols.UC.dhMulti_all_indistinguishableWithin_of_ddh_of_reduction_within`:
  unified all-`C` concrete DDH transfer step for shared-setup `dhMultiReal`.
* `dhComposeMulti_dummy_indistinguishableWithin_of_ddh_of_reduction_within`,
  `dhComposeMulti_indistinguishableWithin_of_ddh_of_reduction_within`:
  linear-`m` independent-session `composeMulti` concrete DDH transfer steps.
* `Cslib.Crypto.Protocols.UC.dhMulti_corrupt_dummy_concreteWitness`,
  `Cslib.Crypto.Protocols.UC.dhMulti_corrupt_concreteWitness`,
  `Cslib.Crypto.Protocols.UC.dhMulti_corrupt_concreteEmulates`: unconditional `0`-error corrupted
  `RuntimeBudget` security.
* `Cslib.Crypto.Protocols.UC.DhMultiNetReplyBounded`,
  `Cslib.Crypto.Protocols.UC.dhMultiNetReplyBounded_dummy`,
  `Cslib.Crypto.Protocols.UC.dhMultiNetReplyBounded_of_forall_reply_le`,
  `Cslib.Crypto.Protocols.UC.dhMultiBoundedConcreteSource`: wire reply-length certification and
  bounded-adversary `RuntimeBudget` source profile.
* `Cslib.Crypto.Protocols.UC.advantage_dhMulti_dummy_withinRuntime_le`,
  `Cslib.Crypto.Protocols.UC.advantage_dhMulti_withinRuntime_le`: concrete runtime-extracted
  all-honest DDH bounds without unlowered `IsQueryBounded` hypotheses on `Z`.
* `Cslib.Crypto.Protocols.UC.dhMulti_dummy_concreteWitness_of_ddh_of_reduction_within`,
  `Cslib.Crypto.Protocols.UC.dhMulti_concreteWitness_of_ddh_of_reduction_within`,
  `Cslib.Crypto.Protocols.UC.dhMulti_concreteEmulates_of_ddh_of_reduction_within`: conditional
  runtime `ConcreteWitness` and `ConcreteEmulates` reduction-transfer steps.
* `Cslib.Crypto.Protocols.UC.dhMultiKeyCheckEnv_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.dhMultiKeyCheckEnv_withinCalls`,
  `Cslib.Crypto.Protocols.UC.succProbability_ucDummyGame_dhMultiReal_keyCheck_eq_one`,
  `Cslib.Crypto.Protocols.UC.succProbability_ucGame_fkeGroupMulti_keyCheck_le`,
  `Cslib.Crypto.Protocols.UC.not_dhMulti_indistinguishableWithin_ucWithinCalls`,
  `Cslib.Crypto.Protocols.UC.isPPT_dhMultiKeyCheckEnv`,
  `Cslib.Crypto.Protocols.UC.not_dhMulti_concreteWitness_of_check`,
  `Cslib.Crypto.Protocols.UC.not_dhMulti_concreteEmulates_of_check`: multi-session `7`-query and
  `RuntimeBudget` separations against every simulator `S`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC and multi-session context.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Sections 10.5 and 10.11: concrete DDH and Multi-DDH context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. Exact Per-Activation Call Budgets -/

/-- Closed per-activation call budget `2 * (κ + orderBits) + 3` for `dhSim` and `dhMultiSim`. -/
@[expose] def dhSimBound (κ orderBits : ℕ) : ℕ :=
  2 * (κ + orderBits) + 3

private theorem dhResolveExps_isQueryBounded (F : DecodablePrimeOrderGroupFamily)
    {orderBits : ℕ} (hord : ∀ d : F.Desc, (encNat (F.order d)).length ≤ orderBits)
    (κ : ℕ) (d : F.Desc) (exps : Option DhExps) :
    (dhResolveExps F κ d exps).IsQueryBounded (2 * (κ + orderBits)) := by
  cases exps with
  | some e => exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
  | none =>
    have hs : (F.sampleExp κ d).IsQueryBounded (κ + orderBits) :=
      (F.sampleExp_isQueryBounded κ d).mono (Nat.add_le_add_left (hord d) κ)
    exact (hs.bind fun _ => hs.bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)

private theorem uniformKey_isQueryBounded (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) :
    (uniformKey F d).IsQueryBounded 1 := by
  dsimp only [uniformKey, ProbComp.uniform, bind, pure]
  exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)).bind
    fun _ => OracleComp.IsCostBounded.pure _ 0

private theorem isBounded_fauthDuplex (dom : ℕ → List Bool → Bool) (κ : ℕ) (C : Finset (Fin 2)) :
    ((fauthDuplex dom).toProtocol κ C).IsBounded 0 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 0, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | b <;> exact OracleComp.IsCostBounded.pure _ 0

private theorem isBounded_fauthDuplex_multiSession (dom : ℕ → List Bool → Bool) (SID : Type)
    [DecidableEq SID] (κ : ℕ) (C : Finset (Fin 2)) :
    (IdealFunctionality.multiSessionProtocol SID (fauthDuplex dom) κ C).IsBounded 0 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 0, fun q s => ?_⟩
  rcases q with ⟨i, ⟨sid, x⟩⟩ | ⟨sid, b⟩ <;>
    dsimp only [IdealFunctionality.multiSessionProtocol, lazySessionStep, fauthDuplex,
      StateT.run] <;>
    cases s sid <;>
    exact OracleComp.IsCostBounded.pure _ 0

/-- Compiled multi-session simulator call budget: for any `qA`-bounded adversary `A`,
`compSim (dhMultiSim F SID) A` makes at most `ucCompSimBound (dhSimBound κ orderBits) qA` calls
per activation, independent of `SID`. -/
theorem compSim_dhMultiSim_isBounded (F : DecodablePrimeOrderGroupFamily) {orderBits : ℕ}
    (hord : ∀ d : F.Desc, (encNat (F.order d)).length ≤ orderBits)
    (SID : Type) [DecidableEq SID] {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR)
    {κ qA : ℕ} {C : Finset (Fin 2)} (hA : (A κ C).IsBounded qA) :
    ((compSim (dhMultiSim F SID) A) κ C).IsBounded (ucCompSimBound (dhSimBound κ orderBits) qA) :=
  hA.comp (dhMultiSim_isBounded F hord SID κ C)

/-- Per-activation call budget of `(fkeGroup F gen).toProtocol`: at most `qGen + 1` calls (one
`gen κ` draw plus one `uniformKey` draw at `init` when `C = ∅`). -/
theorem fkeGroup_isBounded (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    {κ qGen : ℕ} (hGen : (gen κ).IsQueryBounded qGen) (C : Finset (Fin 2)) :
    ((fkeGroup F gen).toProtocol κ C).IsBounded (qGen + 1) := by
  refine ⟨?_, fun q s => ?_⟩
  · refine hGen.bind fun d => ?_
    split_ifs
    · exact (uniformKey_isQueryBounded F d).bind fun _ => OracleComp.IsCostBounded.pure _ 0
    · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 1)
  · rcases q with ⟨i, x⟩ | b <;>
      exact (Machine.isQueryBounded_sample (OracleComp.IsCostBounded.pure _ 0)).mono
        (Nat.zero_le _)

private theorem isBounded_corruptRouter_zero {n : ℕ} {In Out NetQ NetR : Type}
    (C : Finset (Fin n)) {P : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR)}
    (hP : P.IsBounded 0) : (corruptRouter C P).IsBounded 0 := by
  refine ⟨hP.1, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | q)
  · dsimp only [corruptRouter]; split_ifs
    · exact OracleComp.IsCostBounded.pure _ 0
    · exact hP.2 (.inl (i, x)) s
  · dsimp only [corruptRouter, routeNet]; split_ifs
    · dsimp only [Functor.map, StateT.map, StateT.run]
      exact ((hP.2 (.inl (i, x)) s).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)
    · exact OracleComp.IsCostBounded.pure _ 0
  · dsimp only [corruptRouter, routeNet, Functor.map, StateT.map, StateT.run]
    exact ((hP.2 (.inr q) s).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-- Per-activation call budget of `dhReal F gen`: at most `max (qGen + 2 * (κ + orderBits)) 2 + 1`
calls per activation whenever `(gen κ).IsQueryBounded qGen`. -/
theorem dhReal_isBounded (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    {orderBits κ qGen : ℕ} (hGen : (gen κ).IsQueryBounded qGen)
    (hord : ∀ d : F.Desc, (encNat (F.order d)).length ≤ orderBits) (C : Finset (Fin 2)) :
    (dhReal F gen κ C).IsBounded (max (qGen + 2 * (κ + orderBits)) 2 + 1) := by
  have hP : (dhProtocol F gen κ C).IsBounded (max (qGen + 2 * (κ + orderBits)) 2) := by
    refine ⟨?_, fun q s => ?_⟩
    · dsimp only [dhProtocol]
      have hbody : ∀ d : F.Desc,
          OracleComp.IsQueryBounded
            (do
              let x0 ← F.sampleExp κ d
              let x1 ← F.sampleExp κ d
              return ({ desc := d, exps := { exp0 := x0 % F.order d, exp1 := x1 % F.order d } } :
                DhState F))
            (2 * (κ + orderBits)) := fun d => by
        have hs : (F.sampleExp κ d).IsQueryBounded (κ + orderBits) :=
          (F.sampleExp_isQueryBounded κ d).mono (Nat.add_le_add_left (hord d) κ)
        exact (hs.bind fun _ => hs.bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)
      exact (hGen.bind hbody).mono (le_max_left _ 2)
    · rcases q with ⟨i, x⟩ | ⟨⟩
      · dsimp only [dhProtocol, StateT.run]
        by_cases hi : i ∈ C
        · simp only [hi, ↓reduceIte]; exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
        · simp only [hi, ↓reduceIte]
          cases x with
          | params => exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
          | key =>
            split_ifs
            · exact ((OracleComp.IsCostBounded.query _).bind fun _ =>
                (OracleComp.IsCostBounded.query _).bind fun _ =>
                  OracleComp.IsCostBounded.pure _ 0).mono (le_max_right _ 2)
            · exact ((OracleComp.IsCostBounded.query _).bind fun _ =>
                OracleComp.IsCostBounded.pure _ 0).mono (by omega)
      · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
  exact ((isBounded_hybridWrap hP).comp
    (isBounded_corruptRouter_zero C (isBounded_fauthDuplex (fun _ _ => true) κ C))).mono (by omega)

/-- Per-activation call budget of `(fkeGroupMulti F gen SID).toProtocol`: at most `max qGen 1`
calls per activation, independent of both `orderBits` and `SID`. -/
theorem fkeGroupMulti_isBounded (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (SID : Type) [DecidableEq SID] {κ qGen : ℕ} (hGen : (gen κ).IsQueryBounded qGen)
    (C : Finset (Fin 2)) :
    ((fkeGroupMulti F gen SID).toProtocol κ C).IsBounded (max qGen 1) := by
  refine ⟨(hGen.bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (le_max_left qGen 1),
    fun q s => ?_⟩
  rcases q with ⟨i, req⟩ | b
  · dsimp only [IdealFunctionality.toProtocol, fkeGroupMulti, KeGroupMultiState.input, StateT.run,
      KeGroupMultiState.resolveKey]
    cases req.input with
    | params =>
      exact (Machine.isQueryBounded_sample (OracleComp.IsCostBounded.pure _ 0)).mono
        (Nat.zero_le _)
    | key =>
      split_ifs
      · exact (Machine.isQueryBounded_sample
          (((uniformKey_isQueryBounded F s.desc).bind fun _ =>
            OracleComp.IsCostBounded.pure _ 0).bind fun _ =>
              OracleComp.IsCostBounded.pure _ 0)).mono (le_max_right qGen 1)
      · exact (Machine.isQueryBounded_sample (OracleComp.IsCostBounded.pure _ 0)).mono
          (Nat.zero_le _)
  · exact (Machine.isQueryBounded_sample (OracleComp.IsCostBounded.pure _ 0)).mono (Nat.zero_le _)

/-- Initialization call budget of `dhMultiReal F gen SID`: at most `qGen` calls whenever
`(gen κ).IsQueryBounded qGen`, independent of `orderBits` and `SID`. -/
theorem dhMultiReal_init_isQueryBounded (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (SID : Type) [DecidableEq SID] {κ qGen : ℕ}
    (hGen : (gen κ).IsQueryBounded qGen) (C : Finset (Fin 2)) :
    ((dhMultiReal F gen SID κ C).init).IsQueryBounded qGen := by
  dsimp only [dhMultiReal, compose, dhMultiProtocol, hybridWrap, Machine.comp,
    IdealFunctionality.multiSessionProtocol]
  exact ((hGen.bind fun _ => OracleComp.IsCostBounded.pure _ 0).bind fun _ =>
    OracleComp.IsCostBounded.pure _ 0).mono (by simp)

/-- Per-activation call budget of `dhMultiReal F gen SID` on every state with `s.1.secParam = κ`:
at most `dhSimBound κ orderBits = 2 * (κ + orderBits) + 3` calls, independent of `SID`. -/
theorem dhMultiReal_handle_isQueryBounded_of_secParam (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (SID : Type) [DecidableEq SID] {orderBits κ : ℕ}
    (hord : ∀ d : F.Desc, (encNat (F.order d)).length ≤ orderBits) (C : Finset (Fin 2))
    (q : (Fin 2 × SubSessionInput SID KeGroupInput) ⊕ DhMultiNetQ SID)
    (s : (dhMultiReal F gen SID κ C).State) (hs : s.1.secParam = κ) :
    OracleComp.IsQueryBounded (((dhMultiReal F gen SID κ C).handle q).run s)
      (dhSimBound κ orderBits) := by
  have hP : ∀ (q0 : (Fin 2 × SubSessionInput SID KeGroupInput) ⊕ Unit)
      (sm : (dhMultiProtocol F gen SID κ C).State), sm.secParam = κ →
      OracleComp.IsQueryBounded (((dhMultiProtocol F gen SID κ C).handle q0).run sm)
        (2 * (κ + orderBits) + 2) := by
    intro q0 sm hsm
    rcases q0 with ⟨i, req⟩ | ⟨⟩
    · dsimp only [dhMultiProtocol, StateT.run]
      by_cases hi : i ∈ C
      · simp only [hi, ↓reduceIte]; exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
      · simp only [hi, ↓reduceIte]
        cases req.input with
        | params => exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
        | key =>
          dsimp only [dhMultiKeyStep]
          have hres : (dhResolveExps F sm.secParam sm.desc
              ((assocGet sm.sessions req.ssid).getD { }).exps).IsQueryBounded
              (2 * (κ + orderBits)) :=
            hsm ▸ dhResolveExps_isQueryBounded F hord sm.secParam sm.desc _
          refine (Machine.isQueryBounded_sample hres).bind fun _ => ?_
          split_ifs
          · exact ((OracleComp.IsCostBounded.query _).bind fun _ =>
              (OracleComp.IsCostBounded.query _).bind fun _ =>
                OracleComp.IsCostBounded.pure _ 0).mono (by omega)
          · exact ((OracleComp.IsCostBounded.query _).bind fun _ =>
              OracleComp.IsCostBounded.pure _ 0).mono (by omega)
    · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
  rcases s with ⟨sm, auths⟩
  have hAuth := isBounded_corruptRouter_zero C
    (isBounded_fauthDuplex_multiSession (fun _ _ => true) SID κ C)
  rcases q with ⟨i, req⟩ | (⟨⟩ | a) <;>
    dsimp only [dhMultiReal, compose, Machine.comp, StateT.run]
  · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
    have hq : OracleComp.IsQueryBounded
        ((hybridWrap (dhMultiProtocol F gen SID κ C)).handle (.inl (i, req)) |>.run sm)
        (2 * (κ + orderBits) + 2) :=
      isQueryBounded_liftParty (hP (.inl (i, req)) sm hs)
    exact (Machine.isQueryBounded_runFrom hAuth hq auths).mono (by simp [dhSimBound])
  · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
    have hq : OracleComp.IsQueryBounded
        ((hybridWrap (dhMultiProtocol F gen SID κ C)).handle (.inr (.inl ())) |>.run sm)
        (2 * (κ + orderBits) + 2) := by
      dsimp only [hybridWrap, hybridWrapWith, Functor.map, StateT.map, StateT.run]
      exact isQueryBounded_liftParty ((hP (.inr ()) sm hs).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0)
    exact (Machine.isQueryBounded_runFrom hAuth hq auths).mono (by simp [dhSimBound])
  · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
    have hq : OracleComp.IsQueryBounded
        ((hybridWrap (dhMultiProtocol F gen SID κ C)).handle (.inr (.inr a)) |>.run sm) 1 := by
      dsimp only [hybridWrap, hybridWrapWith, queryAdv]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
    exact (Machine.isQueryBounded_runFrom hAuth hq auths).mono (by simp [dhSimBound])

/-! ### 2. Unified All-`C` Multi-Session Bounds and `composeMulti` Comparison -/

/-- Conditional all-`C` concrete general-adversary DDH transfer helper for `dhMultiReal`.
Unifies `C.Nonempty` (`0` error) and `C = ∅` (factor-`1` DDH loss), pairing
`compSim (dhMultiSim F SID) A` with session-independent simulator budget `dhSimBound κ orderBits`
via `compSim_dhMultiSim_isBounded`. -/
theorem dhMulti_all_indistinguishableWithin_of_ddh_of_reduction_within
    {UCRes DDHRes : Type*} (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (SID : Type) [DecidableEq SID] {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR)
    {qA : ℕ → ℕ} (hA : ∀ κ C, (A κ C).IsBounded (qA κ))
    {WithinUC : ℕ → UCRes → UCTest 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      AdvQ AdvR → Prop}
    {WithinDDH : ℕ → DDHRes → F.toPrimeOrderGroupFamily.DDHDistinguisher → Prop}
    {εDDH : ℕ → DDHRes → NNReal} (qZ : ℕ → UCRes → ℕ) (mapRes : ℕ → UCRes → DDHRes)
    (hQ : ∀ κ r test, WithinUC κ r test → test.corrupted = ∅ → ucWithinCalls κ (qZ κ r) test)
    (hDDH : Game.IndistinguishableWithin
      (F.toPrimeOrderGroupFamily.ddhRealGame fun n => (gen n).eval)
      (F.toPrimeOrderGroupFamily.ddhRandomGame fun n => (gen n).eval) WithinDDH εDDH)
    (hMap : ∀ κ r test, WithinUC κ r test → test.corrupted = ∅ →
      WithinDDH κ (mapRes κ r)
        (dhMultiDistinguisherOfQueryBounded F SID (fun _ => ucAbsorbBound (qZ κ r) (qA κ))
          A test.env test.aux)) :
    Game.IndistinguishableWithin
      (ucGame (dhMultiReal F gen SID) A)
      (ucGame (fkeGroupMulti F gen SID).toProtocol (compSim (dhMultiSim F SID) A))
      WithinUC fun κ r =>
        εDDH κ (mapRes κ r) + (∑' d : F.Desc, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
          10 * (ucAbsorbBound (qZ κ r) (qA κ) + 1 : ℝ≥0) / 2 ^ κ := by
  intro κ r test hW
  rcases test.corrupted.eq_empty_or_nonempty with _ | hNE
  · exact dhMulti_indistinguishableWithin_of_ddh_of_reduction_within F gen SID A (fun κ => hA κ ∅)
      qZ mapRes hQ hDDH hMap κ r test hW
  · exact le_trans (dhMulti_corrupt_indistinguishableWithin F gen SID A (Resource := UCRes)
      κ r test hNE) bot_le

/-- Conditional independent-session `composeMulti` concrete dummy-adversary DDH transfer step
(`m` independent copies of `dhReal F gen` inside `ρ`). Yields simulator call budget
`ucMultiSimBound m (dhSimBound κ orderBits) = m * (2 * (κ + orderBits) + 3) + 1` and linear-`m`
DDH loss `m * (εDDH + 4 / 2 ^ κ)`, contrasting with shared-setup `dhMultiReal`'s `O(1)` simulator
budget and factor-`1` DDH loss. -/
theorem dhComposeMulti_dummy_indistinguishableWithin_of_ddh_of_reduction_within
    {m : ℕ} {In Out NetQ NetR DDHRes : Type}
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (ρ : MultiHybridProtocol m 2 In Out NetQ NetR KeGroupInput (F.Desc ⊕ List Bool))
    {qρ qGen : ℕ → ℕ} {orderBits : ℕ}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (hGen : ∀ κ, (gen κ).IsQueryBounded (qGen κ))
    (hord : ∀ d : F.Desc, (encNat (F.order d)).length ≤ orderBits)
    {WithinDDH : ℕ → DDHRes → F.toPrimeOrderGroupFamily.DDHDistinguisher → Prop}
    {εDDH : ℕ → DDHRes → NNReal} (mapRes : ℕ → ℕ → DDHRes)
    (hDDH : Game.IndistinguishableWithin
      (F.toPrimeOrderGroupFamily.ddhRealGame fun n => (gen n).eval)
      (F.toPrimeOrderGroupFamily.ddhRandomGame fun n => (gen n).eval) WithinDDH εDDH)
    (hMap : ∀ κ r test, ucWithinCalls κ r test → test.corrupted = ∅ →
      WithinDDH κ (mapRes κ r)
        (dhDistinguisher F (dummyAdversary 2 DhRealQ (DhRealR F)) test.env test.aux)) :
    (∀ κ C,
      ((multiHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        fun _ : Fin m => dhSim F) κ C).IsBounded (ucMultiSimBound m (dhSimBound κ orderBits))) ∧
    Game.IndistinguishableWithin
      (ucDummyGame (composeMulti ρ (dhReal F gen)))
      (ucGame (composeMulti ρ (fkeGroup F gen).toProtocol) (multiHybridSim fun _ => dhSim F))
      ucWithinCalls fun κ qZ =>
        (m : ℝ≥0) * (εDDH κ (mapRes κ
          (ucSessionHopBound m qZ (qρ κ) (max (qGen κ + 2 * (κ + orderBits)) 2 + 1)
            (qGen κ + 1) (dhSimBound κ orderBits))) + 4 / 2 ^ κ) :=
  composeMulti_dummy_indistinguishableWithin hρ
    (fun κ C => dhReal_isBounded F gen (hGen κ) hord C)
    (fun κ C => fkeGroup_isBounded F gen (hGen κ) C)
    (fun κ C => dhSim_isBounded F hord κ C)
    (dh_dummy_indistinguishableWithin_of_ddh_of_reduction_within F gen mapRes hDDH hMap)

/-- Conditional independent-session `composeMulti` concrete general-adversary DDH transfer step
(`m` independent copies of `dhReal F gen` inside `ρ` with adversary `A` of budget `qA`). -/
theorem dhComposeMulti_indistinguishableWithin_of_ddh_of_reduction_within
    {m : ℕ} {In Out NetQ NetR AdvQ AdvR DDHRes : Type}
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (ρ : MultiHybridProtocol m 2 In Out NetQ NetR KeGroupInput (F.Desc ⊕ List Bool))
    {qρ qGen qA : ℕ → ℕ} {orderBits : ℕ}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (hGen : ∀ κ, (gen κ).IsQueryBounded (qGen κ))
    (hord : ∀ d : F.Desc, (encNat (F.order d)).length ≤ orderBits)
    (A : ExecAdversary 2 In Out
      (MultiNetQ m NetQ (RoutedNetQ 2 KeGroupInput DhNetQ))
      (NetR ⊕ RoutedNetR (F.Desc ⊕ List Bool) (DhNetR F)) AdvQ AdvR)
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ))
    {WithinDDH : ℕ → DDHRes → F.toPrimeOrderGroupFamily.DDHDistinguisher → Prop}
    {εDDH : ℕ → DDHRes → NNReal} (mapRes : ℕ → ℕ → DDHRes)
    (hDDH : Game.IndistinguishableWithin
      (F.toPrimeOrderGroupFamily.ddhRealGame fun n => (gen n).eval)
      (F.toPrimeOrderGroupFamily.ddhRandomGame fun n => (gen n).eval) WithinDDH εDDH)
    (hMap : ∀ κ r test, ucWithinCalls κ r test → test.corrupted = ∅ →
      WithinDDH κ (mapRes κ r)
        (dhDistinguisher F (dummyAdversary 2 DhRealQ (DhRealR F)) test.env test.aux)) :
    let S_out := compSim (multiHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      fun _ : Fin m => dhSim F) A
    (∀ κ C, (S_out κ C).IsBounded
      (ucCompSimBound (ucMultiSimBound m (dhSimBound κ orderBits)) (qA κ))) ∧
    Game.IndistinguishableWithin
      (ucGame (composeMulti ρ (dhReal F gen)) A)
      (ucGame (composeMulti ρ (fkeGroup F gen).toProtocol) S_out)
      ucWithinCalls fun κ qZ =>
        (m : ℝ≥0) * (εDDH κ (mapRes κ
          (ucSessionHopBound m (ucAbsorbBound qZ (qA κ)) (qρ κ)
            (max (qGen κ + 2 * (κ + orderBits)) 2 + 1) (qGen κ + 1)
            (dhSimBound κ orderBits))) + 4 / 2 ^ κ) :=
  composeMulti_indistinguishableWithin hρ
    (fun κ C => dhReal_isBounded F gen (hGen κ) hord C)
    (fun κ C => fkeGroup_isBounded F gen (hGen κ) C)
    (fun κ C => dhSim_isBounded F hord κ C)
    (dh_dummy_indistinguishableWithin_of_ddh_of_reduction_within F gen mapRes hDDH hMap)
    A hA

/-! ### 3. Runtime-Aware Concrete UC Security (`RuntimeBudget`) -/

/-- Wire reply bit-length cap `max (descBits + 3) (elemBits + 4)` sufficient for every honest
(`C = ∅`) reply on both `keGroupMultiPartyPort` and `dhMultiRealNetPort` when every generated
group description has `(F.encDesc d).length ≤ descBits` and every encoded element has
`(F.encode d x).length ≤ elemBits`. -/
@[expose] def dhMultiDummyReplyCap (descBits elemBits : ℕ) : ℕ :=
  max (descBits + 3) (elemBits + 4)

/-- `RuntimeBudget`-parameterized real-world concrete UC profile for `dhMultiReal`. -/
@[expose] def dhMultiConcreteSource (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (minCap : ℕ → ℕ) :
    Computational.ConcreteProfile 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (keGroupMultiPartyPort F descDecoder sidDecoder) control
    (dhMultiSource F descDecoder sidDecoder control) minCap

/-- Corrupted-session (`C.Nonempty`) sub-profile of `dhMultiConcreteSource`. -/
@[expose] def dhMultiCorruptConcreteSource (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (minCap : ℕ → ℕ) :
    Computational.ConcreteProfile 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR Computational.RuntimeBudget :=
  { dhMultiConcreteSource F descDecoder sidDecoder control minCap with
    tester := fun κ b A C Z draw =>
      C.Nonempty ∧
        (dhMultiConcreteSource F descDecoder sidDecoder control minCap).tester κ b A C Z draw }

/-- `RuntimeBudget`-parameterized ideal-world concrete UC profile for `fkeGroupMulti`. -/
@[expose] def dhMultiConcreteTarget (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (minCap : ℕ → ℕ) :
    Computational.ConcreteProfile 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (KeMultiBackdoor SID) (KeGroupStatus F) AdvQ AdvR Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (keGroupMultiPartyPort F descDecoder sidDecoder) control
    (dhMultiTarget F descDecoder sidDecoder AdvQ AdvR) minCap

/-- Unconditional `0`-error corrupted (`C.Nonempty`) `ConcreteWitness` for `dummyAdversary` and
`dhMultiSim` over `RuntimeBudget` (no DDH or reduction-mapping assumptions). -/
theorem dhMulti_corrupt_dummy_concreteWitness (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (gen : ℕ → ProbComp F.Desc) {minCap₁ minCap₂ : ℕ → ℕ}
    (hcap : ∀ κ, minCap₂ κ ≤ minCap₁ κ) :
    Computational.ConcreteWitness
      (dhMultiCorruptConcreteSource F descDecoder sidDecoder
        (dhMultiRealNetPort F descDecoder sidDecoder) minCap₁)
      (dhMultiConcreteTarget F descDecoder sidDecoder
        (dhMultiRealNetPort F descDecoder sidDecoder) minCap₂)
      (dhMultiReal F gen SID) (fkeGroupMulti F gen SID).toProtocol
      (dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F)) (dhMultiSim F SID)
      (fun _ b => b) (fun _ _ => 0) where
  eligible := ⟨isPPT_dhMultiSim F descDecoder sidDecoder, trivial⟩
  carry κ _ _ _ _ hT := ⟨trivial, (hcap κ).trans hT.2.2.1, hT.2.2.2⟩
  bound κ _ C Z draw hT := by
    have heq :
        Computational.sampled (exec (dhMultiReal F gen SID)
          (dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F)) C Z) draw κ =
        Computational.sampled (exec (fkeGroupMulti F gen SID).toProtocol (dhMultiSim F SID) C Z)
          draw κ := by
      unfold Computational.sampled
      congr 1; funext aux
      simpa only [exec_compSim, absorbAdversary_dummy] using
        eval_exec_dhMulti_eq_of_nonempty F gen C hT.1
          (dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F)) Z κ aux
    rw [heq, Game.advantage_self]

/-- Unconditional `0`-error corrupted (`C.Nonempty`) `ConcreteWitness` for any
`DhMultiAdversaryAdmissible` adversary `A` and compiled simulator `compSim (dhMultiSim F SID) A`
over `RuntimeBudget` (no DDH or reduction-mapping assumptions). -/
theorem dhMulti_corrupt_concreteWitness (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (gen : ℕ → ProbComp F.Desc) {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR) {minCap₁ minCap₂ : ℕ → ℕ} (hcap : ∀ κ, minCap₂ κ ≤ minCap₁ κ)
    (A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR)
    (hA : (dhMultiSource F descDecoder sidDecoder control).adversary A) :
    Computational.ConcreteWitness
      (dhMultiCorruptConcreteSource F descDecoder sidDecoder control minCap₁)
      (dhMultiConcreteTarget F descDecoder sidDecoder control minCap₂)
      (dhMultiReal F gen SID) (fkeGroupMulti F gen SID).toProtocol
      A (compSim (dhMultiSim F SID) A) (fun _ b => b) (fun _ _ => 0) where
  eligible := ⟨isPPT_compSim_dhMultiSim F descDecoder sidDecoder hA, trivial⟩
  carry κ _ _ _ _ hT := ⟨trivial, (hcap κ).trans hT.2.2.1, hT.2.2.2⟩
  bound κ _ C Z draw hT := by
    have heq :
        Computational.sampled (exec (dhMultiReal F gen SID) A C Z) draw κ =
        Computational.sampled
          (exec (fkeGroupMulti F gen SID).toProtocol (compSim (dhMultiSim F SID) A) C Z)
          draw κ := by
      unfold Computational.sampled
      congr 1; funext aux
      exact eval_exec_dhMulti_eq_of_nonempty F gen C hT.1 A Z κ aux
    rw [heq, Game.advantage_self]

/-- Unconditional `0`-error corrupted (`C.Nonempty`) `ConcreteEmulates` over `RuntimeBudget`
(no DDH or reduction-mapping assumptions). -/
theorem dhMulti_corrupt_concreteEmulates (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (gen : ℕ → ProbComp F.Desc) {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR) {minCap₁ minCap₂ : ℕ → ℕ} (hcap : ∀ κ, minCap₂ κ ≤ minCap₁ κ) :
    Computational.ConcreteEmulates
      (dhMultiCorruptConcreteSource F descDecoder sidDecoder control minCap₁)
      (dhMultiConcreteTarget F descDecoder sidDecoder control minCap₂)
      (dhMultiReal F gen SID) (fkeGroupMulti F gen SID).toProtocol
      (fun _ b => b) (fun _ _ => 0) :=
  fun A hA => ⟨compSim (dhMultiSim F SID) A,
    dhMulti_corrupt_concreteWitness F descDecoder sidDecoder gen control hcap A
      (by simpa [dhMultiCorruptConcreteSource, dhMultiConcreteSource,
        Computational.ConcreteProfile.ofRuntime] using hA.2)⟩

/-! #### All-honest (`C = ∅`) wire-reply invariants and runtime-to-query extraction -/

private theorem length_keGroupMultiPartyPort_reply_le (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) {descBits elemBits : ℕ} (d : F.Desc)
    (hd : (F.encDesc d).length ≤ descBits)
    (hx : ∀ x : F.Carrier d, (F.encode d x).length ≤ elemBits)
    (r : Option (F.Desc ⊕ List Bool))
    (hrd : ∀ d', r = some (.inl d') → d' = d)
    (hrk : ∀ k, r = some (.inr k) → ∃ x : F.Carrier d, k = F.encode d x) :
    ((keGroupMultiPartyPort F descDecoder sidDecoder).reply r).length ≤
      dhMultiDummyReplyCap descBits elemBits := by
  have hle : ∀ n, n ≤ max (descBits + 3) (elemBits + 4) →
      n ≤ dhMultiDummyReplyCap descBits elemBits := fun _ h => h
  rcases r with _ | (d' | k)
  · exact hle _ (by
      enc_len [keGroupMultiPartyPort_reply, keGroupPartyPort_reply])
  · obtain rfl := hrd d' rfl
    exact hle _ (by
      enc_len [keGroupMultiPartyPort_reply, keGroupPartyPort_reply])
  · obtain ⟨x, rfl⟩ := hrk k rfl
    have hkx := hx x
    exact hle _ (by
      enc_len [keGroupMultiPartyPort_reply, keGroupPartyPort_reply])

private theorem length_dhMultiRealNetPort_reply_le (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) {descBits elemBits : ℕ} (d : F.Desc)
    (hd : (F.encDesc d).length ≤ descBits)
    (hx : ∀ x : F.Carrier d, (F.encode d x).length ≤ elemBits)
    (r : DhMultiRealR F)
    (hrP : ∀ r', r = .inl r' → r' = none)
    (hrD : ∀ d', r = .inr (.inl (some d')) → d' = d)
    (hrU : ∀ r', r = .inr (.inr (.inl r')) → r' = none)
    (hrW : ∀ w, r = .inr (.inr (.inr (some w))) → ∃ x : F.Carrier d, w = F.encode d x) :
    ((dhMultiRealNetPort F descDecoder sidDecoder).reply r).length ≤
      dhMultiDummyReplyCap descBits elemBits := by
  have hle : ∀ n, n ≤ max (descBits + 3) (elemBits + 4) →
      n ≤ dhMultiDummyReplyCap descBits elemBits := fun _ h => h
  rcases r with rP | (oD | (rU | rW'))
  · obtain rfl := hrP rP rfl
    exact hle _ (by
      enc_len [WordPort.sum, keGroupMultiPartyPort_reply, keGroupPartyPort_reply])
  · rcases oD with _ | d'
    · exact hle _ (by
        enc_len [WordPort.sum, dhMultiRawNetPort_reply, duplexMultiNetPort_reply,
          duplexNetPort, duplexPartyPort_reply, duplexBackdoorPort_reply,
          duplexMultiPartyPort, duplexMultiBackdoorPort, WordPort.party,
          subSessionInputPort, subSessionBackdoorPort])
    · obtain rfl := hrD d' rfl
      exact hle _ (by
        enc_len [WordPort.sum, dhMultiRawNetPort_reply, duplexMultiNetPort_reply,
          duplexNetPort, duplexPartyPort_reply, duplexBackdoorPort_reply,
          duplexMultiPartyPort, duplexMultiBackdoorPort, WordPort.party,
          subSessionInputPort, subSessionBackdoorPort])
  · obtain rfl := hrU rU rfl
    exact hle _ (by
      enc_len [WordPort.sum, dhMultiRawNetPort_reply, duplexMultiNetPort_reply,
        duplexNetPort, duplexPartyPort_reply, duplexBackdoorPort_reply,
        duplexMultiPartyPort, duplexMultiBackdoorPort, WordPort.party,
        subSessionInputPort, subSessionBackdoorPort])
  · rcases rW' with _ | w
    · exact hle _ (by
        enc_len [WordPort.sum, dhMultiRawNetPort_reply, duplexMultiNetPort_reply,
          duplexNetPort, duplexPartyPort_reply, duplexBackdoorPort_reply,
          duplexMultiPartyPort, duplexMultiBackdoorPort, WordPort.party,
          subSessionInputPort, subSessionBackdoorPort])
    · obtain ⟨x, rfl⟩ := hrW w rfl
      have hwx := hx x
      exact hle _ (by
        enc_len [WordPort.sum, dhMultiRawNetPort_reply, duplexMultiNetPort_reply,
          duplexNetPort, duplexPartyPort_reply, duplexBackdoorPort_reply,
          duplexMultiPartyPort, duplexMultiBackdoorPort, WordPort.party,
          subSessionInputPort, subSessionBackdoorPort])

private def DhRealMsgInv (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (SID : Type) (κ : ℕ) (s : DhMultiState F SID × (SID → Option DuplexState)) : Prop :=
  s.1.desc ∈ (gen κ).eval.support ∧
    ∀ sid dpx, s.2 sid = some dpx → ∀ i m, (dpx.get i).msg = some m →
      ∃ x : F.Carrier s.1.desc, m = F.encode s.1.desc x

private theorem dhRealMsgInv_init (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (SID : Type) [DecidableEq SID] (κ : ℕ) (s : (dhMultiRealMachine F gen SID κ ∅).State)
    (hs : s ∈ (dhMultiRealMachine F gen SID κ ∅).init.eval.support) :
    DhRealMsgInv F gen SID κ s := by
  have hinit : (dhMultiRealMachine F gen SID κ ∅).init =
      gen κ >>= fun d => pure ({ secParam := κ, desc := d }, fun _ => none) := by
    uc_norm [dhMultiRealMachine, corruptRouter, dhMultiReal, compose, dhMultiProtocol,
      hybridWrap, Machine.comp, IdealFunctionality.multiSessionProtocol]
  erw [hinit, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hs
  obtain ⟨d, hd, hpd⟩ := hs
  erw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hpd
  subst hpd
  exact ⟨hd, fun _ _ h => by cases h⟩

private theorem dhRealMsgInv_step_party (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID]
    {encSID : SID ↪ List Bool} (sidDecoder : Decoder encSID)
    {descBits elemBits : ℕ} (κ : ℕ)
    (hDesc : ∀ d ∈ (gen κ).eval.support, (F.encDesc d).length ≤ descBits)
    (hElem : ∀ d ∈ (gen κ).eval.support, ∀ x : F.Carrier d, (F.encode d x).length ≤ elemBits)
    (i : Fin 2) (req : SubSessionInput SID KeGroupInput)
    (s : (dhMultiRealMachine F gen SID κ ∅).State) (hs : DhRealMsgInv F gen SID κ s)
    (r : Option (F.Desc ⊕ List Bool)) (s' : (dhMultiRealMachine F gen SID κ ∅).State)
    (hr : (r, s') ∈ (Machine.closeEval
      (((dhMultiRealMachine F gen SID κ ∅).handle (.inl (i, req))).run s)).support) :
    ((keGroupMultiPartyPort F descDecoder sidDecoder).reply r).length ≤
        dhMultiDummyReplyCap descBits elemBits ∧
      DhRealMsgInv F gen SID κ s' := by
  rcases s with ⟨sm, auths⟩
  change DhMultiState F SID at sm
  change (SID → Option DuplexState) at auths
  have hnot : i ∉ (∅ : Finset (Fin 2)) := Finset.notMem_empty i
  rcases req with ⟨ssid, inp⟩
  cases inp with
  | params =>
    have hrun := dhMultiRealMachine_handle_inl_params F gen κ ∅ hnot ssid (sm, auths)
    erw [hrun, Machine.closeEval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨length_keGroupMultiPartyPort_reply_le F descDecoder sidDecoder sm.desc (hDesc _ hs.1)
      (hElem _ hs.1) _ (fun _ h => (Option.some.inj h |> Sum.inl.inj).symm)
      (fun _ h => by cases h), hs⟩
  | key =>
    rcases s' with ⟨sm', auths'⟩
    change DhMultiState F SID at sm'; change (SID → Option DuplexState) at auths'
    erw [dhMultiRealMachine_handle_inl_key F gen κ ∅ hnot ssid sm auths,
      PMF.mem_support_map_iff] at hr
    obtain ⟨e, _, heq⟩ := hr
    dsimp only [dhMultiRealKeyStep] at heq
    obtain ⟨rfl, hst⟩ := Prod.mk.inj heq; obtain ⟨hsm, hauth⟩ := Prod.mk.inj hst
    refine ⟨length_keGroupMultiPartyPort_reply_le F descDecoder sidDecoder sm.desc (hDesc _ hs.1)
      (hElem _ hs.1) _
      (fun _ h => by simp only [Functor.map, Option.map] at h; split at h <;> cases h) ?_,
      ⟨by rw [← hsm]; exact hs.1, fun sid' dpx hdpx j m hm => ?_⟩⟩
    · intro k hk
      dsimp only [Functor.map] at hk; rw [Option.map_eq_some_iff] at hk
      obtain ⟨k', hk', hk'_eq⟩ := hk; cases Sum.inr.inj hk'_eq
      split_ifs at hk' <;> (
        rw [Option.bind_eq_some_iff] at hk'; obtain ⟨w, _, hdk⟩ := hk'
        rw [deriveKey_eq_decode, Option.map_eq_some_iff] at hdk
        obtain ⟨peer, _, rfl⟩ := hdk; exact ⟨_, rfl⟩)
    · rw [← hsm]; dsimp only at hdpx; rw [← hauth] at hdpx
      have hmsg_prev : ∀ j' m', (((auths sid').getD { secParam := κ }).get j').msg = some m' →
          ∃ x : F.Carrier sm.desc, m' = F.encode sm.desc x := fun j' m' hm' => by
        cases hcur : auths sid' with
        | none => rw [hcur] at hm'; fin_cases j' <;> cases hm'
        | some d0 => simp only [hcur] at hm'; exact hs.2 sid' d0 hcur j' m' hm'
      by_cases hsid : sid' = ssid
      · subst hsid
        erw [Function.update_self, Option.some.injEq] at hdpx
        have hdpx' : dpx = if !((assocGet sm.sessions sid').getD { }).started i then
            (auths sid' |>.getD { secParam := κ }).set i
              (AuthSlot.submit (fun _ => true) (shareWord F sm.desc (e.get i))
                ((auths sid' |>.getD { secParam := κ }).get i))
          else (auths sid' |>.getD { secParam := κ }) := hdpx.symm
        rw [hdpx'] at hm
        split_ifs at hm
        · by_cases hj : j = i
          · subst hj; simp only [DuplexState.get_set_self, AuthSlot.submit] at hm
            split_ifs at hm
            · dsimp only at hm; rw [Option.some.injEq] at hm; subst hm
              exact ⟨_, shareWord_eq_encode F sm.desc (e.get j)⟩
            · exact hmsg_prev j m hm
          · simp only [DuplexState.get_set_of_ne _ hj] at hm; exact hmsg_prev j m hm
        · exact hmsg_prev j m hm
      · erw [Function.update_of_ne hsid] at hdpx
        exact hs.2 sid' dpx hdpx j m hm

private theorem dhRealMsgInv_step_net_backdoor (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID]
    {encSID : SID ↪ List Bool} (sidDecoder : Decoder encSID)
    {descBits elemBits : ℕ} (κ : ℕ)
    (hDesc : ∀ d ∈ (gen κ).eval.support, (F.encDesc d).length ≤ descBits)
    (hElem : ∀ d ∈ (gen κ).eval.support, ∀ x : F.Carrier d, (F.encode d x).length ≤ elemBits)
    (sm : DhMultiState F SID) (auths : SID → Option DuplexState)
    (hs : DhRealMsgInv F gen SID κ (sm, auths))
    (sid : SID) (bq : DuplexBackdoor) :
    let step := DuplexState.routed (fun _ _ => true) ∅ (.inr bq)
      (auths sid |>.getD { secParam := κ })
    ((dhMultiRealNetPort F descDecoder sidDecoder).reply (.inr (.inr step.1))).length ≤
        dhMultiDummyReplyCap descBits elemBits ∧
      DhRealMsgInv F gen SID κ (sm, Function.update auths sid (some step.2)) := by
  intro step
  cases bq with
  | leak i =>
    refine ⟨length_dhMultiRealNetPort_reply_le F descDecoder sidDecoder sm.desc (hDesc _ hs.1)
      (hElem _ hs.1) _ (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h) ?_, ⟨hs.1, fun sid' dpx hdpx j m hm => ?_⟩⟩
    · intro w hw
      have hweq : (((auths sid).getD { secParam := κ }).get i).msg = some w := by
        simpa [step, DuplexState.routed, routedPure, routeNet, DuplexState.backdoor, StateT.run]
          using Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hw))
      cases hcur : auths sid with
      | none => rw [hcur] at hweq; fin_cases i <;> cases hweq
      | some d0 => simp only [hcur] at hweq; exact hs.2 sid d0 hcur i w hweq
    · by_cases hsid : sid' = sid
      · subst hsid
        dsimp only at hdpx; rw [Function.update_self, Option.some.injEq] at hdpx; subst hdpx
        dsimp only [step] at hm
        cases hcur : auths sid' with
        | none =>
          rw [hcur] at hm
          simp only [DuplexState.routed, routedPure, routeNet, DuplexState.backdoor,
            StateT.run] at hm
          fin_cases j <;> cases hm
        | some d0 =>
          simp only [hcur, DuplexState.routed, routedPure, routeNet, DuplexState.backdoor] at hm
          exact hs.2 sid' d0 hcur j m hm
      · dsimp only at hdpx; rw [Function.update_of_ne hsid] at hdpx
        exact hs.2 sid' dpx hdpx j m hm
  | release i =>
    refine ⟨length_dhMultiRealNetPort_reply_le F descDecoder sidDecoder sm.desc (hDesc _ hs.1)
      (hElem _ hs.1) _ (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h) (fun _ h => by
        dsimp only [step, DuplexState.routed, routedPure, routeNet, DuplexState.backdoor,
          StateT.run, Functor.map, StateT.map] at h
        cases Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))),
      ⟨hs.1, fun sid' dpx hdpx j m hm => ?_⟩⟩
    by_cases hsid : sid' = sid
    · subst hsid
      dsimp only at hdpx; rw [Function.update_self, Option.some.injEq] at hdpx; subst hdpx
      dsimp only [step] at hm
      cases hcur : auths sid' with
      | none =>
        rw [hcur] at hm
        simp only [DuplexState.routed, routedPure, routeNet, DuplexState.backdoor,
          StateT.run, Functor.map, StateT.map] at hm
        fin_cases j <;> fin_cases i <;> cases hm
      | some d0 =>
        simp only [hcur, DuplexState.routed, routedPure, routeNet, DuplexState.backdoor,
          StateT.run, Functor.map, StateT.map] at hm
        have hmsg : (d0.get j).msg = some m := by
          dsimp only [DuplexState.get, DuplexState.set, AuthSlot.release, StateT.mk, StateT.bind,
            StateT.pure, Bind.bind, Pure.pure, Id.run, pure] at hm ⊢
          fin_cases i <;> fin_cases j <;> split_ifs at hm ⊢ <;> simp_all
        exact hs.2 sid' d0 hcur j m hmsg
    · dsimp only at hdpx; rw [Function.update_of_ne hsid] at hdpx
      exact hs.2 sid' dpx hdpx j m hm

private theorem dhRealMsgInv_step_net (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID]
    {encSID : SID ↪ List Bool} (sidDecoder : Decoder encSID)
    {descBits elemBits : ℕ} (κ : ℕ)
    (hDesc : ∀ d ∈ (gen κ).eval.support, (F.encDesc d).length ≤ descBits)
    (hElem : ∀ d ∈ (gen κ).eval.support, ∀ x : F.Carrier d, (F.encode d x).length ≤ elemBits)
    (nq : DhMultiRealQ SID) (s : (dhMultiRealMachine F gen SID κ ∅).State)
    (hs : DhRealMsgInv F gen SID κ s)
    (r : DhMultiRealR F) (s' : (dhMultiRealMachine F gen SID κ ∅).State)
    (hr : (r, s') ∈ (Machine.closeEval
      (((dhMultiRealMachine F gen SID κ ∅).handle (.inr nq)).run s)).support) :
    ((dhMultiRealNetPort F descDecoder sidDecoder).reply r).length ≤
        dhMultiDummyReplyCap descBits elemBits ∧
      DhRealMsgInv F gen SID κ s' := by
  rcases s with ⟨sm, auths⟩
  change DhMultiState F SID at sm
  change (SID → Option DuplexState) at auths
  rcases nq with ⟨i, req⟩ | (⟨⟩ | a)
  · erw [dhMultiRealMachine_handle_inr_inl, Machine.closeEval_pure, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨length_dhMultiRealNetPort_reply_le F descDecoder sidDecoder sm.desc (hDesc _ hs.1)
      (hElem _ hs.1) _ (fun _ h => (Sum.inl.inj h).symm) (fun _ h => by cases h)
      (fun _ h => by cases h) (fun _ h => by cases h), hs⟩
  · erw [dhMultiRealMachine_handle_inr_inr_inl, Machine.closeEval_pure, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨length_dhMultiRealNetPort_reply_le F descDecoder sidDecoder sm.desc (hDesc _ hs.1)
      (hElem _ hs.1) _ (fun _ h => by cases h)
      (fun _ h => (Option.some.inj (Sum.inl.inj (Sum.inr.inj h))).symm)
      (fun _ h => by cases h) (fun _ h => by cases h), hs⟩
  · erw [dhMultiRealMachine_handle_inr_inr_inr] at hr
    rcases a with ⟨i, ⟨sid, x⟩⟩ | ⟨sid, bq⟩
    · simp only [Finset.notMem_empty, ↓reduceIte, PMF.mem_support_pure_iff] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact ⟨length_dhMultiRealNetPort_reply_le F descDecoder sidDecoder sm.desc (hDesc _ hs.1)
        (hElem _ hs.1) _ (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))).symm) (fun _ h => by cases h), hs⟩
    · simp only [PMF.mem_support_pure_iff] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact dhRealMsgInv_step_net_backdoor F descDecoder gen sidDecoder κ hDesc hElem sm auths hs
        sid bq

private def DhIdealMsgInv (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (SID : Type) [DecidableEq SID] (κ : ℕ)
    (s : List (SID × DhSimState) × KeGroupMultiState F SID) : Prop :=
  s.2.desc ∈ (gen κ).eval.support ∧ s.2.secParam = κ ∧ s.2.external = false ∧
    (∀ sid kst, assocGet s.2.sessions sid = some kst → kst.external = false ∧
      ∀ k, kst.key = some k → ∃ x : F.Carrier s.2.desc, k = F.encode s.2.desc x) ∧
    (∀ sid sst, assocGet s.1 sid = some sst → ∀ i m, (sst.auth.get i).msg = some m →
      ∃ x : F.Carrier s.2.desc, m = F.encode s.2.desc x)

private theorem dhIdealMsgInv_init (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (SID : Type) [DecidableEq SID] (κ : ℕ) (s : (dhMultiIdealMachine F gen SID κ ∅).State)
    (hs : s ∈ (dhMultiIdealMachine F gen SID κ ∅).init.eval.support) :
    DhIdealMsgInv F gen SID κ s := by
  have hinit : (dhMultiIdealMachine F gen SID κ ∅).init =
      gen κ >>= fun d => pure ([], { secParam := κ, external := false, desc := d }) := by
    uc_norm [dhMultiIdealMachine, execMachine, liftAdversary, Machine.liftRight, dhMultiSim,
      fkeGroupMulti, IdealFunctionality.toProtocol, Machine.comp, corruptRouter]
  erw [hinit, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hs
  obtain ⟨d, hd, hpd⟩ := hs
  erw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hpd
  subst hpd
  exact ⟨hd, rfl, rfl, fun _ _ h => by simp at h, fun _ _ h => by simp at h⟩

private theorem dhIdealMsgInv_step_party_key_sample (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID]
    {encSID : SID ↪ List Bool} (sidDecoder : Decoder encSID)
    {descBits elemBits : ℕ} (κ : ℕ)
    (hDesc : ∀ d ∈ (gen κ).eval.support, (F.encDesc d).length ≤ descBits)
    (hElem : ∀ d ∈ (gen κ).eval.support, ∀ x : F.Carrier d, (F.encode d x).length ≤ elemBits)
    (i : Fin 2) (ssid : SID) (sim : List (SID × DhSimState)) (ke : KeGroupMultiState F SID)
    (hd : ke.desc ∈ (gen κ).eval.support) (hsec : ke.secParam = κ) (hext : ke.external = false)
    (hk : ∀ sid kst, assocGet ke.sessions sid = some kst → kst.external = false ∧
      ∀ k, kst.key = some k → ∃ x : F.Carrier ke.desc, k = F.encode ke.desc x)
    (hsim : ∀ sid sst, assocGet sim sid = some sst → ∀ i m, (sst.auth.get i).msg = some m →
      ∃ x : F.Carrier ke.desc, m = F.encode ke.desc x)
    (st0 : KeState) (hst0_ext : st0.external = false)
    (r : Option (F.Desc ⊕ List Bool)) (sim' : List (SID × DhSimState))
    (ke' : KeGroupMultiState F SID)
    (hbr : (r, (sim', ke')) ∈ (Machine.closeEval (do
      let ke1 ← ProbOracleComp.sample (spec := OracleSpec.empty) (do
        let k ← uniformKey F ke.desc
        return { st0 with key := some k })
      let (out, ke2) := KeState.input i ke1
      return ((Sum.inr <$> out : Option (F.Desc ⊕ List Bool)),
        (sim, { ke with sessions := assocSet ke.sessions ssid ke2 })))).support) :
    ((keGroupMultiPartyPort F descDecoder sidDecoder).reply r).length ≤
        dhMultiDummyReplyCap descBits elemBits ∧
      DhIdealMsgInv F gen SID κ (sim', ke') := by
  simp only [Machine.closeEval_bind, Machine.closeEval_sample, Machine.closeEval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hbr
  obtain ⟨ke1, hk0, hmk2⟩ := hbr
  obtain ⟨rfl, hst⟩ := Prod.mk.inj hmk2
  obtain ⟨hsim_eq, hke_eq⟩ := Prod.mk.inj hst
  rw [hsim_eq, hke_eq]
  dsimp only [uniformKey] at hk0
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hk0
  obtain ⟨k0, ⟨c, _, rfl⟩, rfl⟩ := hk0
  refine ⟨length_keGroupMultiPartyPort_reply_le F descDecoder sidDecoder ke.desc (hDesc _ hd)
    (hElem _ hd) _ (fun _ h => by simp at h) fun k hkf => ?_,
    hd, hsec, hext, fun sid' kst hkst => ?_, hsim⟩
  · dsimp only [Functor.map] at hkf
    rw [Option.map_eq_some_iff] at hkf
    obtain ⟨k', hk', hk'_eq⟩ := hkf
    cases Sum.inr.inj hk'_eq
    simp only [KeState.input, KeState.setReq] at hk'
    split_ifs at hk' <;>
      exact ⟨c • F.generator ke.desc, (Option.some.inj hk').symm⟩
  · by_cases hsid : sid' = ssid
    · subst hsid; rw [assocGet_assocSet_self] at hkst; obtain rfl := Option.some.inj hkst
      refine ⟨by dsimp [KeState.input, KeState.setReq]; split_ifs <;> exact hst0_ext,
        fun k' hk' => ?_⟩
      dsimp [KeState.input, KeState.setReq] at hk'
      split_ifs at hk' <;>
        exact ⟨c • F.generator ke.desc, (Option.some.inj hk').symm⟩
    · rw [assocGet_assocSet_ne _ hsid] at hkst; exact hk sid' kst hkst

private theorem dhIdealMsgInv_step_party_key_cached (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID]
    {encSID : SID ↪ List Bool} (sidDecoder : Decoder encSID)
    {descBits elemBits : ℕ} (κ : ℕ)
    (hDesc : ∀ d ∈ (gen κ).eval.support, (F.encDesc d).length ≤ descBits)
    (hElem : ∀ d ∈ (gen κ).eval.support, ∀ x : F.Carrier d, (F.encode d x).length ≤ elemBits)
    (i : Fin 2) (ssid : SID)
    (sim : (liftAdversary (n := 2) (In := SubSessionInput SID KeGroupInput)
      (Out := F.Desc ⊕ List Bool) (dhMultiSim F SID κ ∅)).State)
    (ke : (corruptRouter ∅ ((fkeGroupMulti F gen SID).toProtocol κ ∅)).State)
    (hd : ke.desc ∈ (gen κ).eval.support) (hsec : ke.secParam = κ)
    (hk : ∀ sid kst, assocGet ke.sessions sid = some kst →
      kst.external = false ∧ ∀ k, kst.key = some k →
        ∃ x : F.Carrier ke.desc, k = F.encode ke.desc x)
    (hsim : ∀ sid sst, assocGet sim sid = some sst → ∀ i m, (sst.auth.get i).msg = some m →
      ∃ x : F.Carrier ke.desc, m = F.encode ke.desc x)
    (st0 : KeState) (hget : assocGet ke.sessions ssid = some st0) (hst0_ext : st0.external = false)
    (r : Option (F.Desc ⊕ List Bool))
    (ke' : (corruptRouter ∅ ((fkeGroupMulti F gen SID).toProtocol κ ∅)).State)
    (hr1 : r = Sum.inr <$> (KeState.input i st0).1 ∧
      ke' = ({
        secParam := ke.secParam
        external := false
        desc := ke.desc
        sessions := assocSet ke.sessions ssid (KeState.input i st0).2 } :
        KeGroupMultiState F SID)) :
    ((keGroupMultiPartyPort F descDecoder sidDecoder).reply r).length ≤
        dhMultiDummyReplyCap descBits elemBits ∧
      DhIdealMsgInv F gen SID κ (sim, ke') := by
  obtain ⟨rfl, rfl⟩ := hr1
  dsimp only [DhIdealMsgInv]
  refine ⟨length_keGroupMultiPartyPort_reply_le F descDecoder sidDecoder ke.desc (hDesc _ hd)
    (hElem _ hd) _
    (fun _ h => by dsimp only [Functor.map, Option.map] at h; split at h <;> cases h)
    fun k hkf => ?_, hd, hsec, rfl, fun sid' kst hkst => ?_, hsim⟩
  · dsimp only [Functor.map] at hkf; rw [Option.map_eq_some_iff] at hkf
    obtain ⟨k', hk', hk'_eq⟩ := hkf; cases Sum.inr.inj hk'_eq
    simp only [KeState.input, KeState.setReq] at hk'
    split_ifs at hk' <;> first | cases hk' | exact (hk ssid st0 hget).2 _ hk'
  · by_cases hsid : sid' = ssid
    · subst hsid; rw [assocGet_assocSet_self] at hkst; obtain rfl := Option.some.inj hkst
      exact ⟨by dsimp only [KeState.input, KeState.setReq]; split_ifs <;> exact hst0_ext,
        fun k' hk' => (hk _ st0 hget).2 k' (by
          dsimp only [KeState.input, KeState.setReq] at hk'
          split_ifs at hk' <;> exact hk')⟩
    · rw [assocGet_assocSet_ne _ hsid] at hkst; exact hk sid' kst hkst

private theorem dhIdealMsgInv_step_party_key_open (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID]
    {encSID : SID ↪ List Bool} (sidDecoder : Decoder encSID)
    {descBits elemBits : ℕ} (κ : ℕ)
    (hDesc : ∀ d ∈ (gen κ).eval.support, (F.encDesc d).length ≤ descBits)
    (hElem : ∀ d ∈ (gen κ).eval.support, ∀ x : F.Carrier d, (F.encode d x).length ≤ elemBits)
    (i : Fin 2) (ssid : SID)
    (sim : List (SID × DhSimState))
    (ke : KeGroupMultiState F SID)
    (hd : ke.desc ∈ (gen κ).eval.support) (hsec : ke.secParam = κ) (hext : ke.external = false)
    (hk : ∀ sid kst, assocGet ke.sessions sid = some kst →
      kst.external = false ∧ ∀ k, kst.key = some k →
        ∃ x : F.Carrier ke.desc, k = F.encode ke.desc x)
    (hsim : ∀ sid sst, assocGet sim sid = some sst → ∀ i m, (sst.auth.get i).msg = some m →
      ∃ x : F.Carrier ke.desc, m = F.encode ke.desc x)
    (st0 : KeState) (hst0_ext : st0.external = false)
    (r1 : Option (F.Desc ⊕ List Bool))
    (ke1 : KeGroupMultiState F SID)
    (hr1 : (r1, ke1) ∈ (Machine.closeEval
      (ProbOracleComp.sample (spec := OracleSpec.empty) (do
        let x ← (do
          let k ← uniformKey F ke.desc
          pure ({ st0 with key := some k } : KeState))
        pure (Sum.inr <$> (KeState.input i x).1, ({
          secParam := ke.secParam
          external := false
          desc := ke.desc
          sessions := assocSet ke.sessions ssid (KeState.input i x).2 } :
          KeGroupMultiState F SID))))).support) :
    ((keGroupMultiPartyPort F descDecoder sidDecoder).reply r1).length ≤
        dhMultiDummyReplyCap descBits elemBits ∧
      DhIdealMsgInv F gen SID κ (sim, ke1) := by
  erw [Machine.closeEval_sample, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hr1
  rcases hr1 with ⟨k, hk_unif, hk_rest⟩
  erw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hk_rest
  exact dhIdealMsgInv_step_party_key_sample F descDecoder gen sidDecoder κ hDesc hElem i ssid
    sim ke hd hsec hext hk hsim st0 hst0_ext _ sim ke1 (by
      erw [Machine.closeEval_bind, Machine.closeEval_sample, PMF.mem_support_bind_iff]
      refine ⟨k, hk_unif, ?_⟩
      dsimp only
      erw [Machine.closeEval_pure, PMF.mem_support_pure_iff]
      rcases Prod.mk.inj hk_rest with ⟨rfl, rfl⟩
      simp [hext])

private theorem dhIdealMsgInv_step_party (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID]
    {encSID : SID ↪ List Bool} (sidDecoder : Decoder encSID)
    {descBits elemBits : ℕ} (κ : ℕ)
    (hDesc : ∀ d ∈ (gen κ).eval.support, (F.encDesc d).length ≤ descBits)
    (hElem : ∀ d ∈ (gen κ).eval.support, ∀ x : F.Carrier d, (F.encode d x).length ≤ elemBits)
    (i : Fin 2) (req : SubSessionInput SID KeGroupInput)
    (s : (dhMultiIdealMachine F gen SID κ ∅).State) (hs : DhIdealMsgInv F gen SID κ s)
    (r : Option (F.Desc ⊕ List Bool)) (s' : (dhMultiIdealMachine F gen SID κ ∅).State)
    (hr : (r, s') ∈ (Machine.closeEval
      (((dhMultiIdealMachine F gen SID κ ∅).handle (.inl (i, req))).run s)).support) :
    ((keGroupMultiPartyPort F descDecoder sidDecoder).reply r).length ≤
        dhMultiDummyReplyCap descBits elemBits ∧
      DhIdealMsgInv F gen SID κ s' := by
  rcases s with ⟨sim, ke⟩; rcases s' with ⟨sim', ke'⟩
  have hnot : i ∉ (∅ : Finset (Fin 2)) := Finset.notMem_empty i
  rcases req with ⟨ssid, inp⟩
  cases inp with
  | params =>
    erw [dhMultiIdealMachine_handle_inl_params F gen κ ∅ hnot ssid sim ke,
      PMF.mem_support_pure_iff] at hr
    obtain ⟨rfl, hst⟩ := Prod.mk.inj hr; obtain ⟨hsim_eq, hke_eq⟩ := Prod.mk.inj hst
    rw [hsim_eq, hke_eq]
    exact ⟨length_keGroupMultiPartyPort_reply_le F descDecoder sidDecoder ke.desc (hDesc _ hs.1)
      (hElem _ hs.1) _ (fun _ h => (Option.some.inj h |> Sum.inl.inj).symm)
      (fun _ h => by cases h), hs⟩
  | key =>
    erw [execMachine_handle_inl_of_notMem _ _ _ _ hnot, Machine.closeEval_map,
      PMF.mem_support_map_iff] at hr
    obtain ⟨⟨r1, ke1⟩, hr1, hr_eq⟩ := hr
    obtain ⟨rfl, hst⟩ := Prod.mk.inj hr_eq
    dsimp only at hst
    obtain ⟨hsim_eq, hke_eq⟩ := Prod.mk.inj hst
    subst hsim_eq; subst hke_eq
    change List (SID × DhSimState) at sim
    change KeGroupMultiState F SID at ke ke1
    dsimp only [fkeGroupMulti, IdealFunctionality.toProtocol, KeGroupMultiState.input,
      StateT.run, KeGroupMultiState.resolveKey] at hr1
    rcases hs with ⟨hd, hsec, hext, hk, hsim⟩
    dsimp only at hd hsec hext hk hsim
    rw [hext] at hr1
    cases hget : assocGet ke.sessions ssid with
    | none =>
      erw [hget, Option.getD_none, KeGroupMultiState.emptySession, Option.isNone_none,
        Bool.not_false, Bool.true_and] at hr1
      dsimp only at hr1
      simp only [↓reduceIte] at hr1
      exact dhIdealMsgInv_step_party_key_open F descDecoder gen sidDecoder κ hDesc hElem i ssid
        sim ke hd hsec hext hk hsim
        { secParam := ke.secParam, external := ke.external, key := none } hext r1 ke1 hr1
    | some st0 =>
      have hst0_ext := (hk ssid st0 hget).1
      by_cases hkn : st0.key.isNone
      · erw [hget, Option.getD_some, Bool.not_false, Bool.true_and] at hr1
        simp only [hkn, ↓reduceIte] at hr1
        exact dhIdealMsgInv_step_party_key_open F descDecoder gen sidDecoder κ hDesc hElem i ssid
          sim ke hd hsec hext hk hsim st0 hst0_ext r1 ke1 hr1
      · erw [hget, Option.getD_some, Bool.not_false, Bool.true_and] at hr1
        simp only [hkn, Bool.false_eq_true, ↓reduceIte] at hr1
        erw [pure_bind, ProbOracleComp.sample_pure, Machine.closeEval_pure,
          PMF.mem_support_pure_iff, Prod.mk.injEq] at hr1
        exact dhIdealMsgInv_step_party_key_cached F descDecoder gen sidDecoder κ hDesc hElem i
          ssid sim ke hd hsec hk hsim st0 hget hst0_ext r1 ke1 hr1

private theorem dhKeState_backdoor_external_false (dom : ℕ → List Bool → Bool) (b : KeBackdoor)
    (kst : KeState) (hext : kst.external = false) :
    (KeState.backdoor dom b kst).2.external = false ∧
      (KeState.backdoor dom b kst).2.key = kst.key := by
  cases b with
  | status => exact ⟨hext, rfl⟩
  | deliver i =>
    dsimp only [KeState.backdoor, KeState.setOut]
    split_ifs <;> simp [hext]
  | setKey k => simp [KeState.backdoor, hext]

private theorem foldl_keBackdoor_external_false (dom : ℕ → List Bool → Bool)
    (qs : List KeBackdoor) (kst : KeState) (hext : kst.external = false) :
    (qs.foldl (fun s b => (KeState.backdoor dom b s).2) kst).external = false ∧
      (qs.foldl (fun s b => (KeState.backdoor dom b s).2) kst).key = kst.key := by
  induction qs generalizing kst with
  | nil => exact ⟨hext, rfl⟩
  | cons b bs ih =>
    obtain ⟨hext', hkey'⟩ := dhKeState_backdoor_external_false dom b kst hext
    obtain ⟨h1, h2⟩ := ih _ hext'
    exact ⟨h1, h2.trans hkey'⟩

private theorem dhDuplexMsgInv_syncAuth (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (st : KeGroupStatus F) (e : DhExps) (auth : DuplexState)
    (hauth : ∀ j m, (auth.get j).msg = some m → ∃ x : F.Carrier d, m = F.encode d x)
    (hst : st.desc = d) :
    ∀ j m, ((dhSyncAuth F ∅ st e auth).get j).msg = some m →
      ∃ x : F.Carrier d, m = F.encode d x := by
  have syncOne_inv : ∀ (i : Fin 2) (a : DuplexState),
      (∀ j m, (a.get j).msg = some m → ∃ x : F.Carrier d, m = F.encode d x) →
      ∀ j m, ((if i ∉ (∅ : Finset (Fin 2)) ∧ st.req i then
          a.set i ((a.get i).submit (fun _ => true) (shareWord F st.desc (e.get i)))
        else a).get j).msg = some m →
      ∃ x : F.Carrier d, m = F.encode d x := by
    intro i a ha j m hm
    split_ifs at hm
    · by_cases hj : j = i
      · subst hj
        simp only [DuplexState.get_set_self, AuthSlot.submit] at hm
        split_ifs at hm
        · cases hm; subst hst; exact ⟨_, shareWord_eq_encode F _ _⟩
        · exact ha j m hm
      · simp only [DuplexState.get_set_of_ne _ hj] at hm
        exact ha j m hm
    · exact ha j m hm
  exact syncOne_inv 1 _ (syncOne_inv 0 auth hauth)

private theorem dhDuplexMsgInv_routed (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) {descBits elemBits : ℕ} (d : F.Desc)
    (hd : (F.encDesc d).length ≤ descBits)
    (hx : ∀ x : F.Carrier d, (F.encode d x).length ≤ elemBits)
    (a : RoutedNetQ 2 (SubSessionInput SID AuthInput) (SubSessionBackdoor SID DuplexBackdoor))
    (auth0 : DuplexState)
    (hauth0 : ∀ j m, (auth0.get j).msg = some m → ∃ x : F.Carrier d, m = F.encode d x) :
    let step := DuplexState.routed (fun _ _ => true) ∅ (routedNetToSingle a) auth0
    ((dhMultiRealNetPort F descDecoder sidDecoder).reply (.inr (.inr step.1))).length ≤
        dhMultiDummyReplyCap descBits elemBits ∧
      ∀ j m, (step.2.get j).msg = some m → ∃ x : F.Carrier d, m = F.encode d x := by
  intro step
  rcases a with ⟨i, ⟨sid', x'⟩⟩ | ⟨sid', bq⟩
  · have hstep : step = (.inl none, auth0) := by
      simp [step, routedNetToSingle, DuplexState.routed, routedPure, routeNet]
    rw [hstep]
    exact ⟨length_dhMultiRealNetPort_reply_le F descDecoder sidDecoder d hd hx _
      (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))).symm)
      (fun _ h => by cases h), hauth0⟩
  · cases bq with
    | leak i =>
      have hstep : step = (.inr (auth0.get i).msg, auth0) := by
        simp [step, routedNetToSingle, DuplexState.routed, routedPure, routeNet,
          DuplexState.backdoor]
      rw [hstep]
      refine ⟨length_dhMultiRealNetPort_reply_le F descDecoder sidDecoder d hd hx _
        (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) ?_, hauth0⟩
      intro w hw
      exact hauth0 i w (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hw)))
    | release i =>
      have hstep : step = (.inr none, auth0.set i (auth0.get i).release) := by
        simp [step, routedNetToSingle, DuplexState.routed, routedPure, routeNet,
          DuplexState.backdoor]
      rw [hstep]
      refine ⟨length_dhMultiRealNetPort_reply_le F descDecoder sidDecoder d hd hx _
        (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h), fun j m hm => ?_⟩
      by_cases hj : j = i
      · subst hj
        simp only [DuplexState.get_set_self, AuthSlot.release] at hm
        split_ifs at hm <;> exact hauth0 j m hm
      · simp only [DuplexState.get_set_of_ne _ hj] at hm
        exact hauth0 j m hm

private theorem dhIdealMsgInv_step_net_post (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID]
    {encSID : SID ↪ List Bool} (sidDecoder : Decoder encSID) {descBits elemBits κ : ℕ}
    (hDesc : ∀ d ∈ (gen κ).eval.support, (F.encDesc d).length ≤ descBits)
    (hElem : ∀ d ∈ (gen κ).eval.support, ∀ x : F.Carrier d, (F.encode d x).length ≤ elemBits)
    (sim : List (SID × DhSimState)) (ke : KeGroupMultiState F SID)
    (hd : ke.desc ∈ (gen κ).eval.support) (hsec : ke.secParam = κ) (hext : ke.external = false)
    (hk : ∀ sid kst, assocGet ke.sessions sid = some kst → kst.external = false ∧
      ∀ k, kst.key = some k → ∃ x : F.Carrier ke.desc, k = F.encode ke.desc x)
    (hsim : ∀ sid sst, assocGet sim sid = some sst → ∀ i m, (sst.auth.get i).msg = some m →
      ∃ x : F.Carrier ke.desc, m = F.encode ke.desc x)
    (a : RoutedNetQ 2 (SubSessionInput SID AuthInput) (SubSessionBackdoor SID DuplexBackdoor))
    (exps' : Option DhExps) (auth₁ : DuplexState) (qs : List KeBackdoor)
    (hauth₁ : ∀ j m, (auth₁.get j).msg = some m →
      ∃ x : F.Carrier ke.desc, m = F.encode ke.desc x) :
    let sid := routedNetSID a
    let ke0 := (assocGet ke.sessions sid).getD ke.emptySession
    let keInit : KeGroupMultiState F SID := { ke with sessions := assocSet ke.sessions sid ke0 }
    let step := DuplexState.routed (fun _ _ => true) ∅ (routedNetToSingle a) auth₁
    let sess' := if qs = [] then keInit.sessions
      else assocSet keInit.sessions sid
        (qs.foldl (fun kst b =>
          (KeState.backdoor (fun _ w => F.isElem (ke.desc, w)) b kst).2) ke0)
    ((dhMultiRealNetPort F descDecoder sidDecoder).reply (.inr (.inr step.1))).length ≤
        dhMultiDummyReplyCap descBits elemBits ∧
      DhIdealMsgInv F gen SID κ
        (assocSet sim sid { exps := exps', auth := step.2 },
          { keInit with sessions := sess' }) := by
  intro sid ke0 keInit step sess'
  obtain ⟨hlen, hstep2⟩ := dhDuplexMsgInv_routed F descDecoder sidDecoder ke.desc
    (hDesc _ hd) (hElem _ hd) a auth₁ hauth₁
  refine ⟨hlen, hd, hsec, hext, ?_, ?_⟩
  · intro sid' kst' hkst'
    have hke0_ext : ke0.external = false := by
      cases h0 : assocGet ke.sessions sid with
      | none => simp [ke0, h0, KeGroupMultiState.emptySession, hext]
      | some st0 => simpa [ke0, h0] using (hk sid st0 h0).1
    have hke0_key : ∀ k0, ke0.key = some k0 →
        ∃ x : F.Carrier ke.desc, k0 = F.encode ke.desc x := by
      intro k0 hk0
      cases h0 : assocGet ke.sessions sid with
      | none =>
        dsimp only [ke0] at hk0; rw [h0] at hk0
        simp [KeGroupMultiState.emptySession] at hk0
      | some st0 => exact (hk sid st0 h0).2 k0 (by simpa [ke0, h0] using hk0)
    have hk_init : ∀ sid'' kst'', assocGet keInit.sessions sid'' = some kst'' →
        kst''.external = false ∧ ∀ k0, kst''.key = some k0 →
          ∃ x : F.Carrier ke.desc, k0 = F.encode ke.desc x := by
      intro sid'' kst'' hkst''
      by_cases hsid : sid'' = sid
      · subst hsid; rw [assocGet_assocSet_self] at hkst''; obtain rfl := Option.some.inj hkst''
        exact ⟨hke0_ext, hke0_key⟩
      · rw [assocGet_assocSet_ne _ hsid] at hkst''; exact hk sid'' kst'' hkst''
    dsimp only [sess'] at hkst'
    split_ifs at hkst'
    · exact hk_init sid' kst' hkst'
    · by_cases hsid : sid' = sid
      · subst hsid; rw [assocGet_assocSet_self] at hkst'; obtain rfl := Option.some.inj hkst'
        have hf :=
          foldl_keBackdoor_external_false (fun _ w => F.isElem (ke.desc, w)) qs ke0 hke0_ext
        exact ⟨hf.1, fun k' hk' => hke0_key k' (hf.2 ▸ hk')⟩
      · rw [assocGet_assocSet_ne _ hsid] at hkst'; exact hk_init sid' kst' hkst'
  · intro sid' sst hsst i m hm
    by_cases hsid : sid' = sid
    · subst hsid; rw [assocGet_assocSet_self] at hsst; obtain rfl := Option.some.inj hsst
      exact hstep2 i m hm
    · rw [assocGet_assocSet_ne _ hsid] at hsst; exact hsim sid' sst hsst i m hm

private theorem dhIdealMsgInv_step_net (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID]
    {encSID : SID ↪ List Bool} (sidDecoder : Decoder encSID)
    {descBits elemBits : ℕ} (κ : ℕ)
    (hDesc : ∀ d ∈ (gen κ).eval.support, (F.encDesc d).length ≤ descBits)
    (hElem : ∀ d ∈ (gen κ).eval.support, ∀ x : F.Carrier d, (F.encode d x).length ≤ elemBits)
    (nq : DhMultiRealQ SID) (s : (dhMultiIdealMachine F gen SID κ ∅).State)
    (hs : DhIdealMsgInv F gen SID κ s)
    (r : DhMultiRealR F) (s' : (dhMultiIdealMachine F gen SID κ ∅).State)
    (hr : (r, s') ∈ (Machine.closeEval
      (((dhMultiIdealMachine F gen SID κ ∅).handle (.inr nq)).run s)).support) :
    ((dhMultiRealNetPort F descDecoder sidDecoder).reply r).length ≤
        dhMultiDummyReplyCap descBits elemBits ∧
      DhIdealMsgInv F gen SID κ s' := by
  rcases s with ⟨sim, ke⟩; rcases hs with ⟨hd, hsec, hext, hk, hsim⟩
  rcases nq with ⟨i, req⟩ | (⟨⟩ | a)
  · erw [dhMultiIdealMachine_handle_inr_inl, Machine.closeEval_pure, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨length_dhMultiRealNetPort_reply_le F descDecoder sidDecoder ke.desc (hDesc _ hd)
      (hElem _ hd) _ (fun _ h => (Sum.inl.inj h).symm) (fun _ h => by cases h)
      (fun _ h => by cases h) (fun _ h => by cases h), hd, hsec, hext, hk, hsim⟩
  · erw [dhMultiIdealMachine_handle_inr_inr_inl, PMF.mem_support_pure_iff, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨length_dhMultiRealNetPort_reply_le F descDecoder sidDecoder ke.desc (hDesc _ hd)
      (hElem _ hd) _ (fun _ h => by cases h)
      (fun _ h => (Option.some.inj (Sum.inl.inj (Sum.inr.inj h))).symm)
      (fun _ h => by cases h) (fun _ h => by cases h), hd, hsec, hext, hk, hsim⟩
  · erw [closeEval_dhMultiIdealMachine_inr_inr_inr_preamble, PMF.mem_support_map_iff] at hr
    obtain ⟨⟨⟨r1, sim'⟩, ke'⟩, hrun, heq⟩ := hr; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    change List (SID × DhSimState) at sim'
    change KeGroupMultiState F SID at ke'
    let sid := routedNetSID a
    let sess := (assocGet sim sid).getD { auth := { secParam := κ } }
    let ke0 := (assocGet ke.sessions sid).getD ke.emptySession
    let keInit : KeGroupMultiState F SID := { ke with sessions := assocSet ke.sessions sid ke0 }
    have hcur : (assocGet keInit.sessions sid).getD keInit.emptySession = ke0 := by
      simp [keInit, KeGroupMultiState.emptySession]
    have hsim0 : ∀ i m, ({ sess.auth with secParam := κ }.get i).msg = some m →
        ∃ x : F.Carrier ke.desc, m = F.encode ke.desc x := fun i m hm => by
      cases hs0 : assocGet sim sid with
      | none => fin_cases i <;> simp [sess, hs0, DuplexState.get] at hm
      | some sst =>
        fin_cases i
        · exact hsim sid sst hs0 0 m (by simpa [sess, hs0, DuplexState.get] using hm)
        · exact hsim sid sst hs0 1 m (by simpa [sess, hs0, DuplexState.get] using hm)
    split_ifs at hrun
    · erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.mem_support_bind_iff]
        at hrun
      obtain ⟨⟨e, ke1⟩, he, hrun2⟩ := hrun; rw [PMF.mem_support_map_iff] at he
      obtain ⟨e', _, heq_e⟩ := he; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq_e
      erw [ProbOracleComp.runWith_bind,
        runWith_dhMultiCallBackdoors F gen κ ∅ sid _ keInit ke0 hcur,
        PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hrun2
      obtain ⟨hr1, rfl⟩ := Prod.mk.inj hrun2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr1
      exact dhIdealMsgInv_step_net_post F descDecoder gen sidDecoder hDesc hElem sim ke hd hsec
        hext hk hsim a (some e') _ _ (dhDuplexMsgInv_syncAuth F ke.desc _ e' _ hsim0 rfl)
    · erw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hrun
      obtain ⟨hr1, rfl⟩ := Prod.mk.inj hrun
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr1
      exact dhIdealMsgInv_step_net_post F descDecoder gen sidDecoder hDesc hElem sim ke hd hsec
        hext hk hsim a sess.exps _ [] hsim0

/-- Reply-boundedness predicate for a real-world multi-session adversary `A` running against any
network oracle whose `dhMultiRealNetPort` replies fit within `dhMultiDummyReplyCap descBits
elemBits`. Holds trivially for `dummyAdversary` (`dhMultiNetReplyBounded_dummy`) and any
globally reply-bounded control port (`dhMultiNetReplyBounded_of_forall_reply_le`). -/
@[expose] def DhMultiNetReplyBounded (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (descBits elemBits advCap : ℕ)
    (A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR) (κ : ℕ) : Prop :=
  ∀ q (sA : (A κ ∅).State) {σ : Type}
    (netOracle : DhMultiRealQ SID → StateT σ PMF (DhMultiRealR F)) (inv : σ → Prop),
    (∀ nq s, inv s → ∀ y ∈ (netOracle nq s).support,
      ((dhMultiRealNetPort F descDecoder sidDecoder).reply y.1).length ≤
        dhMultiDummyReplyCap descBits elemBits ∧ inv y.2) →
    ∀ sP, inv sP →
      ∀ r sA' sP', ((r, sA'), sP') ∈
          (ProbOracleComp.runWith netOracle (((A κ ∅).handle q).run sA) sP).support →
        (control.reply r).length ≤ advCap

/-- `dummyAdversary` trivially satisfies `DhMultiNetReplyBounded` with cap
`dhMultiDummyReplyCap descBits elemBits`. -/
theorem dhMultiNetReplyBounded_dummy (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (descBits elemBits κ : ℕ) :
    DhMultiNetReplyBounded F descDecoder sidDecoder (dhMultiRealNetPort F descDecoder sidDecoder)
      descBits elemBits (dhMultiDummyReplyCap descBits elemBits)
      (dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F)) κ := by
  intro q sA σ netOracle inv hnet sP hsP r sA' sP' hz
  dsimp only [dummyAdversary, Machine.id, StateT.run, StateT.lift, bind_pure_comp, Functor.map]
    at hz
  erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.mem_support_bind_iff] at hz
  obtain ⟨y, hy, hz'⟩ := hz
  erw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hz'
  rcases Prod.mk.inj hz' with ⟨hr, rfl⟩
  rcases Prod.mk.inj hr with ⟨rfl, rfl⟩
  exact (hnet q sP hsP y hy).1

/-- Any control port whose encoded replies are globally bounded by `advCap` satisfies
`DhMultiNetReplyBounded` for every adversary `A`. -/
theorem dhMultiNetReplyBounded_of_forall_reply_le (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (descBits elemBits advCap : ℕ)
    (A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR) (κ : ℕ)
    (h : ∀ r : AdvR, (control.reply r).length ≤ advCap) :
    DhMultiNetReplyBounded F descDecoder sidDecoder control descBits elemBits advCap A κ :=
  fun _ _ _ _ _ _ _ _ r _ _ _ => h r

/-- Restricted `dhMultiConcreteSource` profile certifying adversaries with call budget `qA` and
reply bound `advCap` under `DhMultiNetReplyBounded`. -/
@[expose] def dhMultiBoundedConcreteSource (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (descBits elemBits qA advCap minCap : ℕ → ℕ) :
    Computational.ConcreteProfile 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR Computational.RuntimeBudget :=
  { dhMultiConcreteSource F descDecoder sidDecoder control minCap with
    adversary := fun A =>
      (dhMultiSource F descDecoder sidDecoder control).adversary A ∧
      (∀ κ, (A κ ∅).IsBounded (qA κ)) ∧
      (∀ κ, DhMultiNetReplyBounded F descDecoder sidDecoder control
        (descBits κ) (elemBits κ) (advCap κ) A κ) }

private theorem execMachine_dhMultiIdeal_compSim_inr (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR)
    (κ : ℕ) (q : AdvQ) (sA : (A κ ∅).State) (sim : (dhMultiSim F SID κ ∅).State)
    (ke : ((fkeGroupMulti F gen SID).toProtocol κ ∅).State) :
    Machine.closeEval (((execMachine (fkeGroupMulti F gen SID).toProtocol
        (compSim (dhMultiSim F SID) A) κ ∅).handle (.inr q)).run ((sA, sim), ke)) =
      PMF.map (fun ((r, sA'), sP') => (r, ((sA', sP'.1), sP'.2)))
        (ProbOracleComp.runWith
          (fun nq t =>
            Machine.closeEval (((dhMultiIdealMachine F gen SID κ ∅).handle (.inr nq)).run t))
          (((A κ ∅).handle q).run sA) (sim, ke)) := by
  erw [execMachine_handle_inr, Machine.closeEval_map]
  dsimp only [compSim, Machine.comp, liftNet]
  erw [Machine.liftRightProgram_map, Machine.runFrom_map, Machine.closeEval_map,
    ← Machine.runFrom_liftRight_liftRightProgram]
  let M₁ := Machine.liftRight (partySpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool))
    (dhMultiSim F SID κ ∅)
  let P₁ := corruptRouter ∅ ((fkeGroupMulti F gen SID).toProtocol κ ∅)
  let prog := Machine.liftRightProgram
    (partySpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool))
    (((A κ ∅).handle q).run sA)
  have hcomp := Machine.runFrom_comp M₁ P₁ prog sim ke
  have hrunEq : P₁.runFrom (M₁.runFrom prog sim) ke =
      (Equiv.prodAssoc _ _ _).symm <$> (M₁.comp P₁).runFrom prog (sim, ke) := by
    rw [hcomp, Functor.map_map]; simp
  erw [hrunEq, Machine.closeEval_map]
  change PMF.map _ (PMF.map _ (PMF.map _ (Machine.closeEval ((M₁.comp P₁).runFrom
    (liftNet (n := 2) (In := SubSessionInput SID KeGroupInput) (Out := F.Desc ⊕ List Bool)
      (((A κ ∅).handle q).run sA)) (sim, ke))))) = _
  erw [closeEval_runFrom_liftNet]
  erw [PMF.map_comp, PMF.map_comp]; rfl

private theorem probRunWith_invariant {Query : Type} {spec : Query → Type} {State α : Type}
    (oracle : (q : Query) → State → PMF (spec q × State)) (inv : State → Prop)
    (hstep : ∀ q s, inv s → ∀ y ∈ (oracle q s).support, inv y.2)
    (prog : ProbOracleComp spec α) (s : State) (hs : inv s)
    (a : α) (s' : State) (ha : (a, s') ∈ (ProbOracleComp.runWith oracle prog s).support) :
    inv s' := by
  induction prog using ProbOracleComp.induction generalizing s with
  | pure x =>
    rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at ha
    obtain ⟨_, rfl⟩ := Prod.mk.inj ha
    exact hs
  | sample_bind n cont ih =>
    rw [ProbOracleComp.runWith_sample_bind, PMF.mem_support_bind_iff] at ha
    obtain ⟨_, _, hy⟩ := ha
    exact ih _ _ hs hy
  | query_bind q cont ih =>
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.mem_support_bind_iff] at ha
    obtain ⟨y, hy, hc⟩ := ha
    exact ih y.1 y.2 (hstep q s hs y hy) hc

private theorem exec_dhMultiDummy_eq_of_withinRuntime (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID]
    {encSID : SID ↪ List Bool} (sidDecoder : Decoder encSID) {descBits elemBits κ : ℕ}
    {b : Computational.RuntimeBudget}
    {Z : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiRealQ SID) (DhMultiRealR F)}
    {draw : Computational.Sampler}
    (hDesc : ∀ d ∈ (gen κ).eval.support, (F.encDesc d).length ≤ descBits)
    (hElem : ∀ d ∈ (gen κ).eval.support,
      ∀ x : F.Carrier d, (F.encode d x).length ≤ elemBits)
    (hcap : dhMultiDummyReplyCap descBits elemBits ≤ b.replyCap)
    (hZ : Computational.WithinRuntime (keGroupMultiPartyPort F descDecoder sidDecoder)
      (dhMultiRealNetPort F descDecoder sidDecoder) κ b Z draw) :
    ∃ Z' : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
        (DhMultiRealQ SID) (DhMultiRealR F),
      (∀ κ' z', ProbOracleComp.IsQueryBounded (Z' κ' z') b.env.steps) ∧
      (∀ aux ∈ (draw κ).eval.support,
        aux.length ≤ b.auxLen ∧
        (exec (dhMultiReal F gen SID)
          (dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F)) ∅ Z κ aux).eval =
          (exec (dhMultiReal F gen SID)
            (dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F)) ∅ Z' κ aux).eval ∧
        (exec (fkeGroupMulti F gen SID).toProtocol (dhMultiSim F SID) ∅ Z κ aux).eval =
          (exec (fkeGroupMulti F gen SID).toProtocol (dhMultiSim F SID) ∅ Z' κ aux).eval) := by
  obtain ⟨Z', _, hQ, hEq⟩ :=
    Computational.exists_queryBounded_equiv_of_withinEnvControlTime hZ.1 hcap
  refine ⟨Z', hQ, fun aux haux => ?_⟩
  have hauxL : aux.length ≤ b.auxLen := hZ.2.2 aux haux
  refine ⟨hauxL, ?_, ?_⟩
  · rw [exec_dummyAdversary, exec_dummyAdversary]
    change ((dhMultiRealMachine F gen SID κ ∅).run (Z κ aux)).eval =
      ((dhMultiRealMachine F gen SID κ ∅).run (Z' κ aux)).eval
    rw [SSP.eval_run_eq_runWith, SSP.eval_run_eq_runWith]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun s hs => ?_
    refine hEq aux hauxL _ (DhRealMsgInv F gen SID κ) ?_ s (dhRealMsgInv_init F gen SID κ s hs)
    rintro (⟨i, req⟩ | nq) st hst ⟨r, st'⟩ hr
    · exact dhRealMsgInv_step_party F descDecoder gen sidDecoder κ hDesc hElem i req st hst r st' hr
    · exact dhRealMsgInv_step_net F descDecoder gen sidDecoder κ hDesc hElem nq st hst r st' hr
  · unfold exec
    change ((dhMultiIdealMachine F gen SID κ ∅).run (Z κ aux)).eval =
      ((dhMultiIdealMachine F gen SID κ ∅).run (Z' κ aux)).eval
    rw [SSP.eval_run_eq_runWith, SSP.eval_run_eq_runWith]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun s hs => ?_
    refine hEq aux hauxL _ (DhIdealMsgInv F gen SID κ) ?_ s (dhIdealMsgInv_init F gen SID κ s hs)
    rintro (⟨i, req⟩ | nq) st hst ⟨r, st'⟩ hr
    · exact dhIdealMsgInv_step_party F descDecoder gen sidDecoder κ hDesc hElem i req st hst r st'
        hr
    · exact dhIdealMsgInv_step_net F descDecoder gen sidDecoder κ hDesc hElem nq st hst r st' hr

/-- **Runtime-extracted concrete dummy-adversary DDH bound (`C = ∅`):** eliminates any unlowered
`ucWithinCalls` hypothesis on `Z` via `dhMultiDummyReplyCap` and
`exists_queryBounded_equiv_of_withinEnvControlTime`. -/
theorem advantage_dhMulti_dummy_withinRuntime_le (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID]
    {encSID : SID ↪ List Bool} (sidDecoder : Decoder encSID) {descBits elemBits κ : ℕ}
    {b : Computational.RuntimeBudget}
    {Z : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiRealQ SID) (DhMultiRealR F)}
    {draw : Computational.Sampler}
    (hDesc : ∀ d ∈ (gen κ).eval.support, (F.encDesc d).length ≤ descBits)
    (hElem : ∀ d ∈ (gen κ).eval.support,
      ∀ x : F.Carrier d, (F.encode d x).length ≤ elemBits)
    (hcap : dhMultiDummyReplyCap descBits elemBits ≤ b.replyCap)
    (hZ : Computational.WithinRuntime (keGroupMultiPartyPort F descDecoder sidDecoder)
      (dhMultiRealNetPort F descDecoder sidDecoder) κ b Z draw) :
    ∃ Z' : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
        (DhMultiRealQ SID) (DhMultiRealR F),
      (∀ κ' z', ProbOracleComp.IsQueryBounded (Z' κ' z') b.env.steps) ∧
      ∀ aux ∈ (draw κ).eval.support,
        aux.length ≤ b.auxLen ∧
        advantage (dhMultiReal F gen SID) (fkeGroupMulti F gen SID).toProtocol
          (dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F)) (dhMultiSim F SID) ∅ Z κ aux ≤
          Game.advantage
            (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => (gen n).eval)
              (dhMultiDistinguisherOfQueryBounded F SID (fun _ => b.env.steps)
                (dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F)) Z' aux) κ)
            (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => (gen n).eval)
              (dhMultiDistinguisherOfQueryBounded F SID (fun _ => b.env.steps)
                (dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F)) Z' aux) κ) +
            (∑' d : F.Desc, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
            (10 * (b.env.steps + 1) : ℝ≥0) / 2 ^ κ := by
  obtain ⟨Z', hQ, hEq⟩ := exec_dhMultiDummy_eq_of_withinRuntime F descDecoder gen sidDecoder
    hDesc hElem hcap hZ
  refine ⟨Z', hQ, fun aux haux => ?_⟩
  obtain ⟨hauxL, hRealEq, hIdealEq⟩ := hEq aux haux
  refine ⟨hauxL, ?_⟩
  unfold advantage
  rw [hRealEq, hIdealEq]
  have hle := advantage_dhMulti_le_of_queryBounded F gen (fun _ => b.env.steps)
    (dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F)) Z' κ aux
    (by simpa [absorbAdversary_dummy] using hQ κ aux)
  simpa [advantage, exec_compSim, absorbAdversary_dummy] using hle

private theorem dhMultiReal_withinRuntime_step (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID]
    {encSID : SID ↪ List Bool} (sidDecoder : Decoder encSID) {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR)
    (A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR)
    {descBits elemBits advCap κ : ℕ}
    (hDesc : ∀ d ∈ (gen κ).eval.support, (F.encDesc d).length ≤ descBits)
    (hElem : ∀ d ∈ (gen κ).eval.support,
      ∀ x : F.Carrier d, (F.encode d x).length ≤ elemBits)
    (hAReply : DhMultiNetReplyBounded F descDecoder sidDecoder control
      descBits elemBits advCap A κ)
    (q : (Fin 2 × SubSessionInput SID KeGroupInput) ⊕ AdvQ)
    (st : (execMachine (dhMultiReal F gen SID) A κ ∅).State)
    (hst : DhRealMsgInv F gen SID κ st.2)
    (y : execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) AdvQ AdvR q ×
      (execMachine (dhMultiReal F gen SID) A κ ∅).State)
    (hy : y ∈ (Machine.closeEval
      (((execMachine (dhMultiReal F gen SID) A κ ∅).handle q).run st)).support) :
    ((WordInterface.exec (keGroupMultiPartyPort F descDecoder sidDecoder) control).reply q
      y.1).length ≤ max (dhMultiDummyReplyCap descBits elemBits) advCap ∧
      DhRealMsgInv F gen SID κ y.2.2 := by
  rcases q with ⟨i, req⟩ | q <;> rcases st with ⟨sA, sReal⟩ <;> rcases y with ⟨r, sA', sReal'⟩
  · erw [execMachine_handle_inl_of_notMem _ _ _ _ (Finset.notMem_empty i),
      Machine.closeEval_map, PMF.mem_support_map_iff] at hy
    obtain ⟨⟨r1, sR1⟩, hr1, heq⟩ := hy
    obtain ⟨rfl, hst_eq⟩ := Prod.mk.inj heq; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hst_eq
    obtain ⟨hlen, hinv'⟩ :=
      dhRealMsgInv_step_party F descDecoder gen sidDecoder κ hDesc hElem i req sReal hst r1 sR1 hr1
    exact ⟨hlen.trans (le_max_left _ _), hinv'⟩
  · erw [execMachine_handle_inr, Machine.closeEval_map, closeEval_runFrom_liftNet,
      PMF.mem_support_map_iff] at hy
    obtain ⟨⟨⟨r1, sA1⟩, sR1⟩, hz, heq⟩ := hy
    obtain ⟨rfl, hst_eq⟩ := Prod.mk.inj heq; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hst_eq
    have hnet : ∀ nq st', DhRealMsgInv F gen SID κ st' → ∀ w ∈ (Machine.closeEval
        (((dhMultiRealMachine F gen SID κ ∅).handle (.inr nq)).run st')).support,
        ((dhMultiRealNetPort F descDecoder sidDecoder).reply w.1).length ≤
          dhMultiDummyReplyCap descBits elemBits ∧ DhRealMsgInv F gen SID κ w.2 :=
      fun nq st' hst' w hw =>
        dhRealMsgInv_step_net F descDecoder gen sidDecoder κ hDesc hElem nq st' hst' w.1 w.2 hw
    exact ⟨(hAReply q sA _ (DhRealMsgInv F gen SID κ) hnet sReal hst _ _ _ hz).trans
      (le_max_right _ _), probRunWith_invariant _ (DhRealMsgInv F gen SID κ)
        (fun nq st' hst' y hy => (hnet nq st' hst' y hy).2) _ sReal hst _ _ hz⟩

private theorem dhMultiIdeal_withinRuntime_step (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID]
    {encSID : SID ↪ List Bool} (sidDecoder : Decoder encSID) {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR)
    (A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR)
    {descBits elemBits advCap κ : ℕ}
    (hDesc : ∀ d ∈ (gen κ).eval.support, (F.encDesc d).length ≤ descBits)
    (hElem : ∀ d ∈ (gen κ).eval.support,
      ∀ x : F.Carrier d, (F.encode d x).length ≤ elemBits)
    (hAReply : DhMultiNetReplyBounded F descDecoder sidDecoder control
      descBits elemBits advCap A κ)
    (q : (Fin 2 × SubSessionInput SID KeGroupInput) ⊕ AdvQ)
    (st : (execMachine (fkeGroupMulti F gen SID).toProtocol
      (compSim (dhMultiSim F SID) A) κ ∅).State)
    (hst : DhIdealMsgInv F gen SID κ (st.1.2, st.2))
    (y : execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) AdvQ AdvR q ×
      (execMachine (fkeGroupMulti F gen SID).toProtocol (compSim (dhMultiSim F SID) A) κ ∅).State)
    (hy : y ∈ (Machine.closeEval (((execMachine (fkeGroupMulti F gen SID).toProtocol
      (compSim (dhMultiSim F SID) A) κ ∅).handle q).run st)).support) :
    ((WordInterface.exec (keGroupMultiPartyPort F descDecoder sidDecoder) control).reply q
      y.1).length ≤ max (dhMultiDummyReplyCap descBits elemBits) advCap ∧
      DhIdealMsgInv F gen SID κ (y.2.1.2, y.2.2) := by
  rcases q with ⟨i, req⟩ | q <;> rcases st with ⟨⟨sA, sim⟩, ke⟩ <;>
    rcases y with ⟨r, ⟨sA', sim'⟩, ke'⟩
  · erw [execMachine_handle_inl_of_notMem _ _ _ _ (Finset.notMem_empty i),
      Machine.closeEval_map, PMF.mem_support_map_iff] at hy
    obtain ⟨⟨r1, ke1⟩, hr1, heq⟩ := hy
    obtain ⟨rfl, hst_eq⟩ := Prod.mk.inj heq; obtain ⟨hsA_eq, hke_eq⟩ := Prod.mk.inj hst_eq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsA_eq; subst hke_eq
    have hrId : (r1, (sim, ke1)) ∈ (Machine.closeEval
        (((dhMultiIdealMachine F gen SID κ ∅).handle (.inl (i, req))).run (sim, ke))).support := by
      erw [execMachine_handle_inl_of_notMem _ _ _ _ (Finset.notMem_empty i),
        Machine.closeEval_map, PMF.mem_support_map_iff]
      exact ⟨(r1, ke1), hr1, rfl⟩
    obtain ⟨hlen, hinv'⟩ :=
      dhIdealMsgInv_step_party F descDecoder gen sidDecoder κ hDesc hElem i req (sim, ke) hst
        r1 (sim, ke1) hrId
    exact ⟨hlen.trans (le_max_left _ _), hinv'⟩
  · erw [execMachine_dhMultiIdeal_compSim_inr, PMF.mem_support_map_iff] at hy
    obtain ⟨⟨⟨r1, sA1⟩, ⟨sim1, ke1⟩⟩, hz, heq⟩ := hy
    obtain ⟨rfl, hst_eq⟩ := Prod.mk.inj heq; obtain ⟨hsA_eq, hke_eq⟩ := Prod.mk.inj hst_eq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsA_eq; subst hke_eq
    have hnet : ∀ nq st', DhIdealMsgInv F gen SID κ st' → ∀ w ∈ (Machine.closeEval
        (((dhMultiIdealMachine F gen SID κ ∅).handle (.inr nq)).run st')).support,
        ((dhMultiRealNetPort F descDecoder sidDecoder).reply w.1).length ≤
          dhMultiDummyReplyCap descBits elemBits ∧ DhIdealMsgInv F gen SID κ w.2 :=
      fun nq st' hst' w hw =>
        dhIdealMsgInv_step_net F descDecoder gen sidDecoder κ hDesc hElem nq st' hst' w.1 w.2 hw
    exact ⟨(hAReply q sA _ (DhIdealMsgInv F gen SID κ) hnet (sim, ke) hst _ _ _ hz).trans
      (le_max_right _ _), probRunWith_invariant _ (DhIdealMsgInv F gen SID κ)
        (fun nq st' hst' y hy => (hnet nq st' hst' y hy).2) _ (sim, ke) hst _ _ hz⟩

private theorem exec_dhMulti_eq_of_withinRuntime (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID]
    {encSID : SID ↪ List Bool} (sidDecoder : Decoder encSID) {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR)
    (A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR)
    {descBits elemBits advCap κ : ℕ} {b : Computational.RuntimeBudget}
    {Z : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) AdvQ AdvR}
    {draw : Computational.Sampler}
    (hDesc : ∀ d ∈ (gen κ).eval.support, (F.encDesc d).length ≤ descBits)
    (hElem : ∀ d ∈ (gen κ).eval.support,
      ∀ x : F.Carrier d, (F.encode d x).length ≤ elemBits)
    (hAReply : DhMultiNetReplyBounded F descDecoder sidDecoder control descBits elemBits advCap A κ)
    (hcap : max (dhMultiDummyReplyCap descBits elemBits) advCap ≤ b.replyCap)
    (hZ : Computational.WithinRuntime (keGroupMultiPartyPort F descDecoder sidDecoder) control
      κ b Z draw) :
    ∃ Z' : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) AdvQ AdvR,
      (∀ κ' z', OracleComp.IsQueryBounded (Z' κ' z') (2 * b.env.steps)) ∧
      (∀ κ' z', ProbOracleComp.IsQueryBounded (Z' κ' z') b.env.steps) ∧
      (∀ aux ∈ (draw κ).eval.support,
        aux.length ≤ b.auxLen ∧
        (exec (dhMultiReal F gen SID) A ∅ Z κ aux).eval =
          (exec (dhMultiReal F gen SID) A ∅ Z' κ aux).eval ∧
        (exec (fkeGroupMulti F gen SID).toProtocol (compSim (dhMultiSim F SID) A) ∅ Z κ aux).eval =
          (exec (fkeGroupMulti F gen SID).toProtocol (compSim (dhMultiSim F SID) A) ∅
            Z' κ aux).eval) := by
  obtain ⟨Z', hQtot, hQprob, hEq⟩ :=
    Computational.exists_queryBounded_equiv_of_withinEnvControlTime hZ.1 hcap
  refine ⟨Z', hQtot, hQprob, fun aux haux => ?_⟩
  have hauxL : aux.length ≤ b.auxLen := hZ.2.2 aux haux
  refine ⟨hauxL, ?_, ?_⟩
  · unfold exec; rw [SSP.eval_run_eq_runWith, SSP.eval_run_eq_runWith]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun s hs => ?_
    exact hEq aux hauxL _ (fun st => DhRealMsgInv F gen SID κ st.2)
      (fun q st hst y hy => dhMultiReal_withinRuntime_step F descDecoder gen sidDecoder control A
        hDesc hElem hAReply q st hst y hy)
      s (dhRealMsgInv_init F gen SID κ s.2 (mem_support_execMachine_init hs).2)
  · unfold exec; rw [SSP.eval_run_eq_runWith, SSP.eval_run_eq_runWith]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun s hs => ?_
    have hinit := mem_support_execMachine_init hs
    have hsId : (s.1.2, s.2) ∈ (dhMultiIdealMachine F gen SID κ ∅).init.eval.support := by
      dsimp only [dhMultiIdealMachine, execMachine, Machine.comp, liftAdversary, Machine.liftRight,
        corruptRouter]
      erw [ProbComp.eval_bind, PMF.mem_support_bind_iff]
      refine ⟨s.2, hinit.2, ?_⟩
      erw [ProbComp.eval_bind, PMF.mem_support_bind_iff]
      have hs1 := hinit.1; dsimp only [compSim, Machine.comp] at hs1
      erw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hs1
      obtain ⟨sim0, hsim0, hsA0⟩ := hs1
      erw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hsA0
      obtain ⟨sA0, _, hsA0'⟩ := hsA0
      erw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsA0'
      have hsim_eq : s.1.2 = sim0 := congrArg Prod.snd hsA0'
      rw [hsim_eq]
      exact ⟨sim0, hsim0, by erw [ProbComp.eval_pure, PMF.mem_support_pure_iff]⟩
    exact hEq aux hauxL _ (fun st => DhIdealMsgInv F gen SID κ (st.1.2, st.2))
      (fun q st hst y hy => dhMultiIdeal_withinRuntime_step F descDecoder gen sidDecoder control A
        hDesc hElem hAReply q st hst y hy)
      s (dhIdealMsgInv_init F gen SID κ (s.1.2, s.2) hsId)

/-- **Runtime-extracted concrete general-adversary DDH bound (`C = ∅`):** eliminates any
unlowered `ucWithinCalls` hypothesis on `Z` for an adversary `A` bounded by `qA` calls and
`advCap` reply bits. -/
theorem advantage_dhMulti_withinRuntime_le (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID]
    {encSID : SID ↪ List Bool} (sidDecoder : Decoder encSID) {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR)
    (A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR)
    {descBits elemBits qA advCap κ : ℕ} {b : Computational.RuntimeBudget}
    {Z : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) AdvQ AdvR}
    {draw : Computational.Sampler}
    (hDesc : ∀ d ∈ (gen κ).eval.support, (F.encDesc d).length ≤ descBits)
    (hElem : ∀ d ∈ (gen κ).eval.support,
      ∀ x : F.Carrier d, (F.encode d x).length ≤ elemBits)
    (hA : (A κ ∅).IsBounded qA)
    (hAReply : DhMultiNetReplyBounded F descDecoder sidDecoder control descBits elemBits advCap A κ)
    (hcap : max (dhMultiDummyReplyCap descBits elemBits) advCap ≤ b.replyCap)
    (hZ : Computational.WithinRuntime (keGroupMultiPartyPort F descDecoder sidDecoder) control
      κ b Z draw) :
    ∃ Z' : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) AdvQ AdvR,
      (∀ κ' z', ProbOracleComp.IsQueryBounded (Z' κ' z') b.env.steps) ∧
      ∀ aux ∈ (draw κ).eval.support,
        aux.length ≤ b.auxLen ∧
        advantage (dhMultiReal F gen SID) (fkeGroupMulti F gen SID).toProtocol
          A (compSim (dhMultiSim F SID) A) ∅ Z κ aux ≤
          Game.advantage
            (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => (gen n).eval)
              (dhMultiDistinguisherOfQueryBounded F SID
                (fun _ => ucAbsorbBound (2 * b.env.steps) qA) A Z' aux) κ)
            (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => (gen n).eval)
              (dhMultiDistinguisherOfQueryBounded F SID
                (fun _ => ucAbsorbBound (2 * b.env.steps) qA) A Z' aux) κ) +
            (∑' d : F.Desc, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
            (10 * (ucAbsorbBound (2 * b.env.steps) qA + 1) : ℝ≥0) / 2 ^ κ := by
  obtain ⟨Z', hQtot, hQprob, hEq⟩ := exec_dhMulti_eq_of_withinRuntime F descDecoder gen sidDecoder
    control A hDesc hElem hAReply hcap hZ
  refine ⟨Z', hQprob, fun aux haux => ?_⟩
  obtain ⟨hauxL, hRealEq, hIdealEq⟩ := hEq aux haux
  refine ⟨hauxL, ?_⟩
  unfold advantage; rw [hRealEq, hIdealEq]
  have hqb : ProbOracleComp.IsQueryBounded
      ((absorbAdversary ∅ A Z') κ aux) (ucAbsorbBound (2 * b.env.steps) qA) := by
    have hlink := Machine.isQueryBounded_link
      (Machine.isBounded_liftRight
        (L := partySpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)) hA)
      (hQtot κ aux)
    refine (hlink.mono ?_).of_le ?_
    · rw [ucAbsorbBound]
    · rintro (_ | _) <;> simp
  exact advantage_dhMulti_le_of_queryBounded F gen (fun _ => ucAbsorbBound (2 * b.env.steps) qA)
    A Z' κ aux hqb

/-- **Conditional `RuntimeBudget` `ConcreteWitness` for `dummyAdversary` and `dhMultiSim`** (rule-2
`..._of_ddh_of_reduction_within` step): unifies `C.Nonempty` (`0` error) and `C = ∅` (DDH +
collision + sampling loss) without assuming `ucWithinCalls` on `Z`. -/
theorem dhMulti_dummy_concreteWitness_of_ddh_of_reduction_within
    {DDHRes : Type*} (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) {descBits elemBits minCap₁ minCap₂ : ℕ → ℕ}
    (hDesc : ∀ κ d, d ∈ (gen κ).eval.support → (F.encDesc d).length ≤ descBits κ)
    (hElem : ∀ κ d, d ∈ (gen κ).eval.support →
      ∀ x : F.Carrier d, (F.encode d x).length ≤ elemBits κ)
    (hcap₁ : ∀ κ, dhMultiDummyReplyCap (descBits κ) (elemBits κ) ≤ minCap₁ κ)
    (hcap₂ : ∀ κ, minCap₂ κ ≤ minCap₁ κ)
    {WithinDDH : ℕ → DDHRes → F.toPrimeOrderGroupFamily.DDHDistinguisher → Prop}
    {εDDH : ℕ → DDHRes → NNReal} (mapRes : ℕ → Computational.RuntimeBudget → DDHRes)
    (hDDH : Game.IndistinguishableWithin
      (F.toPrimeOrderGroupFamily.ddhRealGame fun n => (gen n).eval)
      (F.toPrimeOrderGroupFamily.ddhRandomGame fun n => (gen n).eval) WithinDDH εDDH)
    (hMap : ∀ κ (b : Computational.RuntimeBudget)
      (Z' : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
        (DhMultiRealQ SID) (DhMultiRealR F))
      (aux : List Bool),
      dhMultiDummyReplyCap (descBits κ) (elemBits κ) ≤ b.replyCap →
      (∀ κ' z', ProbOracleComp.IsQueryBounded (Z' κ' z') b.env.steps) →
      aux.length ≤ b.auxLen →
      WithinDDH κ (mapRes κ b)
        (dhMultiDistinguisherOfQueryBounded F SID (fun _ => b.env.steps)
          (dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F)) Z' aux)) :
    Computational.ConcreteWitness
      (dhMultiConcreteSource F descDecoder sidDecoder
        (dhMultiRealNetPort F descDecoder sidDecoder) minCap₁)
      (dhMultiConcreteTarget F descDecoder sidDecoder
        (dhMultiRealNetPort F descDecoder sidDecoder) minCap₂)
      (dhMultiReal F gen SID) (fkeGroupMulti F gen SID).toProtocol
      (dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F)) (dhMultiSim F SID)
      (fun _ b => b)
      (fun κ b =>
        εDDH κ (mapRes κ b) + (∑' d : F.Desc, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
          (10 * (b.env.steps + 1) : ℝ≥0) / 2 ^ κ) where
  eligible := ⟨isPPT_dhMultiSim F descDecoder sidDecoder, trivial⟩
  carry κ _ _ _ _ hT := ⟨trivial, (hcap₂ κ).trans hT.2.1, hT.2.2⟩
  bound κ b C Z draw hT := by
    rcases C.eq_empty_or_nonempty with rfl | hNE
    · obtain ⟨_, hmin, hRun⟩ := hT
      have hcapB : dhMultiDummyReplyCap (descBits κ) (elemBits κ) ≤ b.replyCap :=
        (hcap₁ κ).trans hmin
      obtain ⟨Z', hQ, hBd⟩ := advantage_dhMulti_dummy_withinRuntime_le F descDecoder gen sidDecoder
        (hDesc κ) (hElem κ) hcapB hRun
      refine Game.advantage_bind_le_of_support (draw κ).eval _ _ fun aux haux => ?_
      obtain ⟨hauxL, hAdv⟩ := hBd aux haux
      have hDDH' := hDDH κ (mapRes κ b)
        (dhMultiDistinguisherOfQueryBounded F SID (fun _ => b.env.steps)
          (dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F)) Z' aux)
        (hMap κ b Z' aux hcapB hQ hauxL)
      exact hAdv.trans (by gcongr)
    · exact le_trans
        ((dhMulti_corrupt_dummy_concreteWitness F descDecoder sidDecoder gen hcap₂).bound
          κ b C Z draw ⟨hNE, hT⟩) bot_le

/-- **Conditional `RuntimeBudget` `ConcreteWitness` for any bounded adversary `A`** (rule-2
`..._of_ddh_of_reduction_within` step), unifying `C.Nonempty` (`0` error) and `C = ∅`. -/
theorem dhMulti_concreteWitness_of_ddh_of_reduction_within
    {DDHRes : Type*} (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR)
    (hA : (dhMultiSource F descDecoder sidDecoder control).adversary A)
    {descBits elemBits qA advCap minCap₁ minCap₂ : ℕ → ℕ}
    (hA_bd : ∀ κ, (A κ ∅).IsBounded (qA κ))
    (hAReply : ∀ κ, DhMultiNetReplyBounded F descDecoder sidDecoder control
      (descBits κ) (elemBits κ) (advCap κ) A κ)
    (hDesc : ∀ κ d, d ∈ (gen κ).eval.support → (F.encDesc d).length ≤ descBits κ)
    (hElem : ∀ κ d, d ∈ (gen κ).eval.support →
      ∀ x : F.Carrier d, (F.encode d x).length ≤ elemBits κ)
    (hcap₁ : ∀ κ, max (dhMultiDummyReplyCap (descBits κ) (elemBits κ)) (advCap κ) ≤ minCap₁ κ)
    (hcap₂ : ∀ κ, minCap₂ κ ≤ minCap₁ κ)
    {WithinDDH : ℕ → DDHRes → F.toPrimeOrderGroupFamily.DDHDistinguisher → Prop}
    {εDDH : ℕ → DDHRes → NNReal} (mapRes : ℕ → Computational.RuntimeBudget → DDHRes)
    (hDDH : Game.IndistinguishableWithin
      (F.toPrimeOrderGroupFamily.ddhRealGame fun n => (gen n).eval)
      (F.toPrimeOrderGroupFamily.ddhRandomGame fun n => (gen n).eval) WithinDDH εDDH)
    (hMap : ∀ κ (b : Computational.RuntimeBudget)
      (Z' : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) AdvQ AdvR)
      (aux : List Bool),
      max (dhMultiDummyReplyCap (descBits κ) (elemBits κ)) (advCap κ) ≤ b.replyCap →
      (∀ κ' z', ProbOracleComp.IsQueryBounded (Z' κ' z') b.env.steps) →
      aux.length ≤ b.auxLen →
      WithinDDH κ (mapRes κ b)
        (dhMultiDistinguisherOfQueryBounded F SID
          (fun _ => ucAbsorbBound (2 * b.env.steps) (qA κ)) A Z' aux)) :
    Computational.ConcreteWitness
      (dhMultiConcreteSource F descDecoder sidDecoder control minCap₁)
      (dhMultiConcreteTarget F descDecoder sidDecoder control minCap₂)
      (dhMultiReal F gen SID) (fkeGroupMulti F gen SID).toProtocol A (compSim (dhMultiSim F SID) A)
      (fun _ b => b)
      (fun κ b =>
        εDDH κ (mapRes κ b) + (∑' d : F.Desc, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
          (10 * (ucAbsorbBound (2 * b.env.steps) (qA κ) + 1) : ℝ≥0) / 2 ^ κ) where
  eligible := ⟨isPPT_compSim_dhMultiSim F descDecoder sidDecoder hA, trivial⟩
  carry κ _ _ _ _ hT := ⟨trivial, (hcap₂ κ).trans hT.2.1, hT.2.2⟩
  bound κ b C Z draw hT := by
    rcases C.eq_empty_or_nonempty with rfl | hNE
    · obtain ⟨_, hmin, hRun⟩ := hT
      have hcapB : max (dhMultiDummyReplyCap (descBits κ) (elemBits κ)) (advCap κ) ≤ b.replyCap :=
        (hcap₁ κ).trans hmin
      obtain ⟨Z', hQ, hBd⟩ := advantage_dhMulti_withinRuntime_le F descDecoder gen sidDecoder
        control A (hDesc κ) (hElem κ) (hA_bd κ) (hAReply κ) hcapB hRun
      refine Game.advantage_bind_le_of_support (draw κ).eval _ _ fun aux haux => ?_
      obtain ⟨hauxL, hAdv⟩ := hBd aux haux
      have hDDH' := hDDH κ (mapRes κ b)
        (dhMultiDistinguisherOfQueryBounded F SID
          (fun _ => ucAbsorbBound (2 * b.env.steps) (qA κ)) A Z' aux)
        (hMap κ b Z' aux hcapB hQ hauxL)
      exact hAdv.trans (by gcongr)
    · exact le_trans ((dhMulti_corrupt_concreteWitness F descDecoder sidDecoder gen control hcap₂
        A hA).bound κ b C Z draw ⟨hNE, hT⟩) bot_le

/-- **Conditional `RuntimeBudget` `ConcreteEmulates` over `dhMultiBoundedConcreteSource`** (rule-2
`..._of_ddh_of_reduction_within` step): certifies every adversary bounded by `qA` calls and
`advCap` reply bits with simulator `compSim (dhMultiSim F SID) A` and identity cost transformer. -/
theorem dhMulti_concreteEmulates_of_ddh_of_reduction_within
    {DDHRes : Type*} (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {descBits elemBits qA advCap minCap₁ minCap₂ : ℕ → ℕ}
    (hDesc : ∀ κ d, d ∈ (gen κ).eval.support → (F.encDesc d).length ≤ descBits κ)
    (hElem : ∀ κ d, d ∈ (gen κ).eval.support →
      ∀ x : F.Carrier d, (F.encode d x).length ≤ elemBits κ)
    (hcap₁ : ∀ κ, max (dhMultiDummyReplyCap (descBits κ) (elemBits κ)) (advCap κ) ≤ minCap₁ κ)
    (hcap₂ : ∀ κ, minCap₂ κ ≤ minCap₁ κ)
    {WithinDDH : ℕ → DDHRes → F.toPrimeOrderGroupFamily.DDHDistinguisher → Prop}
    {εDDH : ℕ → DDHRes → NNReal} (mapRes : ℕ → Computational.RuntimeBudget → DDHRes)
    (hDDH : Game.IndistinguishableWithin
      (F.toPrimeOrderGroupFamily.ddhRealGame fun n => (gen n).eval)
      (F.toPrimeOrderGroupFamily.ddhRandomGame fun n => (gen n).eval) WithinDDH εDDH)
    (hMap : ∀ (A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
        (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR),
      (dhMultiSource F descDecoder sidDecoder control).adversary A →
      (∀ κ, (A κ ∅).IsBounded (qA κ)) →
      (∀ κ, DhMultiNetReplyBounded F descDecoder sidDecoder control
        (descBits κ) (elemBits κ) (advCap κ) A κ) →
      ∀ κ (b : Computational.RuntimeBudget)
        (Z' : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) AdvQ AdvR)
        (aux : List Bool),
        max (dhMultiDummyReplyCap (descBits κ) (elemBits κ)) (advCap κ) ≤ b.replyCap →
        (∀ κ' z', ProbOracleComp.IsQueryBounded (Z' κ' z') b.env.steps) →
        aux.length ≤ b.auxLen →
        WithinDDH κ (mapRes κ b)
          (dhMultiDistinguisherOfQueryBounded F SID
            (fun _ => ucAbsorbBound (2 * b.env.steps) (qA κ)) A Z' aux)) :
    Computational.ConcreteEmulates
      (dhMultiBoundedConcreteSource F descDecoder sidDecoder control descBits elemBits qA advCap
        minCap₁)
      (dhMultiConcreteTarget F descDecoder sidDecoder control minCap₂)
      (dhMultiReal F gen SID) (fkeGroupMulti F gen SID).toProtocol
      (fun _ b => b)
      (fun κ b =>
        εDDH κ (mapRes κ b) + (∑' d : F.Desc, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
          (10 * (ucAbsorbBound (2 * b.env.steps) (qA κ) + 1) : ℝ≥0) / 2 ^ κ) := by
  rintro A ⟨hA, hA_bd, hAReply⟩
  have hw := dhMulti_concreteWitness_of_ddh_of_reduction_within F descDecoder gen sidDecoder control
    A hA hA_bd hAReply hDesc hElem hcap₁ hcap₂ mapRes hDDH (hMap A hA hA_bd hAReply)
  exact ⟨compSim (dhMultiSim F SID) A, hw.eligible, fun κ b C Z draw hT => hw.carry κ b C Z draw hT,
    fun κ b C Z draw hT => hw.bound κ b C Z draw hT⟩

/-! #### 4. Multi-Session `7`-Query and `RuntimeBudget` Separations -/

/-- Explicit `7`-call multi-session environment probing a fixed session `sid₀`: queries party `0`
for `.params` (`d`), triggers party `0` and party `1` `.key` in session `sid₀`, reads both leaked
shares `u, v`, releases slot `0`, reads party `1`'s final key `k`, and outputs `check d u v k`. -/
@[expose] def dhMultiKeyCheckEnv (F : DecodablePrimeOrderGroupFamily) (SID : Type) (sid₀ : SID)
    (check : F.Desc → List Bool → List Bool → List Bool → Bool) :
    Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiRealQ SID) (DhMultiRealR F) := fun _ _ => do
  match ← queryParty (0 : Fin 2) ⟨sid₀, .params⟩ with
  | some (.inl d) =>
    let _ ← queryParty (0 : Fin 2) ⟨sid₀, .key⟩
    let _ ← queryParty (1 : Fin 2) ⟨sid₀, .key⟩
    let ru ← queryAdv (.inr (.inr (.inr ⟨sid₀, .leak 0⟩)))
    let rv ← queryAdv (.inr (.inr (.inr ⟨sid₀, .leak 1⟩)))
    let _ ← queryAdv (.inr (.inr (.inr ⟨sid₀, .release 0⟩)))
    let rk ← queryParty (1 : Fin 2) ⟨sid₀, .key⟩
    match ru, rv, rk with
    | .inr (.inr (.inr (some u))), .inr (.inr (.inr (some v))), some (.inr k) =>
        pure (check d u v k)
    | _, _, _ => pure false
  | _ => pure false

/-- `dhMultiKeyCheckEnv` makes at most `7` queries in total across all branches. -/
theorem dhMultiKeyCheckEnv_isQueryBounded (F : DecodablePrimeOrderGroupFamily) (SID : Type)
    (sid₀ : SID) (check : F.Desc → List Bool → List Bool → List Bool → Bool)
    (κ : ℕ) (aux : List Bool) :
    OracleComp.IsQueryBounded (dhMultiKeyCheckEnv F SID sid₀ check κ aux) 7 := by
  dsimp only [dhMultiKeyCheckEnv, queryParty, queryAdv, ProbOracleComp.query]
  suffices h7 : OracleComp.IsQueryBounded _ (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))) from
    h7.mono (by omega)
  refine OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query _) fun r0 => ?_
  rcases r0 with _ | (d | _)
  · exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
  · refine OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query _) fun _ => ?_
    refine OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query _) fun _ => ?_
    refine OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query _) fun ru => ?_
    refine OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query _) fun rv => ?_
    refine OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query _) fun _ => ?_
    refine OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query _) fun rk => ?_
    rcases ru with _ | (_ | (_ | (_ | _))) <;>
      rcases rv with _ | (_ | (_ | (_ | _))) <;>
      rcases rk with _ | (_ | _) <;>
      exact OracleComp.IsCostBounded.pure _ 0
  · exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)

/-- `dhMultiKeyCheckEnv` satisfies `ucWithinCalls κ qZ` for every call budget `7 ≤ qZ`. -/
theorem dhMultiKeyCheckEnv_withinCalls (F : DecodablePrimeOrderGroupFamily) (SID : Type)
    (sid₀ : SID) (check : F.Desc → List Bool → List Bool → List Bool → Bool)
    (C : Finset (Fin 2)) (aux : List Bool) {κ qZ : ℕ} (hq : 7 ≤ qZ) :
    ucWithinCalls κ qZ { corrupted := C, env := dhMultiKeyCheckEnv F SID sid₀ check, aux } := by
  dsimp only [ucWithinCalls]
  exact (dhMultiKeyCheckEnv_isQueryBounded F SID sid₀ check κ aux).mono hq

/-- In the real multi-session execution `dhMultiReal F gen SID` at `C = ∅`, `dhMultiKeyCheckEnv`
succeeds with probability `1` whenever `check` accepts valid Diffie–Hellman triples on every group
in `(gen κ).eval.support`. -/
private theorem dhMultiReal_keyCheck_eval_d (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (sid₀ : SID)
    (check : F.Desc → List Bool → List Bool → List Bool → Bool) (aux : List Bool) (κ : ℕ)
    (d : F.Desc)
    (hreal_d : ∀ a b : ZMod (F.order d),
      check d (F.encode d (a • F.generator d)) (F.encode d (b • F.generator d))
        (F.encode d ((a * b) • F.generator d)) = true) :
    ((ProbOracleComp.runWith
      (fun q s => Machine.closeEval (((dhMultiRealMachine F gen SID κ ∅).handle q).run s))
      (dhMultiKeyCheckEnv F SID sid₀ check κ aux)
      ({ secParam := κ, desc := d }, fun _ => none)).map Prod.fst) = PMF.pure true := by
  have hnot0 : (0 : Fin 2) ∉ (∅ : Finset (Fin 2)) := Finset.notMem_empty 0
  have hnot1 : (1 : Fin 2) ∉ (∅ : Finset (Fin 2)) := Finset.notMem_empty 1
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  dsimp only [dhMultiKeyCheckEnv, queryParty, queryAdv]
  erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    dhMultiRealMachine_handle_inl_params F gen κ ∅ hnot0 sid₀ _, Machine.closeEval_pure,
    PMF.pure_bind]
  erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    dhMultiRealMachine_handle_inl_key F gen κ ∅ hnot0 sid₀ _ _, PMF.map_bind, PMF.bind_bind]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun e _ => ?_).trans (PMF.bind_const _ _)
  simp only [Function.comp_def, PMF.pure_bind, dhMultiRealKeyStep, DhSessionState.started,
    DhSessionState.setStarted, AuthSlot.submit, assocGet, List.find?_nil, Option.map_none,
    Option.getD, DuplexState.get, DuplexState.set, Fin.isValue, ↓reduceIte, Option.isNone_none,
    Bool.not_false, Bool.and_self]
  erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    dhMultiRealMachine_handle_inl_key F gen κ ∅ hnot1 sid₀ _ _]
  erw [assocGet_assocSet_self, Function.update_self]
  simp only [Option.getD, dhResolveExps, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind,
    dhMultiRealKeyStep, DhSessionState.started, DhSessionState.setStarted, AuthSlot.submit,
    DuplexState.get, DuplexState.set, Fin.isValue, h01, Bool.not_false, Option.isNone_none,
    Bool.and_self, ↓reduceIte]
  erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    dhMultiRealMachine_handle_inr_inr_inr]
  simp only [Option.getD, Function.update_self, Function.update_idem, PMF.pure_bind,
    DuplexState.routed, routedPure, routeNet, DuplexState.backdoor, StateT.run, Functor.map,
    StateT.map, StateT.mk, Bind.bind, Pure.pure, Id.run, pure, DuplexState.get, Fin.isValue,
    ↓reduceIte]
  erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    dhMultiRealMachine_handle_inr_inr_inr]
  simp only [Option.getD, Function.update_self, Function.update_idem, PMF.pure_bind,
    DuplexState.routed, routedPure, routeNet, DuplexState.backdoor, StateT.run, Functor.map,
    StateT.map, StateT.mk, Bind.bind, Pure.pure, Id.run, pure, DuplexState.get, Fin.isValue, h01,
    ↓reduceIte]
  erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    dhMultiRealMachine_handle_inr_inr_inr]
  simp only [Option.getD, Function.update_self, Function.update_idem, PMF.pure_bind,
    DuplexState.routed, routedPure, routeNet, DuplexState.backdoor, StateT.run, Functor.map,
    StateT.map, StateT.mk, Bind.bind, Pure.pure, Id.run, pure, DuplexState.get, DuplexState.set,
    AuthSlot.release, Fin.isValue, Option.isSome_some, ↓reduceIte]
  erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    dhMultiRealMachine_handle_inl_key F gen κ ∅ hnot1 sid₀ _ _]
  erw [assocGet_assocSet_self, Function.update_self]
  dsimp only [Option.getD, dhResolveExps, dhMultiRealKeyStep, DhSessionState.started,
    DhSessionState.setStarted, DuplexState.routed, routedPure, routeNet, DuplexState.backdoor,
    AuthSlot.submit, AuthSlot.release, Id.run, StateT.mk, StateT.run, StateT.bind, StateT.pure,
    StateT.map, Functor.map, Bind.bind, Pure.pure, pure, AuthSlot.read, DuplexState.get,
    DuplexState.set]
  simp only [Fin.isValue, sub_self, ↓reduceIte, one_ne_zero, Bool.not_true, Bool.false_eq_true,
    Option.bind_some, assocSet_assocSet_self, Function.update_idem, dvd_refl, Nat.mod_mod_of_dvd,
    PFunctor.FreeM.pure_eq_pure, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind,
    shareWord_eq_encode]
  erw [deriveKey_eq_decode, F.decode_encode, Option.map_some]
  dsimp only
  have hcheck (a b : ZMod (F.order d)) :
      check d (F.encode d (a • F.generator d)) (F.encode d (b • F.generator d))
        (F.encode d ((b * a) • F.generator d)) = true := by
    rw [mul_comm]; exact hreal_d a b
  erw [smul_smul, hcheck, ProbOracleComp.runWith_pure, PMF.pure_map]

theorem succProbability_ucDummyGame_dhMultiReal_keyCheck_eq_one
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) (SID : Type) [DecidableEq SID]
    (sid₀ : SID) (check : F.Desc → List Bool → List Bool → List Bool → Bool) (aux : List Bool)
    (κ : ℕ)
    (hreal : ∀ d ∈ (gen κ).eval.support, ∀ a b : ZMod (F.order d),
      check d (F.encode d (a • F.generator d)) (F.encode d (b • F.generator d))
        (F.encode d ((a * b) • F.generator d)) = true) :
    (ucDummyGame (dhMultiReal F gen SID)
      { corrupted := ∅, env := dhMultiKeyCheckEnv F SID sid₀ check, aux } κ).succProbability =
      1 := by
  dsimp only [ucDummyGame, ucGame]
  rw [exec_dummyAdversary]
  change Game.succProbability ((dhMultiRealMachine F gen SID κ ∅).run
    (dhMultiKeyCheckEnv F SID sid₀ check κ aux)).eval = 1
  rw [SSP.eval_run_eq_runWith]
  have hinit : (dhMultiRealMachine F gen SID κ ∅).init =
      gen κ >>= fun d => pure ({ secParam := κ, desc := d }, fun _ => none) := by
    uc_norm [dhMultiRealMachine, corruptRouter, dhMultiReal, compose, dhMultiProtocol,
      hybridWrap, Machine.comp, IdealFunctionality.multiSessionProtocol]
  erw [hinit, ProbComp.eval_bind, PMF.bind_bind]
  have hstep : ∀ d ∈ (gen κ).eval.support,
      ((ProbComp.eval (pure ({ secParam := κ, desc := d }, fun _ => none) :
          ProbComp (DhMultiState F SID × (SID → Option DuplexState)))).bind fun s =>
        (ProbOracleComp.runWith
          (fun q s => Machine.closeEval (((dhMultiRealMachine F gen SID κ ∅).handle q).run s))
          (dhMultiKeyCheckEnv F SID sid₀ check κ aux) s).map Prod.fst) = PMF.pure true :=
    fun d hd => by
      erw [ProbComp.eval_pure, PMF.pure_bind]
      exact dhMultiReal_keyCheck_eval_d F gen sid₀ check aux κ d (hreal d hd)
  erw [(Probability.PMF.bind_congr_on_support _ _ _ hstep).trans (PMF.bind_const _ _)]
  simp [Game.succProbability]

private noncomputable def updSidKey (k : List Bool) (st : KeState) : KeState :=
  if !st.external then { st with key := st.key.map (fun _ => k) } else st

private noncomputable def setSidKey (F : DecodablePrimeOrderGroupFamily)
    {SID : Type} [DecidableEq SID] (sid₀ : SID) (k : List Bool)
    (ke : KeGroupMultiState F SID) : KeGroupMultiState F SID :=
  if ke.external then ke
  else
    { ke with
      sessions := ke.sessions.map fun p => (p.1, if p.1 = sid₀ then updSidKey k p.2 else p.2) }

private theorem assocGet_map_setSidKey {SID : Type} [DecidableEq SID]
    (tbl : List (SID × KeState)) (sid₀ sid : SID) (upd : KeState → KeState) :
    assocGet (tbl.map fun p => (p.1, if p.1 = sid₀ then upd p.2 else p.2)) sid =
      (assocGet tbl sid).map fun st => if sid = sid₀ then upd st else st := by
  induction tbl with
  | nil => simp [assocGet]
  | cons p rest ih =>
    rcases p with ⟨s, v⟩
    by_cases hsid : s = sid
    · subst hsid; by_cases hs : s = sid₀ <;> simp [assocGet, hs]
    · simpa [assocGet, hsid] using ih

private theorem map_setSidKey_assocSet {SID : Type} [DecidableEq SID]
    (tbl : List (SID × KeState)) (sid₀ sid : SID) (upd : KeState → KeState) (v : KeState) :
    (assocSet tbl sid v).map (fun p => (p.1, if p.1 = sid₀ then upd p.2 else p.2)) =
      assocSet (tbl.map fun p => (p.1, if p.1 = sid₀ then upd p.2 else p.2)) sid
        (if sid = sid₀ then upd v else v) := by
  dsimp only [assocSet]
  rw [List.map_cons]
  congr 1
  induction tbl with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨s, u⟩
    by_cases hne : s = sid <;> simp [hne, ih]

private theorem keState_backdoor_external_true (dom : ℕ → List Bool → Bool)
    (bq : KeBackdoor) (s : KeState) (hs : s.external = true) :
    (KeState.backdoor dom bq s).2.external = true := by
  cases bq with
  | status => simp [KeState.backdoor, hs]
  | deliver i =>
    dsimp only [KeState.backdoor, KeState.setOut]
    split_ifs <;> simp [hs]
  | setKey k =>
    dsimp only [KeState.backdoor]
    split_ifs <;> simp [hs]

private theorem keState_backdoor_map_key_of_external_false (dom : ℕ → List Bool → Bool)
    (bq : KeBackdoor) (k : List Bool) (s : KeState) (hs : s.external = false) :
    KeState.backdoor dom bq { s with key := s.key.map (fun _ => k) } =
      let res := KeState.backdoor dom bq s
      (res.1, { res.2 with key := res.2.key.map (fun _ => k) }) := by
  cases bq with
  | status => simp [KeState.backdoor]
  | deliver i =>
    dsimp only [KeState.backdoor, KeState.setOut]
    simp only [Option.isSome_map]
    split_ifs <;> simp
  | setKey k' => simp [KeState.backdoor, hs]

private def DhKeStageInv (F : DecodablePrimeOrderGroupFamily) {SID : Type} [DecidableEq SID]
    (d : F.Desc) (sid₀ : SID) (ke : KeGroupMultiState F SID) : Prop :=
  ke.external = false ∧ ke.desc = d ∧
    ∃ st, assocGet ke.sessions sid₀ = some st ∧ st.external = false ∧ st.key = some []

private theorem setSidKey_fkeGroupMulti_comm_backdoor_eq (F : DecodablePrimeOrderGroupFamily)
    {SID : Type} [DecidableEq SID] (sid₀ : SID) (k : List Bool) (bq : KeBackdoor)
    (ke : KeGroupMultiState F SID) (hextf : ke.external = false) :
    (KeState.backdoor (fun _ w => F.isElem (ke.desc, w)) bq
        (assocGet (setSidKey F sid₀ k ke).sessions sid₀ |>.getD
          (setSidKey F sid₀ k ke).emptySession)).1 =
      (KeState.backdoor (fun _ w => F.isElem (ke.desc, w)) bq
        (assocGet ke.sessions sid₀ |>.getD ke.emptySession)).1 ∧
    ({ setSidKey F sid₀ k ke with
      sessions := assocSet (setSidKey F sid₀ k ke).sessions sid₀
        (KeState.backdoor (fun _ w => F.isElem (ke.desc, w)) bq
          (assocGet (setSidKey F sid₀ k ke).sessions sid₀ |>.getD
            (setSidKey F sid₀ k ke).emptySession)).2 } : KeGroupMultiState F SID) =
      setSidKey F sid₀ k ({ ke with
        sessions := assocSet ke.sessions sid₀
          (KeState.backdoor (fun _ w => F.isElem (ke.desc, w)) bq
            (assocGet ke.sessions sid₀ |>.getD ke.emptySession)).2 } :
        KeGroupMultiState F SID) := by
  dsimp only [setSidKey]
  simp only [hextf, Bool.false_eq_true, ↓reduceIte, assocGet_map_setSidKey]
  cases hget : assocGet ke.sessions sid₀ with
  | none =>
    have h0 : ke.emptySession.external = false := by
      simp [KeGroupMultiState.emptySession, hextf]
    obtain ⟨hext', hkey'⟩ := dhKeState_backdoor_external_false
      (fun _ w => F.isElem (ke.desc, w)) bq ke.emptySession h0
    simp only [KeGroupMultiState.emptySession, hextf] at hext' hkey'
    simp only [Option.map_none, Option.getD_none, KeGroupMultiState.emptySession, hextf]
    erw [map_setSidKey_assocSet]
    rcases hbd : KeState.backdoor (fun _ w => F.isElem (ke.desc, w)) bq
        { secParam := ke.secParam, external := false, key := none } with ⟨⟨rq0, rq1⟩, rs⟩
    rw [hbd] at hext' hkey'; dsimp only at hext' hkey'
    cases rs; dsimp only at hext' hkey'
    simp [updSidKey, hext', hkey']
  | some st =>
    by_cases hst : st.external = true
    · have hext' := keState_backdoor_external_true (fun _ w => F.isElem (ke.desc, w)) bq st hst
      simp only [Option.map_some, Option.getD_some]
      erw [map_setSidKey_assocSet]
      simp [updSidKey, hst, hext']
    · have hstf : st.external = false := Bool.eq_false_iff.mpr hst
      obtain ⟨hext', _⟩ := dhKeState_backdoor_external_false
        (fun _ w => F.isElem (ke.desc, w)) bq st hstf
      have hbk := keState_backdoor_map_key_of_external_false
        (fun _ w => F.isElem (ke.desc, w)) bq k st hstf
      have htrue : (!st.external) = true := by simp [hstf]
      have htrue' : (!(KeState.backdoor (fun _ w => F.isElem (ke.desc, w)) bq
          st).2.external) = true := by simp [hext']
      simp only [Option.map_some, Option.getD_some]
      erw [map_setSidKey_assocSet]
      simp only [↓reduceIte, updSidKey, htrue, htrue']
      rw [hbk]
      dsimp only
      exact ⟨rfl, rfl⟩

private theorem setSidKey_fkeGroupMulti_comm (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (sid₀ : SID) (k : List Bool)
    (κ : ℕ) (q : RoutedNetQ 2 (SubSessionInput SID KeGroupInput) (KeMultiBackdoor SID))
    (ke : KeGroupMultiState F SID) :
    ((corruptRouter ∅ ((fkeGroupMulti F gen SID).toProtocol κ ∅)).handle (.inr q)).run
        (setSidKey F sid₀ k ke) =
      Prod.map id (setSidKey F sid₀ k) <$>
        ((corruptRouter ∅ ((fkeGroupMulti F gen SID).toProtocol κ ∅)).handle (.inr q)).run ke := by
  rcases q with ⟨i, req⟩ | (⟨⟩ | ⟨sid, bq⟩)
  · simp only [corruptRouter_handle_inr_inl_of_notMem _ _ (Finset.notMem_empty i)]
    rfl
  · simp only [corruptRouter_handle_inr_inr, fkeGroupMulti, IdealFunctionality.toProtocol,
      KeGroupMultiState.backdoor]
    have hmp : ∀ {α β : Type} (f : α → β) (x : α),
        PFunctor.FreeM.map f (pure x : ProbOracleComp OracleSpec.empty α) = pure (f x) :=
      fun f x => map_pure (f := ProbOracleComp OracleSpec.empty) f x
    cases h : ke.external <;>
      (simp only [setSidKey, h, Bool.false_eq_true, ↓reduceIte, StateT.run, Functor.map, StateT.map,
        ProbOracleComp.sample_pure, hmp, pure_bind, Prod.map_apply, id_eq]
       rfl)
  · simp only [corruptRouter_handle_inr_inr, fkeGroupMulti, IdealFunctionality.toProtocol,
      KeGroupMultiState.backdoor]
    have hmp : ∀ {α β : Type} (f : α → β) (x : α),
        PFunctor.FreeM.map f (pure x : ProbOracleComp OracleSpec.empty α) = pure (f x) :=
      fun f x => map_pure (f := ProbOracleComp OracleSpec.empty) f x
    by_cases hext : ke.external = true
    · simp only [setSidKey, hext, ↓reduceIte, StateT.run, Functor.map, StateT.map,
        ProbOracleComp.sample_pure, hmp, pure_bind, Prod.map_apply, id_eq]
      rfl
    · have hextf : ke.external = false := Bool.eq_false_iff.mpr hext
      simp only [StateT.run, StateT.map, Functor.map, ProbOracleComp.sample_pure, hmp, pure_bind,
        Prod.map_apply, id_eq]
      by_cases hsid : sid = sid₀
      · subst hsid
        have heq := setSidKey_fkeGroupMulti_comm_backdoor_eq F sid k bq ke hextf
        have hdesc : (setSidKey F sid k ke).desc = ke.desc := by
          dsimp only [setSidKey]; simp [hextf]
        apply congrArg (pure : _ → ProbOracleComp OracleSpec.empty _)
        refine Prod.ext (congrArg Sum.inr ?_) ?_
        · simp only [hdesc, heq.1]
        · exact (congrArg (fun d => ({ setSidKey F sid k ke with
            sessions := assocSet (setSidKey F sid k ke).sessions sid
              (KeState.backdoor (fun _ w => F.isElem (d, w)) bq
                ((assocGet (setSidKey F sid k ke).sessions sid).getD
                  (setSidKey F sid k ke).emptySession)).2 } : KeGroupMultiState F SID))
            hdesc).trans heq.2
      · dsimp only [setSidKey]
        simp only [hextf, Bool.false_eq_true, ↓reduceIte, assocGet_map_setSidKey]
        cases hget : assocGet ke.sessions sid <;>
          simp only [Option.map_none, Option.map_some, Option.getD_none, Option.getD_some,
            hsid, ↓reduceIte, KeGroupMultiState.emptySession, hextf] <;>
          erw [map_setSidKey_assocSet] <;>
          simp only [hsid, ↓reduceIte] <;>
          rfl

private theorem runFrom_liftNet_setSidKey (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (sid₀ : SID) (k : List Bool)
    (κ : ℕ) {α : Type} (prog : ProbOracleComp (netSpec (RoutedNetQ 2
      (SubSessionInput SID KeGroupInput) (KeMultiBackdoor SID)) (KeGroupNetR F)) α)
    (ke : KeGroupMultiState F SID) :
    (corruptRouter ∅ ((fkeGroupMulti F gen SID).toProtocol κ ∅)).runFrom (liftNet prog)
        (setSidKey F sid₀ k ke) =
      Prod.map id (setSidKey F sid₀ k) <$>
        (corruptRouter ∅ ((fkeGroupMulti F gen SID).toProtocol κ ∅)).runFrom (liftNet prog) ke := by
  change (corruptRouter ∅ ((fkeGroupMulti F gen SID).toProtocol κ ∅)).State at ke
  induction prog using ProbOracleComp.induction generalizing ke with
  | pure a =>
    dsimp only [liftNet]
    erw [Machine.liftRightProgram_pure, Machine.runFrom_pure, Machine.runFrom_pure]; rfl
  | query_bind q cont ih =>
    dsimp only [liftNet]
    erw [Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
      Machine.runFrom_bind, Machine.runFrom_query,
      Machine.runFrom_bind, Machine.runFrom_query,
      setSidKey_fkeGroupMulti_comm F gen sid₀ k κ q ke]
    erw [bind_map_left, map_bind]
    exact bind_congr fun p => ih p.1 p.2
  | sample_bind c cont ih =>
    dsimp only [liftNet]
    erw [Machine.liftRightProgram_bind, Machine.liftRightProgram_sample,
      Machine.runFrom_bind, Machine.runFrom_sample,
      Machine.runFrom_bind, Machine.runFrom_sample]
    simp only [bind_map_left]
    exact bind_congr fun a => ih a ke

private theorem dhKeStageInv_inr_step (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (d : F.Desc) (sid₀ : SID)
    (κ : ℕ) (S : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (KeMultiBackdoor SID) (KeGroupStatus F) (DhMultiRealQ SID) (DhMultiRealR F))
    (q : DhMultiRealQ SID) (sA : (S κ ∅).State) (ke : KeGroupMultiState F SID)
    (hinv : DhKeStageInv F d sid₀ ke)
    (r : DhMultiRealR F) (sA' : (S κ ∅).State) (ke' : KeGroupMultiState F SID)
    (hr : (r, (sA', ke')) ∈ (Machine.closeEval (((execMachine (fkeGroupMulti F gen SID).toProtocol
      S κ ∅).handle (.inr q)).run (sA, ke))).support) :
    DhKeStageInv F d sid₀ ke' := by
  erw [execMachine_handle_inr, Machine.closeEval_map, PMF.mem_support_map_iff] at hr
  obtain ⟨⟨⟨r1, sA1⟩, ke1⟩, hz, heq⟩ := hr
  obtain ⟨_, hst⟩ := Prod.mk.inj heq; obtain ⟨_, rfl⟩ := Prod.mk.inj hst
  erw [closeEval_runFrom_liftNet] at hz
  refine probRunWith_invariant _ (DhKeStageInv F d sid₀) (fun q0 s h0 y hy => ?_) _ ke hinv _ _ hz
  rcases h0 with ⟨hext, hdesc, st0, hst0, hst0_ext, hk0⟩
  rcases q0 with ⟨i, req⟩ | (⟨⟨⟩⟩ | ⟨sid, bq⟩)
  · rw [corruptRouter_handle_inr_inl_of_notMem _ _ (Finset.notMem_empty i)] at hy
    change y ∈ (Machine.closeEval (pure (.inl none, s))).support at hy
    rw [Machine.closeEval_pure, PMF.mem_support_pure_iff] at hy
    rw [hy]; exact ⟨hext, hdesc, st0, hst0, hst0_ext, hk0⟩
  · erw [corruptRouter_handle_inr_inr, StateT.run_map, Machine.closeEval_map] at hy
    have h0 : (((fkeGroupMulti F gen SID).toProtocol κ ∅).handle (.inr (.inl ()))).run s =
        pure ({ desc := s.desc, req0 := false, req1 := false }, s) := by
      simp [fkeGroupMulti, IdealFunctionality.toProtocol, KeGroupMultiState.backdoor, StateT.run,
        ProbOracleComp.sample_pure]
    erw [h0, Machine.closeEval_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hy
    rw [hy]; exact ⟨hext, hdesc, st0, hst0, hst0_ext, hk0⟩
  · erw [corruptRouter_handle_inr_inr, StateT.run_map, Machine.closeEval_map] at hy
    by_cases hsid : sid = sid₀
    · subst hsid
      obtain ⟨hext', hkb⟩ := dhKeState_backdoor_external_false
        (fun _ w => F.isElem (s.desc, w)) bq st0 hst0_ext
      let st := KeState.backdoor (fun _ w => F.isElem (s.desc, w)) bq st0
      have hstep : (((fkeGroupMulti F gen SID).toProtocol κ ∅).handle
          (.inr (.inr ⟨sid, bq⟩))).run s =
          pure ({ desc := s.desc, req0 := st.1.1, req1 := st.1.2 },
            { s with sessions := assocSet s.sessions sid st.2 }) := by
        simp [fkeGroupMulti, IdealFunctionality.toProtocol, KeGroupMultiState.backdoor,
          StateT.run, ProbOracleComp.sample_pure, hst0, st]
      erw [hstep, Machine.closeEval_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hy
      rw [hy]
      exact ⟨hext, hdesc, _, assocGet_assocSet_self _ _ _, hext', hkb ▸ hk0⟩
    · let st := KeState.backdoor (fun _ w => F.isElem (s.desc, w)) bq
        ((assocGet s.sessions sid).getD s.emptySession)
      have hstep : (((fkeGroupMulti F gen SID).toProtocol κ ∅).handle
          (.inr (.inr ⟨sid, bq⟩))).run s =
          pure ({ desc := s.desc, req0 := st.1.1, req1 := st.1.2 },
            { s with sessions := assocSet s.sessions sid st.2 }) := by
        simp [fkeGroupMulti, IdealFunctionality.toProtocol, KeGroupMultiState.backdoor,
          StateT.run, ProbOracleComp.sample_pure, st]
      erw [hstep, Machine.closeEval_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hy
      rw [hy]; dsimp only
      exact ⟨hext, hdesc, st0, (assocGet_assocSet_ne _ (Ne.symm hsid) _).symm ▸ hst0, hst0_ext, hk0⟩

private theorem dhMultiIdeal_keyCheck_stage_le (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (sid₀ : SID)
    (S : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (KeMultiBackdoor SID) (KeGroupStatus F) (DhMultiRealQ SID) (DhMultiRealR F))
    (check : F.Desc → List Bool → List Bool → List Bool → Bool) (κ : ℕ) (d : F.Desc)
    (huniq_d : ∀ u v w₁ w₂, check d u v w₁ = true → check d u v w₂ = true → w₁ = w₂)
    (ru rv : DhMultiRealR F) (s3A : (S κ ∅).State)
    (s3ke : KeGroupMultiState F SID) (hinv : DhKeStageInv F d sid₀ s3ke) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
      (Machine.closeEval (((execMachine (fkeGroupMulti F gen SID).toProtocol S κ ∅).handle
        (.inl (1, ⟨sid₀, .key⟩))).run
        (s3A, setSidKey F sid₀ (F.encode d (c • F.generator d)) s3ke))).map fun (rk, _) =>
        match ru, rv, rk with
        | .inr (.inr (.inr (some u))), .inr (.inr (.inr (some v))), some (.inr k') => check d u v k'
        | _, _, _ => false) true ≤ (F.order d : ℝ≥0∞)⁻¹ := by
  have hnot1 : (1 : Fin 2) ∉ (∅ : Finset (Fin 2)) := Finset.notMem_empty 1
  change (liftAdversary (n := 2) (In := SubSessionInput SID KeGroupInput)
    (Out := F.Desc ⊕ List Bool) (S κ ∅)).State at s3A
  rcases hinv with ⟨hext, hdesc, st3, hst3, hst3_ext, hk3⟩
  by_cases hu : ∃ u, ru = .inr (.inr (.inr (some u)))
  · by_cases hv : ∃ v, rv = .inr (.inr (.inr (some v)))
    · obtain ⟨u, rfl⟩ := hu; obtain ⟨v, rfl⟩ := hv
      have hstep : ∀ c : ZMod (F.order d),
          (Machine.closeEval (((execMachine (fkeGroupMulti F gen SID).toProtocol S κ ∅).handle
            (.inl (1, ⟨sid₀, .key⟩))).run
            (s3A, setSidKey F sid₀ (F.encode d (c • F.generator d)) s3ke))).map
            (fun (rk, _) => match (.inr (.inr (.inr (some u))) : DhMultiRealR F),
                (.inr (.inr (.inr (some v))) : DhMultiRealR F), rk with
              | .inr (.inr (.inr (some u))), .inr (.inr (.inr (some v))), some (.inr k') =>
                  check d u v k'
              | _, _, _ => false) =
          PMF.pure (if st3.out1 then check d u v (F.encode d (c • F.generator d)) else false) := by
        intro c
        erw [execMachine_handle_inl_of_notMem _ _ _ _ hnot1, Machine.closeEval_map]
        simp only [fkeGroupMulti, IdealFunctionality.toProtocol, KeGroupMultiState.input,
          KeGroupMultiState.resolveKey, setSidKey, hext, Bool.false_eq_true, ↓reduceIte,
          StateT.run]
        rw [assocGet_map_setSidKey, hst3]
        simp [updSidKey, hst3_ext, hk3, hdesc, KeState.input, KeState.setReq, KeState.out,
          ProbOracleComp.sample_pure, Machine.closeEval_pure, PMF.pure_map]
        by_cases hout : st3.out1 <;> simp [hout]
      refine le_of_eq_of_le (congrArg (fun p : PMF Bool => p true)
        (congrArg (PMF.bind (PMF.uniformOfFintype (ZMod (F.order d)))) (funext hstep))) ?_
      by_cases hout : st3.out1
      · simp only [hout, ↓reduceIte]
        have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
        have hcard : (F.order d : ℝ≥0∞)⁻¹ = (Fintype.card (ZMod (F.order d)) : ℝ≥0∞)⁻¹ := by
          simp [ZMod.card]
        rw [hcard]
        refine Probability.PMF.uniformOfFintype_bind_pure_apply_true_le fun c₁ hc₁ c₂ hc₂ => ?_
        exact F.smul_generator_injective d (F.encode_injective d (huniq_d u v _ _ hc₁ hc₂))
      · simp [hout]
    · refine le_of_eq_of_le (congrArg (fun p : PMF Bool => p true)
        (congrArg (PMF.bind (PMF.uniformOfFintype (ZMod (F.order d))))
          (funext (g := fun _ => PMF.pure false) fun _ =>
            (congrArg
              (fun f : Option (F.Desc ⊕ List Bool) × (S κ ∅).State ×
                  KeGroupMultiState F SID → Bool => PMF.map f _)
              (funext (g := Function.const _ false) fun ⟨rk, _⟩ => by
                rcases ru with _ | _ | _ | (_ | u) <;> rcases rv with _ | _ | _ | (_ | v) <;>
                  rcases rk with _ | (_ | k)
                all_goals first | rfl | exact False.elim (hv ⟨_, rfl⟩))).trans
              (PMF.map_const _ false)))) (by simp [PMF.bind_const])
  · refine le_of_eq_of_le (congrArg (fun p : PMF Bool => p true)
      (congrArg (PMF.bind (PMF.uniformOfFintype (ZMod (F.order d))))
        (funext (g := fun _ => PMF.pure false) fun _ =>
          (congrArg
            (fun f : Option (F.Desc ⊕ List Bool) × (S κ ∅).State ×
                KeGroupMultiState F SID → Bool => PMF.map f _)
            (funext (g := Function.const _ false) fun ⟨rk, _⟩ => by
              rcases ru with _ | _ | _ | (_ | u) <;> rcases rv with _ | _ | _ | (_ | v) <;>
                rcases rk with _ | (_ | k)
              all_goals first | rfl | exact False.elim (hu ⟨_, rfl⟩))).trans
            (PMF.map_const _ false)))) (by simp [PMF.bind_const])

private noncomputable def dhMultiIdealKeyCheckStage (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (sid₀ : SID)
    (S : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (KeMultiBackdoor SID) (KeGroupStatus F) (DhMultiRealQ SID) (DhMultiRealR F))
    (κ : ℕ)
    (sS : (liftAdversary (n := 2) (In := SubSessionInput SID KeGroupInput)
      (Out := F.Desc ⊕ List Bool) (S κ ∅)).State)
    (ke2 : KeGroupMultiState F SID) :
    PMF (DhMultiRealR F × DhMultiRealR F ×
      (liftAdversary (n := 2) (In := SubSessionInput SID KeGroupInput)
        (Out := F.Desc ⊕ List Bool) (S κ ∅)).State ×
      KeGroupMultiState F SID) :=
  (Machine.closeEval (((execMachine (fkeGroupMulti F gen SID).toProtocol S κ ∅).handle
      (.inr (.inr (.inr (.inr ⟨sid₀, .leak 0⟩))))).run (sS, ke2))).bind fun (ru, s1) =>
    (Machine.closeEval (((execMachine (fkeGroupMulti F gen SID).toProtocol S κ ∅).handle
      (.inr (.inr (.inr (.inr ⟨sid₀, .leak 1⟩))))).run s1)).bind fun (rv, s2) =>
    (Machine.closeEval (((execMachine (fkeGroupMulti F gen SID).toProtocol S κ ∅).handle
      (.inr (.inr (.inr (.inr ⟨sid₀, .release 0⟩))))).run s2)).map fun (_, s3) => (ru, rv, s3)

private noncomputable def dhIdealState (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID]
    (S : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (KeMultiBackdoor SID) (KeGroupStatus F) (DhMultiRealQ SID) (DhMultiRealR F))
    (κ : ℕ) (sid₀ : SID) (k : List Bool)
    (sA : (liftAdversary (n := 2) (In := SubSessionInput SID KeGroupInput)
      (Out := F.Desc ⊕ List Bool) (S κ ∅)).State)
    (ke : KeGroupMultiState F SID) :
    (execMachine (fkeGroupMulti F gen SID).toProtocol S κ ∅).State :=
  (sA, setSidKey F sid₀ k ke)

private theorem dhMultiIdeal_keyCheck_pull (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (sid₀ : SID)
    (S : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (KeMultiBackdoor SID) (KeGroupStatus F) (DhMultiRealQ SID) (DhMultiRealR F))
    (κ : ℕ) (d : F.Desc)
    (sS : (liftAdversary (n := 2) (In := SubSessionInput SID KeGroupInput)
      (Out := F.Desc ⊕ List Bool) (S κ ∅)).State)
    (k : List Bool)
    (post : DhMultiRealR F → DhMultiRealR F → Option (F.Desc ⊕ List Bool) →
      ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
        (DhMultiRealQ SID) (DhMultiRealR F)) Bool)
    (bpost : DhMultiRealR F → DhMultiRealR F → Option (F.Desc ⊕ List Bool) → Bool)
    (hpost : ∀ ru rv rk, post ru rv rk = pure (bpost ru rv rk)) :
    let st1 : KeState :=
      { secParam := κ, external := false, key := some [], req0 := true, req1 := false,
        out0 := false, out1 := false }
    let st2 : KeState :=
      { secParam := κ, external := false, key := some [], req0 := true, req1 := true,
        out0 := false, out1 := false }
    let ke1 : KeGroupMultiState F SID :=
      { secParam := κ, external := false, desc := d, sessions := assocSet [] sid₀ st1 }
    let ke2 : KeGroupMultiState F SID :=
      { secParam := κ, external := false, desc := d, sessions := assocSet ke1.sessions sid₀ st2 }
    ((ProbOracleComp.runWith
      (fun q s =>
        Machine.closeEval
          (((execMachine (fkeGroupMulti F gen SID).toProtocol S κ ∅).handle q).run s))
      (do
        let _ ← ProbOracleComp.query
          (spec := execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
            (DhMultiRealQ SID) (DhMultiRealR F))
          (Sum.inl (1, ⟨sid₀, .key⟩))
        let ru ← ProbOracleComp.query
          (spec := execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
            (DhMultiRealQ SID) (DhMultiRealR F))
          (.inr (.inr (.inr (.inr ⟨sid₀, .leak 0⟩))))
        let rv ← ProbOracleComp.query
          (spec := execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
            (DhMultiRealQ SID) (DhMultiRealR F))
          (.inr (.inr (.inr (.inr ⟨sid₀, .leak 1⟩))))
        let _ ← ProbOracleComp.query
          (spec := execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
            (DhMultiRealQ SID) (DhMultiRealR F))
          (.inr (.inr (.inr (.inr ⟨sid₀, .release 0⟩))))
        let rk ← ProbOracleComp.query
          (spec := execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
            (DhMultiRealQ SID) (DhMultiRealR F))
          (Sum.inl (1, ⟨sid₀, .key⟩))
        post ru rv rk)
      (dhIdealState F gen S κ sid₀ k sS ke1)).map Prod.fst) =
    (dhMultiIdealKeyCheckStage F gen sid₀ S κ sS ke2).bind fun (ru, rv, (s3A, s3ke)) =>
      (Machine.closeEval (((execMachine (fkeGroupMulti F gen SID).toProtocol S κ ∅).handle
        (.inl (1, ⟨sid₀, .key⟩))).run
        (dhIdealState F gen S κ sid₀ k s3A s3ke))).map fun (rk, _) =>
        bpost ru rv rk := by
  intro st1 st2 ke1 ke2
  have hnot1 : (1 : Fin 2) ∉ (∅ : Finset (Fin 2)) := Finset.notMem_empty 1
  dsimp only [dhIdealState]
  have hcomm_inr : ∀ q (sA' : (liftAdversary (n := 2) (In := SubSessionInput SID KeGroupInput)
      (Out := F.Desc ⊕ List Bool) (S κ ∅)).State) ke',
      Machine.closeEval (((execMachine (fkeGroupMulti F gen SID).toProtocol S κ ∅).handle
        (.inr q)).run (sA', setSidKey F sid₀ k ke')) =
        PMF.map (fun (r, (sA'', ke'')) => (r, (sA'', setSidKey F sid₀ k ke'')))
          (Machine.closeEval (((execMachine (fkeGroupMulti F gen SID).toProtocol S κ ∅).handle
            (.inr q)).run (sA', ke'))) := by
    intro q sA' ke'
    erw [execMachine_handle_inr, Machine.closeEval_map, runFrom_liftNet_setSidKey,
      Machine.closeEval_map, execMachine_handle_inr, Machine.closeEval_map, PMF.map_comp,
      PMF.map_comp]
    rfl
  have hstep3 : Machine.closeEval (((execMachine (fkeGroupMulti F gen SID).toProtocol S κ ∅).handle
      (.inl (1, ⟨sid₀, .key⟩))).run (sS, setSidKey F sid₀ k ke1)) =
      PMF.pure (none, (sS, setSidKey F sid₀ k ke2)) := by
    erw [execMachine_handle_inl_of_notMem _ _ _ _ hnot1, Machine.closeEval_map]
    simp [fkeGroupMulti, IdealFunctionality.toProtocol, KeGroupMultiState.input,
      KeGroupMultiState.resolveKey, ke1, ke2, st1, st2, setSidKey, updSidKey, assocGet,
      assocSet, KeState.input, KeState.setReq, KeState.out, StateT.run, ProbOracleComp.sample_pure,
      Machine.closeEval_pure, PMF.pure_map]; rfl
  erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hstep3, PMF.pure_bind]
  dsimp only [Function.comp]
  erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hcomm_inr, PMF.bind_map,
    PMF.map_bind, PMF.bind_bind]
  dsimp only [Function.comp]
  refine congrArg _ (funext fun (ru, s1A, s1ke) => ?_)
  erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hcomm_inr, PMF.bind_map,
    PMF.map_bind, PMF.bind_bind]
  dsimp only [Function.comp]
  refine congrArg _ (funext fun (rv, s2A, s2ke) => ?_)
  erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hcomm_inr, PMF.bind_map,
    PMF.map_bind, PMF.bind_map]
  dsimp only [Function.comp]
  refine congrArg _ (funext fun (_, s3A, s3ke) => ?_)
  dsimp only
  erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
  dsimp only [Function.comp]
  conv_rhs => erw [← PMF.bind_pure_comp]
  refine congrArg (PMF.bind _) (funext fun ⟨rk, _⟩ => ?_)
  rw [hpost]; simp [ProbOracleComp.runWith_pure, Function.comp]

private theorem dhMultiIdeal_keyCheck_step2 (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (sid₀ : SID)
    (S : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (KeMultiBackdoor SID) (KeGroupStatus F) (DhMultiRealQ SID) (DhMultiRealR F))
    (κ : ℕ) (d : F.Desc)
    (sS : (liftAdversary (n := 2) (In := SubSessionInput SID KeGroupInput)
      (Out := F.Desc ⊕ List Bool) (S κ ∅)).State) :
    let ke0 : KeGroupMultiState F SID := { secParam := κ, external := false, desc := d }
    let st1 : KeState :=
      { secParam := κ, external := false, key := some [], req0 := true, req1 := false,
        out0 := false, out1 := false }
    let ke1 : KeGroupMultiState F SID :=
      { secParam := κ, external := false, desc := d, sessions := assocSet [] sid₀ st1 }
    Machine.closeEval (((execMachine (fkeGroupMulti F gen SID).toProtocol S κ ∅).handle
      (.inl (0, ⟨sid₀, .key⟩))).run (sS, ke0)) =
      (PMF.uniformOfFintype (ZMod (F.order d))).map fun c =>
        (none, dhIdealState F gen S κ sid₀ (F.encode d (c • F.generator d)) sS ke1) := by
  intro ke0 st1 ke1
  erw [execMachine_handle_inl_of_notMem _ _ _ _ (Finset.notMem_empty 0), Machine.closeEval_map]
  dsimp only [fkeGroupMulti, IdealFunctionality.toProtocol, StateT.run]
  erw [Machine.closeEval_sample]
  dsimp only [KeGroupMultiState.input, KeGroupMultiState.resolveKey, ke0, uniformKey, StateT.run]
  simp [ProbComp.eval_uniform, assocGet, KeGroupMultiState.emptySession, KeState.input,
    KeState.setReq, KeState.out, dhIdealState, setSidKey, updSidKey, ke1, st1, assocSet,
    PMF.map_comp, Function.comp_def]; rfl

private theorem dhMultiIdeal_keyCheck_eval_d_split (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (sid₀ : SID)
    (S : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (KeMultiBackdoor SID) (KeGroupStatus F) (DhMultiRealQ SID) (DhMultiRealR F))
    (check : F.Desc → List Bool → List Bool → List Bool → Bool) (aux : List Bool) (κ : ℕ)
    (d : F.Desc)
    (sS : (liftAdversary (n := 2) (In := SubSessionInput SID KeGroupInput)
      (Out := F.Desc ⊕ List Bool) (S κ ∅)).State) :
    let ke0 : KeGroupMultiState F SID := { secParam := κ, external := false, desc := d }
    let st1 : KeState :=
      { secParam := κ, external := false, key := some [], req0 := true, req1 := false,
        out0 := false, out1 := false }
    let st2 : KeState :=
      { secParam := κ, external := false, key := some [], req0 := true, req1 := true,
        out0 := false, out1 := false }
    let ke1 : KeGroupMultiState F SID :=
      { secParam := κ, external := false, desc := d, sessions := assocSet [] sid₀ st1 }
    let ke2 : KeGroupMultiState F SID :=
      { secParam := κ, external := false, desc := d, sessions := assocSet ke1.sessions sid₀ st2 }
    ((ProbOracleComp.runWith
      (fun q s =>
        Machine.closeEval
          (((execMachine (fkeGroupMulti F gen SID).toProtocol S κ ∅).handle q).run s))
      (dhMultiKeyCheckEnv F SID sid₀ check κ aux)
      (sS, ke0)).map Prod.fst) =
      (dhMultiIdealKeyCheckStage F gen sid₀ S κ sS ke2).bind (fun (ru, rv, (s3A, s3ke)) =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
          (Machine.closeEval (((execMachine (fkeGroupMulti F gen SID).toProtocol S κ ∅).handle
            (.inl (1, ⟨sid₀, .key⟩))).run
            (dhIdealState F gen S κ sid₀ (F.encode d (c • F.generator d)) s3A s3ke))).map
            fun (rk, _) =>
            match ru, rv, rk with
            | .inr (.inr (.inr (some u))), .inr (.inr (.inr (some v))), some (.inr k) =>
                check d u v k
            | _, _, _ => false) := by
  intro ke0 st1 st2 ke1 ke2
  dsimp only [dhMultiKeyCheckEnv, queryParty, queryAdv]
  have hstep1 : Machine.closeEval (((execMachine (fkeGroupMulti F gen SID).toProtocol S κ ∅).handle
      (.inl (0, ⟨sid₀, .params⟩))).run (sS, ke0)) = PMF.pure (some (.inl d), (sS, ke0)) := by
    erw [execMachine_handle_inl_of_notMem _ _ _ _ (Finset.notMem_empty 0), Machine.closeEval_map]
    simp [fkeGroupMulti, IdealFunctionality.toProtocol, KeGroupMultiState.input, ke0, StateT.run,
      ProbOracleComp.sample_pure, Machine.closeEval_pure, PMF.pure_map]; rfl
  erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hstep1, PMF.pure_bind]
  erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    dhMultiIdeal_keyCheck_step2 F gen sid₀ S κ d sS, PMF.bind_map]
  rw [PMF.map_bind, PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun c => ?_)
  dsimp only [Function.comp]
  have hpull := dhMultiIdeal_keyCheck_pull F gen sid₀ S κ d sS
    (F.encode d (c • F.generator d))
    (fun ru rv rk => match ru, rv, rk with
      | .inr (.inr (.inr (some u))), .inr (.inr (.inr (some v))), some (.inr k) =>
          pure (check d u v k)
      | _, _, _ => pure false)
    (fun ru rv rk => match ru, rv, rk with
      | .inr (.inr (.inr (some u))), .inr (.inr (.inr (some v))), some (.inr k) =>
          check d u v k
      | _, _, _ => false)
    fun ru rv rk => by
      rcases ru with _ | _ | _ | (_ | u) <;> rcases rv with _ | _ | _ | (_ | v) <;>
        rcases rk with _ | (_ | k') <;> rfl
  dsimp only at hpull
  refine Eq.trans ?_ (hpull.trans ?_)
  · refine congrArg (PMF.map Prod.fst) (congrArg (fun p => ProbOracleComp.runWith _ p _) ?_)
    refine congrArg (Bind.bind _) (funext fun _ =>
      congrArg (Bind.bind _) (funext fun ru =>
        congrArg (Bind.bind _) (funext fun rv =>
          congrArg (Bind.bind _) (funext fun _ =>
            congrArg (Bind.bind _) (funext fun rk => ?_)))))
    rcases ru with _ | _ | _ | (_ | u) <;> rcases rv with _ | _ | _ | (_ | v) <;>
      rcases rk with _ | (_ | k') <;> rfl
  · refine congrArg (PMF.bind _) (funext fun ⟨ru, rv, s3A, s3ke⟩ =>
      congrArg (fun f => PMF.map f _) (funext fun ⟨rk, _⟩ => ?_))
    rcases ru with _ | _ | _ | (_ | u) <;> rcases rv with _ | _ | _ | (_ | v) <;>
      rcases rk with _ | (_ | k') <;> rfl

private theorem dhMultiIdeal_keyCheck_eval_d_le (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (sid₀ : SID)
    (S : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (KeMultiBackdoor SID) (KeGroupStatus F) (DhMultiRealQ SID) (DhMultiRealR F))
    (check : F.Desc → List Bool → List Bool → List Bool → Bool) (aux : List Bool) (κ : ℕ)
    (d : F.Desc) (huniq_d : ∀ u v w₁ w₂, check d u v w₁ = true → check d u v w₂ = true → w₁ = w₂)
    (sS : (liftAdversary (n := 2) (In := SubSessionInput SID KeGroupInput)
      (Out := F.Desc ⊕ List Bool) (S κ ∅)).State) :
    ((ProbOracleComp.runWith
      (fun q s =>
        Machine.closeEval
          (((execMachine (fkeGroupMulti F gen SID).toProtocol S κ ∅).handle q).run s))
      (dhMultiKeyCheckEnv F SID sid₀ check κ aux)
      (sS, { secParam := κ, external := false, desc := d })).map Prod.fst) true ≤
      (F.order d : ℝ≥0∞)⁻¹ := by
  let st1 : KeState :=
    { secParam := κ, external := false, key := some [], req0 := true, req1 := false,
      out0 := false, out1 := false }
  let st2 : KeState :=
    { secParam := κ, external := false, key := some [], req0 := true, req1 := true,
      out0 := false, out1 := false }
  let ke2 : KeGroupMultiState F SID :=
    { secParam := κ, external := false, desc := d,
      sessions := assocSet (assocSet [] sid₀ st1) sid₀ st2 }
  rw [dhMultiIdeal_keyCheck_eval_d_split F gen sid₀ S check aux κ d sS, PMF.bind_apply]
  have hinv2 : DhKeStageInv F d sid₀ ke2 := ⟨rfl, rfl, _, assocGet_assocSet_self _ _ _, rfl, rfl⟩
  calc ∑' x : _ × _ × _ × _, (dhMultiIdealKeyCheckStage F gen sid₀ S κ sS ke2) x * _
      ≤ ∑' x, (dhMultiIdealKeyCheckStage F gen sid₀ S κ sS ke2) x * (F.order d : ℝ≥0∞)⁻¹ := by
        refine tsum_le_tsum fun x => ?_
        by_cases hx : x ∈ (dhMultiIdealKeyCheckStage F gen sid₀ S κ sS ke2).support
        · rcases x with ⟨ru, rv, s3A, s3ke⟩
          simp only [dhMultiIdealKeyCheckStage, PMF.mem_support_bind_iff,
            PMF.mem_support_map_iff] at hx
          obtain ⟨⟨r1, s1A, s1ke⟩, h1, ⟨r2, s2A, s2ke⟩, h2, ⟨r3, s3A', s3ke'⟩, h3, heq⟩ := hx
          obtain ⟨hr1, hrveq⟩ := Prod.mk.inj heq
          obtain ⟨hr2, hs3eq⟩ := Prod.mk.inj hrveq
          obtain ⟨h3a, h3b⟩ := Prod.mk.inj hs3eq
          subst hr1; subst hr2; rw [← h3a, ← h3b]
          have hi1 := dhKeStageInv_inr_step F gen d sid₀ κ S _ sS ke2 hinv2 r1 s1A s1ke h1
          have hi2 := dhKeStageInv_inr_step F gen d sid₀ κ S _ s1A s1ke hi1 r2 s2A s2ke h2
          have hi3 := dhKeStageInv_inr_step F gen d sid₀ κ S _ s2A s2ke hi2 r3 s3A' s3ke' h3
          dsimp only [dhIdealState]
          exact mul_le_mul_of_nonneg_left
            (dhMultiIdeal_keyCheck_stage_le F gen sid₀ S check κ d huniq_d r1 r2 s3A' s3ke' hi3)
            bot_le
        · have hzero : (dhMultiIdealKeyCheckStage F gen sid₀ S κ sS ke2) x = 0 :=
            (PMF.apply_eq_zero_iff _ x).mpr hx
          simp [hzero]
    _ = (F.order d : ℝ≥0∞)⁻¹ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Against `(fkeGroupMulti F gen SID).toProtocol` with ANY simulator `S` at `C = ∅`,
`dhMultiKeyCheckEnv` succeeds with probability at most
`∑' d, (gen κ).eval d * (F.order d)⁻¹` whenever `check d u v` accepts at most one key `w`. -/
theorem succProbability_ucGame_fkeGroupMulti_keyCheck_le
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) (SID : Type) [DecidableEq SID]
    (sid₀ : SID)
    (S : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (KeMultiBackdoor SID) (KeGroupStatus F) (DhMultiRealQ SID) (DhMultiRealR F))
    (check : F.Desc → List Bool → List Bool → List Bool → Bool) (aux : List Bool) (κ : ℕ)
    (huniq : ∀ d ∈ (gen κ).eval.support, ∀ u v w₁ w₂,
      check d u v w₁ = true → check d u v w₂ = true → w₁ = w₂) :
    (ucGame (fkeGroupMulti F gen SID).toProtocol S
      { corrupted := ∅, env := dhMultiKeyCheckEnv F SID sid₀ check, aux } κ).succProbability ≤
      (∑' d : F.Desc, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
  unfold ucGame exec; rw [SSP.eval_run_eq_runWith]
  have hinit : (execMachine (fkeGroupMulti F gen SID).toProtocol S κ ∅).init.eval =
      (gen κ).eval.bind fun d =>
        (ProbComp.eval (S κ ∅).init).map fun sS =>
          (sS, ({ secParam := κ, external := false, desc := d } : KeGroupMultiState F SID)) := by
    dsimp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      IdealFunctionality.toProtocol, fkeGroupMulti]
    simp only [ProbComp.eval_bind, PMF.bind_bind]
    refine congrArg _ (funext fun d => ?_)
    simp only [ProbComp.eval_pure, PMF.pure_bind]; rfl
  rw [Game.succProbability, hinit]
  erw [PMF.bind_bind]
  have hle1 : (∑' d : F.Desc, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹) ≤ 1 :=
    Probability.PMF.tsum_mul_le_of_support (gen κ).eval fun d _ => by
      simpa using ENNReal.inv_le_inv.mpr
        (show (1 : ℝ≥0∞) ≤ F.order d by exact_mod_cast (F.prime_order d).one_lt.le)
  refine ENNReal.toNNReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top hle1) ?_
  rw [PMF.bind_apply]
  refine tsum_le_tsum fun d => ?_
  by_cases hd : d ∈ (gen κ).eval.support
  · erw [PMF.bind_map]
    rw [PMF.bind_apply]
    calc _ ≤ (gen κ).eval d * ∑' sS, (ProbComp.eval (S κ ∅).init) sS * (F.order d : ℝ≥0∞)⁻¹ :=
          mul_le_mul_of_nonneg_left
            (tsum_le_tsum fun sS => mul_le_mul_of_nonneg_left
              (dhMultiIdeal_keyCheck_eval_d_le F gen sid₀ S check aux κ d (huniq d hd) sS)
              bot_le)
            bot_le
      _ = (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  · have hzero : (gen κ).eval d = 0 := (PMF.apply_eq_zero_iff (gen κ).eval d).mpr hd
    simp [hzero]

/-- **Multi-session `7`-query `ucWithinCalls` impossibility separation:** for every simulator `S`
(even computationally unbounded) and every `qZ ≥ 7`, `dhMultiReal F gen SID` cannot be
`ε`-indistinguishable from `(fkeGroupMulti F gen SID).toProtocol` under `ucWithinCalls` whenever
`ε κ qZ + E[1 / |G|] < 1` for a valid uniquely accepting checker `check`. -/
theorem not_dhMulti_indistinguishableWithin_ucWithinCalls
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) (SID : Type) [DecidableEq SID]
    (sid₀ : SID) (check : F.Desc → List Bool → List Bool → List Bool → Bool)
    (S : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (KeMultiBackdoor SID) (KeGroupStatus F) (DhMultiRealQ SID) (DhMultiRealR F))
    {ε : ℕ → ℕ → NNReal} {κ qZ : ℕ} (hq : 7 ≤ qZ)
    (hreal : ∀ d ∈ (gen κ).eval.support, ∀ a b : ZMod (F.order d),
      check d (F.encode d (a • F.generator d)) (F.encode d (b • F.generator d))
        (F.encode d ((a * b) • F.generator d)) = true)
    (huniq : ∀ d ∈ (gen κ).eval.support, ∀ u v w₁ w₂,
      check d u v w₁ = true → check d u v w₂ = true → w₁ = w₂)
    (hε : ε κ qZ + (∑' d : F.Desc, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal < 1) :
    ¬ Game.IndistinguishableWithin
      (ucDummyGame (dhMultiReal F gen SID))
      (ucGame (fkeGroupMulti F gen SID).toProtocol S)
      ucWithinCalls ε := by
  intro hInd
  let test : UCTest 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiRealQ SID) (DhMultiRealR F) :=
    { corrupted := ∅, env := dhMultiKeyCheckEnv F SID sid₀ check, aux := [] }
  have hAdv := hInd κ qZ test (dhMultiKeyCheckEnv_withinCalls F SID sid₀ check ∅ [] hq)
  have h1 := succProbability_ucDummyGame_dhMultiReal_keyCheck_eq_one F gen SID sid₀ check [] κ hreal
  have h2 := succProbability_ucGame_fkeGroupMulti_keyCheck_le F gen SID sid₀ S check [] κ huniq
  have hcoe := Game.coe_advantage (ucDummyGame (dhMultiReal F gen SID) test κ)
    (ucGame (fkeGroupMulti F gen SID).toProtocol S test κ)
  have h1r : ((ucDummyGame (dhMultiReal F gen SID) test κ).succProbability : ℝ) = 1 := by
    exact_mod_cast h1
  have h2r : ((ucGame (fkeGroupMulti F gen SID).toProtocol S test κ).succProbability : ℝ) ≤
      ((∑' d : F.Desc, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal : ℝ) := by
    exact_mod_cast h2
  have hadv_ge : 1 - ((∑' d : F.Desc, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal : ℝ) ≤
      ((ucDummyGame (dhMultiReal F gen SID) test κ).advantage
        (ucGame (fkeGroupMulti F gen SID).toProtocol S test κ) : ℝ) := by
    rw [hcoe]; exact le_trans (by linarith) (le_abs_self _)
  have hAdv' : ((ucDummyGame (dhMultiReal F gen SID) test κ).advantage
      (ucGame (fkeGroupMulti F gen SID).toProtocol S test κ) : ℝ) ≤ (ε κ qZ : ℝ) := by
    exact_mod_cast hAdv
  have hε' : ((ε κ qZ : ℝ≥0) : ℝ) +
      ((∑' d : F.Desc, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal : ℝ) < 1 := by
    exact_mod_cast hε
  linarith

private noncomputable def extractPartyDesc (F : DecodablePrimeOrderGroupFamily)
    (r : Option (F.Desc ⊕ List Bool)) : Option F.Desc :=
  r.elim none Sum.getLeft?

private noncomputable def extractPartyKey (F : DecodablePrimeOrderGroupFamily)
    (r : Option (F.Desc ⊕ List Bool)) : Option (List Bool) :=
  r.elim none Sum.getRight?

private noncomputable def extractNetMsg (F : DecodablePrimeOrderGroupFamily) :
    DhMultiRealR F → Option (List Bool) :=
  Sum.elim (fun _ => none) (Sum.elim (fun _ => none) (Sum.elim (fun _ => none) id))

private noncomputable def dhKeyCheckEval (F : DecodablePrimeOrderGroupFamily)
    (check : F.Desc → List Bool → List Bool → List Bool → Bool)
    (r0 rk : Option (F.Desc ⊕ List Bool)) (ru rv : DhMultiRealR F) : Bool :=
  (extractPartyDesc F r0).elim false fun d =>
    (extractPartyKey F rk).elim false fun k =>
      (extractNetMsg F ru).elim false fun u =>
        (extractNetMsg F rv).elim false fun v => check d u v k

private theorem computableInPolyTime_optionElim {α β γ : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {encC : γ ↪ List Bool} {f : γ → Option α} {z : β} {g : γ → α → β}
    (hf : ComputableInPolyTime f encC (encSilentOption encA))
    (hg : ComputableInPolyTime (fun p : γ × α => g p.1 p.2) (encProd encC encA) encB) :
    ComputableInPolyTime (fun c => (f c).elim z (g c)) encC encB :=
  ComputableInPolyTime.optionElimWithInput (hvalue := hf)
    (hfallback := ComputableInPolyTime.const z) (hbody := hg)

private abbrev dhCheckPartyEnc (F : DecodablePrimeOrderGroupFamily) :=
  encSilentOption (encSum F.encDesc encBits)

private abbrev dhCheckAdvEnc (F : DecodablePrimeOrderGroupFamily) :=
  encSum (dhCheckPartyEnc F)
    (encSum (encSilentOption F.encDesc)
      (encSum (encSilentOption encBits) (encSilentOption encBits)))

private theorem computableInPolyTime_extractPartyDesc (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime (extractPartyDesc F)
      (dhCheckPartyEnc F) (encSilentOption F.encDesc) :=
  computableInPolyTime_optionElim ComputableInPolyTime.id'
    (ComputableInPolyTime.sumGetLeft?
      (ComputableInPolyTime.snd (dhCheckPartyEnc F) (encSum F.encDesc encBits)))

private theorem computableInPolyTime_extractPartyKey (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime (extractPartyKey F)
      (dhCheckPartyEnc F) (encSilentOption encBits) :=
  computableInPolyTime_optionElim ComputableInPolyTime.id'
    (ComputableInPolyTime.sumGetRight?
      (ComputableInPolyTime.snd (dhCheckPartyEnc F) (encSum F.encDesc encBits)))

private theorem computableInPolyTime_extractNetMsg (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime (extractNetMsg F) (dhCheckAdvEnc F) (encSilentOption encBits) := by
  unfold extractNetMsg
  exact ComputableInPolyTime.sumElim (ComputableInPolyTime.const none)
    (ComputableInPolyTime.sumElim (ComputableInPolyTime.const none)
      (ComputableInPolyTime.sumElim (ComputableInPolyTime.const none) ComputableInPolyTime.id'))

/-- Binary encoding for `(d, u, v, k)` quadruples passed to key-check predicates in
multi-session DDH impossibility separations. -/
abbrev encDhTripleInput (F : DecodablePrimeOrderGroupFamily) :
    (F.Desc × List Bool × List Bool × List Bool) ↪ List Bool :=
  encProd F.encDesc (encProd encBits (encProd encBits encBits))

private theorem computableInPolyTime_dhKeyCheckEval (F : DecodablePrimeOrderGroupFamily)
    (partyR : Option (F.Desc ⊕ List Bool) ↪ List Bool)
    (advR : DhMultiRealR F ↪ List Bool)
    (hpartyR : partyR = dhCheckPartyEnc F)
    (hadvR : advR = dhCheckAdvEnc F)
    (check : F.Desc → List Bool → List Bool → List Bool → Bool)
    (hcheck : ComputableInPolyTime (fun x : F.Desc × List Bool × List Bool × List Bool =>
      check x.1 x.2.1 x.2.2.1 x.2.2.2)
      (encDhTripleInput F) encBool) :
    ComputableInPolyTime
      (fun x : Option (F.Desc ⊕ List Bool) × Option (F.Desc ⊕ List Bool) ×
          DhMultiRealR F × DhMultiRealR F =>
        dhKeyCheckEval F check x.1 x.2.1 x.2.2.1 x.2.2.2)
      (encProd partyR (encProd partyR (encProd advR advR))) encBool := by
  subst hpartyR hadvR
  have h4 : ComputableInPolyTime (fun p : F.Desc × List Bool × List Bool × DhMultiRealR F =>
      (extractNetMsg F p.2.2.2).elim false fun v => check p.1 p.2.1 v p.2.2.1)
      (encProd F.encDesc (encProd encBits (encProd encBits (dhCheckAdvEnc F)))) encBool :=
    let c := ComputableInPolyTime.id'
      (encIn := encProd F.encDesc (encProd encBits (encProd encBits (dhCheckAdvEnc F))))
    let p1 := ComputableInPolyTime.fst
      (encProd F.encDesc (encProd encBits (encProd encBits (dhCheckAdvEnc F)))) encBits
    let p2 := ComputableInPolyTime.snd
      (encProd F.encDesc (encProd encBits (encProd encBits (dhCheckAdvEnc F)))) encBits
    computableInPolyTime_optionElim ((computableInPolyTime_extractNetMsg F).comp c.snd'.snd'.snd')
      (hcheck.comp (p1.fst'.prod (p1.snd'.fst'.prod (p2.prod p1.snd'.snd'.fst'))))
  have h3 : ComputableInPolyTime (fun p : F.Desc × List Bool × DhMultiRealR F × DhMultiRealR F =>
      (extractNetMsg F p.2.2.1).elim false fun u =>
        (extractNetMsg F p.2.2.2).elim false fun v => check p.1 u v p.2.1)
      (encProd F.encDesc (encProd encBits (encProd (dhCheckAdvEnc F) (dhCheckAdvEnc F))))
      encBool :=
    let c := ComputableInPolyTime.id'
      (encIn := encProd F.encDesc (encProd encBits (encProd (dhCheckAdvEnc F) (dhCheckAdvEnc F))))
    let p1 := ComputableInPolyTime.fst
      (encProd F.encDesc (encProd encBits (encProd (dhCheckAdvEnc F) (dhCheckAdvEnc F)))) encBits
    let p2 := ComputableInPolyTime.snd
      (encProd F.encDesc (encProd encBits (encProd (dhCheckAdvEnc F) (dhCheckAdvEnc F)))) encBits
    computableInPolyTime_optionElim ((computableInPolyTime_extractNetMsg F).comp c.snd'.snd'.fst')
      (h4.comp (p1.fst'.prod (p2.prod (p1.snd'.fst'.prod p1.snd'.snd'.snd'))))
  have h2 : ComputableInPolyTime (fun p : F.Desc × Option (F.Desc ⊕ List Bool) ×
      DhMultiRealR F × DhMultiRealR F => (extractPartyKey F p.2.1).elim false fun k =>
        (extractNetMsg F p.2.2.1).elim false fun u =>
          (extractNetMsg F p.2.2.2).elim false fun v => check p.1 u v k)
      (encProd F.encDesc
        (encProd (dhCheckPartyEnc F) (encProd (dhCheckAdvEnc F) (dhCheckAdvEnc F))))
      encBool :=
    let c := ComputableInPolyTime.id' (encIn := encProd F.encDesc
      (encProd (dhCheckPartyEnc F) (encProd (dhCheckAdvEnc F) (dhCheckAdvEnc F))))
    let p1 := ComputableInPolyTime.fst (encProd F.encDesc
      (encProd (dhCheckPartyEnc F) (encProd (dhCheckAdvEnc F) (dhCheckAdvEnc F)))) encBits
    let p2 := ComputableInPolyTime.snd (encProd F.encDesc
      (encProd (dhCheckPartyEnc F) (encProd (dhCheckAdvEnc F) (dhCheckAdvEnc F)))) encBits
    computableInPolyTime_optionElim ((computableInPolyTime_extractPartyKey F).comp c.snd'.fst')
      (h3.comp (p1.fst'.prod (p2.prod p1.snd'.snd')))
  let encIn4 := encProd (dhCheckPartyEnc F)
    (encProd (dhCheckPartyEnc F) (encProd (dhCheckAdvEnc F) (dhCheckAdvEnc F)))
  let p1 := ComputableInPolyTime.fst encIn4 F.encDesc
  let p2 := ComputableInPolyTime.snd encIn4 F.encDesc
  exact computableInPolyTime_optionElim
    ((computableInPolyTime_extractPartyDesc F).comp (ComputableInPolyTime.fst _ _))
    (h2.comp (p2.prod p1.snd'))

private theorem lowerWith_dhMultiKeyCheckEnv (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (sid₀ : SID)
    (check : F.Desc → List Bool → List Bool → List Bool → Bool) (e : EnvParam) :
    let party := keGroupMultiPartyPort F descDecoder sidDecoder
    let adv := dhMultiRealNetPort F descDecoder sidDecoder
    let iface := WordInterface.exec party adv
    let cP : iface.Channel := iface.channel (.inl (0, ⟨sid₀, .params⟩))
    let cA : iface.Channel := iface.channel (.inr (.inr (.inr (.inr ⟨sid₀, .leak 0⟩))))
    ProbOracleComp.lowerWith iface e.replyBound
      (dhMultiKeyCheckEnv F SID sid₀ check e.secParam e.aux) =
    (do
      let r0 ← party.replyDecoder.decode <$> (List.take e.replyBound <$>
        ProbOracleComp.query (cP, party.query (0, ⟨sid₀, .params⟩)))
      if (extractPartyDesc F r0).isSome then do
        let _ ← List.take e.replyBound <$>
          ProbOracleComp.query (cP, party.query (0, ⟨sid₀, .key⟩))
        let _ ← List.take e.replyBound <$>
          ProbOracleComp.query (cP, party.query (1, ⟨sid₀, .key⟩))
        let ru ← adv.replyDecoder.decode <$> (List.take e.replyBound <$>
          ProbOracleComp.query (cA, adv.query (.inr (.inr (.inr ⟨sid₀, .leak 0⟩)))))
        let rv ← adv.replyDecoder.decode <$> (List.take e.replyBound <$>
          ProbOracleComp.query (cA, adv.query (.inr (.inr (.inr ⟨sid₀, .leak 1⟩)))))
        let _ ← List.take e.replyBound <$>
          ProbOracleComp.query (cA, adv.query (.inr (.inr (.inr ⟨sid₀, .release 0⟩))))
        let rk ← party.replyDecoder.decode <$> (List.take e.replyBound <$>
          ProbOracleComp.query (cP, party.query (1, ⟨sid₀, .key⟩)))
        pure (dhKeyCheckEval F check r0 rk ru rv)
      else pure false) := by
  dsimp only [dhMultiKeyCheckEnv, queryParty, queryAdv, dhKeyCheckEval, extractPartyDesc,
    extractPartyKey, extractNetMsg, Option.elim]
  simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
    WordInterface.lowerQuery]
  congr 1; funext r0
  rcases r0 with _ | (d | _) <;> try rfl
  dsimp only [Sum.getLeft?, Option.isSome]
  simp only [eq_self, ↓reduceIte, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
    WordInterface.lowerQuery]
  rw [bind_map_left]; congr 1; funext _
  rw [bind_map_left]; congr 1; funext _
  congr 1; funext ru
  congr 1; funext rv
  rw [bind_map_left]; congr 1; funext _
  congr 1; funext rk
  rcases ru with _ | (_ | (_ | (_ | u))) <;> rcases rv with _ | (_ | (_ | (_ | v))) <;>
    rcases rk with _ | (_ | k) <;> rfl

private theorem isPPT_dhMultiKeyCheckEnv_body (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (sid₀ : SID)
    (check : F.Desc → List Bool → List Bool → List Bool → Bool)
    (heval_c : ComputableInPolyTime
      (fun x : Option (F.Desc ⊕ List Bool) × Option (F.Desc ⊕ List Bool) ×
          DhMultiRealR F × DhMultiRealR F =>
        dhKeyCheckEval F check x.1 x.2.1 x.2.2.1 x.2.2.2)
      (encProd (keGroupMultiPartyPort F descDecoder sidDecoder).reply
        (encProd (keGroupMultiPartyPort F descDecoder sidDecoder).reply
          (encProd (dhMultiRealNetPort F descDecoder sidDecoder).reply
            (dhMultiRealNetPort F descDecoder sidDecoder).reply))) encBool) :
    let party := keGroupMultiPartyPort F descDecoder sidDecoder
    let adv := dhMultiRealNetPort F descDecoder sidDecoder
    let iface := WordInterface.exec party adv
    let cP : iface.Channel := iface.channel (.inl (0, ⟨sid₀, .params⟩))
    let cA : iface.Channel := iface.channel (.inr (.inr (.inr (.inr ⟨sid₀, .leak 0⟩))))
    IsOraclePPTOn (encProd encEnvParam party.reply) encBool (fun p => do
      let _ ← List.take p.1.replyBound <$> ProbOracleComp.query (cP, party.query (0, ⟨sid₀, .key⟩))
      let _ ← List.take p.1.replyBound <$> ProbOracleComp.query (cP, party.query (1, ⟨sid₀, .key⟩))
      let ru ← adv.replyDecoder.decode <$> (List.take p.1.replyBound <$>
        ProbOracleComp.query (cA, adv.query (.inr (.inr (.inr ⟨sid₀, .leak 0⟩)))))
      let rv ← adv.replyDecoder.decode <$> (List.take p.1.replyBound <$>
        ProbOracleComp.query (cA, adv.query (.inr (.inr (.inr ⟨sid₀, .leak 1⟩)))))
      let _ ← List.take p.1.replyBound <$>
        ProbOracleComp.query (cA, adv.query (.inr (.inr (.inr ⟨sid₀, .release 0⟩))))
      let rk ← party.replyDecoder.decode <$> (List.take p.1.replyBound <$>
        ProbOracleComp.query (cP, party.query (1, ⟨sid₀, .key⟩)))
      pure (dhKeyCheckEval F check p.2 rk ru rv)) := by
  let party := keGroupMultiPartyPort F descDecoder sidDecoder
  let adv := dhMultiRealNetPort F descDecoder sidDecoder
  let iface := WordInterface.exec party adv
  let cP : iface.Channel := iface.channel (.inl (0, ⟨sid₀, .params⟩))
  let cA : iface.Channel := iface.channel (.inr (.inr (.inr (.inr ⟨sid₀, .leak 0⟩))))
  have hq : ∀ (c : iface.Channel) (w : List Bool),
      IsOraclePPTOn encEnvParam encBits fun e : EnvParam =>
        List.take e.replyBound <$> ProbOracleComp.query (c, w) := fun c w =>
    IsOraclePPTOn.query_take c (.const w) (by polytime)
  let encS1 := encProd encEnvParam party.reply
  let encS2 := encProd encS1 adv.reply
  let encS3 := encProd encS2 adv.reply
  let encS4 := encProd encS3 party.reply
  let hfst1 := ComputableInPolyTime.fst encEnvParam party.reply
  let hfst2 := hfst1.comp (ComputableInPolyTime.fst encS1 adv.reply)
  let hfst3 := hfst2.comp (ComputableInPolyTime.fst encS2 adv.reply)
  refine ((hq cP (party.query (0, ⟨sid₀, .key⟩))).preprocess hfst1).seq ?_
  refine ((hq cP (party.query (1, ⟨sid₀, .key⟩))).preprocess hfst1).seq ?_
  refine IsOraclePPTOn.bind_with
    (((hq cA (adv.query (.inr (.inr (.inr ⟨sid₀, .leak 0⟩))))).preprocess hfst1).map
      adv.replyDecoder.computableInPolyTime)
    ?_
  refine IsOraclePPTOn.bind_with
    (((hq cA (adv.query (.inr (.inr (.inr ⟨sid₀, .leak 1⟩))))).preprocess hfst2).map
      adv.replyDecoder.computableInPolyTime)
    ?_
  refine ((hq cA (adv.query (.inr (.inr (.inr ⟨sid₀, .release 0⟩))))).preprocess hfst3).seq ?_
  refine IsOraclePPTOn.bind_with
    (((hq cP (party.query (1, ⟨sid₀, .key⟩))).preprocess hfst3).map
      party.replyDecoder.computableInPolyTime)
    ?_
  let x := ComputableInPolyTime.id' (encIn := encS4)
  exact (heval_c.comp
    (x.fst'.fst'.fst'.snd'.prod
      (x.snd'.prod (x.fst'.fst'.snd'.prod x.fst'.snd')))).isPPTOn.isOraclePPTOn

/-- When `check` is uniformly computable in polynomial time, `dhMultiKeyCheckEnv F SID sid₀ check`
is uniform strict PPT over `keGroupMultiPartyPort` and `dhMultiRealNetPort`. -/
theorem isPPT_dhMultiKeyCheckEnv (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (sid₀ : SID)
    (check : F.Desc → List Bool → List Bool → List Bool → Bool)
    (hcheck : ComputableInPolyTime (fun x : F.Desc × List Bool × List Bool × List Bool =>
      check x.1 x.2.1 x.2.2.1 x.2.2.2) (encDhTripleInput F) encBool) :
    (dhMultiKeyCheckEnv F SID sid₀ check).IsPPT
      (keGroupMultiPartyPort F descDecoder sidDecoder)
      (dhMultiRealNetPort F descDecoder sidDecoder) := by
  let party := keGroupMultiPartyPort F descDecoder sidDecoder
  let adv := dhMultiRealNetPort F descDecoder sidDecoder
  let iface := WordInterface.exec party adv
  let cP : iface.Channel := iface.channel (.inl (0, ⟨sid₀, .params⟩))
  have hpartyR : party.reply = encSilentOption (encSum F.encDesc encBits) :=
    DFunLike.ext _ _ fun r => by simp [party, keGroupMultiPartyPort_reply, keGroupPartyPort_reply]
  have hadvR : adv.reply = encSum (encSilentOption (encSum F.encDesc encBits))
      (encSum (encSilentOption F.encDesc)
        (encSum (encSilentOption encBits) (encSilentOption encBits))) :=
    DFunLike.ext _ _ fun r => by
      rcases r with (_ | (_ | _)) | (_ | ((_ | _) | (_ | _))) <;>
        simp [adv, WordPort.sum, keGroupMultiPartyPort_reply, keGroupPartyPort_reply,
          dhMultiRawNetPort_reply, duplexPartyPort_reply, duplexBackdoorPort_reply]
  have heval_c :=
    computableInPolyTime_dhKeyCheckEval F party.reply adv.reply hpartyR hadvR check hcheck
  refine IsOraclePPTOn.of_eq ?_
    fun e => (lowerWith_dhMultiKeyCheckEnv F descDecoder sidDecoder sid₀ check e).symm
  have hq0 : IsOraclePPTOn encEnvParam party.reply fun e : EnvParam =>
      party.replyDecoder.decode <$> (List.take e.replyBound <$>
        ProbOracleComp.query (cP, party.query (0, ⟨sid₀, .params⟩))) :=
    (IsOraclePPTOn.query_take cP (.const (party.query (0, ⟨sid₀, .params⟩))) (by polytime)).map
      party.replyDecoder.computableInPolyTime
  have hcond : ComputableInPolyTime (fun x : EnvParam × Option (F.Desc ⊕ List Bool) =>
      (extractPartyDesc F x.2).isSome) (encProd encEnvParam party.reply) encBool := by
    have hEq : (fun x : EnvParam × Option (F.Desc ⊕ List Bool) => (extractPartyDesc F x.2).isSome) =
        fun x => (extractPartyDesc F x.2).elim false fun _ => true :=
      funext fun x => by cases extractPartyDesc F x.2 <;> rfl
    rw [hEq, hpartyR]
    exact computableInPolyTime_optionElim
      ((computableInPolyTime_extractPartyDesc F).comp (ComputableInPolyTime.snd encEnvParam _))
      (ComputableInPolyTime.const true)
  exact hq0.bind_with (IsOraclePPTOn.cond hcond
    (isPPT_dhMultiKeyCheckEnv_body F descDecoder sidDecoder sid₀ check heval_c)
    ((ComputableInPolyTime.const (encIn := encProd encEnvParam party.reply)
      (encOut := encBool) false).isPPTOn.isOraclePPTOn))

/-- Refutes any `ConcreteWitness` over `dhMultiConcreteSource` for `dummyAdversary` whenever
a polynomial-time computable `check` accepts valid DH triples and uniquely identifies keys on
`(gen κ).eval.support` with `ε κ (budget κ) + E[1 / |G|] < 1` along `budget`. -/
theorem not_dhMulti_concreteWitness_of_check (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (gen : ℕ → ProbComp F.Desc) (sid₀ : SID)
    (check : F.Desc → List Bool → List Bool → List Bool → Bool)
    (hcheck : ComputableInPolyTime (fun x : F.Desc × List Bool × List Bool × List Bool =>
      check x.1 x.2.1 x.2.2.1 x.2.2.2) (encDhTripleInput F) encBool)
    {minCap₁ minCap₂ : ℕ → ℕ} (hminCap : PolynomiallyBounded minCap₁)
    (S : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (KeMultiBackdoor SID) (KeGroupStatus F) (DhMultiRealQ SID) (DhMultiRealR F))
    (Φ : ℕ → Computational.RuntimeBudget → Computational.RuntimeBudget)
    (ε : ℕ → Computational.RuntimeBudget → NNReal) :
    ∃ budget : ℕ → Computational.RuntimeBudget,
      Computational.RuntimeBudget.IsPolynomial budget ∧
      (∀ κ, minCap₁ κ ≤ (budget κ).replyCap) ∧
      ∀ (κ : ℕ),
        (∀ d ∈ (gen κ).eval.support, ∀ a b : ZMod (F.order d),
          check d (F.encode d (a • F.generator d)) (F.encode d (b • F.generator d))
            (F.encode d ((a * b) • F.generator d)) = true) →
        (∀ d ∈ (gen κ).eval.support, ∀ u v w₁ w₂,
          check d u v w₁ = true → check d u v w₂ = true → w₁ = w₂) →
        ε κ (budget κ) + (∑' d : F.Desc, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal < 1 →
        ¬ Computational.ConcreteWitness
          (dhMultiConcreteSource F descDecoder sidDecoder
            (dhMultiRealNetPort F descDecoder sidDecoder) minCap₁)
          (dhMultiConcreteTarget F descDecoder sidDecoder
            (dhMultiRealNetPort F descDecoder sidDecoder) minCap₂)
          (dhMultiReal F gen SID) (fkeGroupMulti F gen SID).toProtocol
          (dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F)) S Φ ε := by
  let draw : Computational.Sampler := fun _ => pure []
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.const (encIn := encUnary) (encOut := encBits) []).isPPTOn
  obtain ⟨budget, hpoly, hcap, hrun⟩ := Computational.exists_polyRuntimeSchedule
    (isPPT_dhMultiKeyCheckEnv F descDecoder sidDecoder sid₀ check hcheck) hdraw minCap₁ hminCap
  refine ⟨budget, hpoly, hcap, fun κ hreal huniq hε hw => ?_⟩
  have htest := dhMultiSource_tests_dummy F descDecoder sidDecoder ∅
    (isPPT_dhMultiKeyCheckEnv F descDecoder sidDecoder sid₀ check hcheck)
  have hct : (dhMultiConcreteSource F descDecoder sidDecoder
      (dhMultiRealNetPort F descDecoder sidDecoder) minCap₁).tester κ (budget κ)
      (dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F)) ∅
      (dhMultiKeyCheckEnv F SID sid₀ check) draw := ⟨htest.2, hcap κ, hrun κ⟩
  have hbd := hw.bound κ (budget κ) ∅ (dhMultiKeyCheckEnv F SID sid₀ check) draw hct
  have h1 := succProbability_ucDummyGame_dhMultiReal_keyCheck_eq_one F gen SID sid₀ check [] κ hreal
  have h2 := succProbability_ucGame_fkeGroupMulti_keyCheck_le F gen SID sid₀ S check [] κ huniq
  simp only [Computational.sampled, draw, ProbComp.eval_pure, PMF.pure_bind] at hbd
  let g₁ : Game := (exec (dhMultiReal F gen SID)
    (dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F)) ∅
    (dhMultiKeyCheckEnv F SID sid₀ check) κ []).eval
  let g₂ : Game := (exec (fkeGroupMulti F gen SID).toProtocol S ∅
    (dhMultiKeyCheckEnv F SID sid₀ check) κ []).eval
  have hcoe := Game.coe_advantage g₁ g₂
  have h1r : (Game.succProbability g₁ : ℝ) = 1 := by
    exact_mod_cast (show Game.succProbability g₁ = 1 by
      simpa [g₁, ucDummyGame, ucGame] using h1)
  have h2r : (Game.succProbability g₂ : ℝ) ≤
      ((∑' d : F.Desc, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal : ℝ) := by
    exact_mod_cast (by simpa [g₂, ucGame] using h2)
  have hadv_ge : 1 - ((∑' d : F.Desc, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal : ℝ) ≤
      (Game.advantage g₁ g₂ : ℝ) := by
    rw [hcoe]; exact le_trans (by linarith) (le_abs_self _)
  have hbd' : (Game.advantage g₁ g₂ : ℝ) ≤ (ε κ (budget κ) : ℝ) := by
    exact_mod_cast hbd
  have hε' : ((ε κ (budget κ) : ℝ≥0) : ℝ) +
      ((∑' d : F.Desc, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal : ℝ) < 1 := by
    exact_mod_cast hε
  linarith

/-- Refutes `ConcreteEmulates` on `dhMultiConcreteSource` whenever `check` is computable in
polynomial time, accepts valid DH triples, and uniquely identifies keys on `(gen κ).eval.support`
with `ε κ (budget κ) + E[1 / |G|] < 1`. -/
theorem not_dhMulti_concreteEmulates_of_check (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (gen : ℕ → ProbComp F.Desc) (sid₀ : SID)
    (check : F.Desc → List Bool → List Bool → List Bool → Bool)
    (hcheck : ComputableInPolyTime (fun x : F.Desc × List Bool × List Bool × List Bool =>
      check x.1 x.2.1 x.2.2.1 x.2.2.2) (encDhTripleInput F) encBool)
    {minCap₁ minCap₂ : ℕ → ℕ} (hminCap : PolynomiallyBounded minCap₁)
    (Φ : ℕ → Computational.RuntimeBudget → Computational.RuntimeBudget)
    (ε : ℕ → Computational.RuntimeBudget → NNReal)
    (hbreak : ∀ budget : ℕ → Computational.RuntimeBudget,
      Computational.RuntimeBudget.IsPolynomial budget →
      (∀ κ, minCap₁ κ ≤ (budget κ).replyCap) →
      ∃ κ,
        (∀ d ∈ (gen κ).eval.support, ∀ a b : ZMod (F.order d),
          check d (F.encode d (a • F.generator d)) (F.encode d (b • F.generator d))
            (F.encode d ((a * b) • F.generator d)) = true) ∧
        (∀ d ∈ (gen κ).eval.support, ∀ u v w₁ w₂,
          check d u v w₁ = true → check d u v w₂ = true → w₁ = w₂) ∧
        ε κ (budget κ) + (∑' d : F.Desc, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal < 1) :
    ¬ Computational.ConcreteEmulates
      (dhMultiConcreteSource F descDecoder sidDecoder
        (dhMultiRealNetPort F descDecoder sidDecoder) minCap₁)
      (dhMultiConcreteTarget F descDecoder sidDecoder
        (dhMultiRealNetPort F descDecoder sidDecoder) minCap₂)
      (dhMultiReal F gen SID) (fkeGroupMulti F gen SID).toProtocol Φ ε := by
  intro hEm
  obtain ⟨S, hS⟩ := hEm (dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F))
    (dhMultiSource_eligible_dummy F descDecoder sidDecoder)
  obtain ⟨budget, hpoly, hcap, hnot⟩ := not_dhMulti_concreteWitness_of_check F descDecoder
    sidDecoder gen sid₀ check hcheck hminCap S Φ ε
  obtain ⟨κ, hreal, huniq, hε⟩ := hbreak budget hpoly hcap
  exact hnot κ hreal huniq hε hS

end Cslib.Crypto.Protocols.UC
