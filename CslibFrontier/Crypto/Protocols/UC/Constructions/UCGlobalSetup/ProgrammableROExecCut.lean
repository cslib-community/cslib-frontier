/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.ProgrammableROConcrete
public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
public import CslibFrontier.Crypto.Protocols.UC.PPT.GlobalSetup
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.AcceptCount
import CslibFrontier.Computability.Probabilistic.Finite
import CslibFrontier.Computability.Probabilistic.Sampling.Dyadic
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.FiniteNetwork
import CslibFrontier.Crypto.Protocols.UC.WordInterface.Finite
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# `Profile.execCut` Target Hardening and Strict-PPT Certificates for `ProgrammableRO`

Original library infrastructure (no cited theorem endpoint is claimed) advancing `#10521`, `#6043`,
and `#11047` on top of `ProgrammableROConcrete` and `ProgrammableRO`:

* **Ports & `Profile.execCut` profiles (`progRO*`):** plain-UC ports, a `2`-channel authenticated
  `WordInterface` (`progROGlobalInterface`), and matched `Profile.execCut`/`RuntimeBudget` profiles.
* **Dyadic-free, arbitrary-`X` caps & realization:** global reply bounds, unconditional
  `ProtocolCap`, steadiness-free `ExecCap`, and `0`-error concrete/asymptotic `Profile.execCut`
  realization of `indepTypedROFunc` by `localProgROProto`.
* **Fixed-instance strict PPT & sharpness (`#5285`):** `IsPPT` certificates for `indepTypedROFunc`,
  `localProgROProto`, and `localProgRODriftProto` under `[Finite X]` and `∃ k, card Val = 2 ^ k`,
  giving `BoundedEmulation`, closed `IsPPT encBool` laws, and exact sharpness converses.
* **Authenticated global-setup strict PPT:** polytime batch writes (`computable_progRO_patch`,
  `computable_progRO_program`), `GlobalSetup.IsPPT` for `ProgrammableRO.resource`,
  `GlobalProtocol.IsPPT` for `progROReaderProto`/`progROReinstallProto`, and `isPPT_globalExec`.
* **Sharp `Profile.execCut` separations:** `#10521` echo-doubling separation and sharp `< 1`
  programming-drift emulation (`(card Val)⁻¹`) with concrete/asymptotic/`BoundedEmulation`
  refutations.

## Model boundary

* **Pull-based word-port UC (`#10521`, `#6043`, `#11047`):** `1`-party, static-corruption,
  pull-based, uniform strict-PPT word-port UC with zero hardness assumptions and `PPT.GlobalSetup`.
  No equivalence with ITM UC [Canetti2020] or GUC [CanettiDPW2007] is claimed.
* **Fixed-instance strict PPT (`#5285`):** `*_isPPT_of_fixedFinite` certificates are uniform in
  `(κ, replyBound, C, req, state)` (including arbitrary `.program` batch lengths on `resource`),
  not uniform in `Nat.card X`, `Nat.card Sid`, or `Fintype.card Val`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.ProgrammableRO.progROBackPort`, `progROPartyPort`,
  `progRORoutedNetPort`, `progROBitsPort`, `progROGlobalInterface`, `progROExecCutTarget`,
  `progROExecCutSource`, `progRODriftExecCutTarget`, `progROExecCutRuntimeSource`,
  `progROExecCutRuntimeTarget`, `progRODriftExecCutRuntimeTarget`, `progRODoublingAdv`,
  `progROFeedbackEnv`.

## Main results

* Caps & realization: `Cslib.Crypto.Protocols.UC.ProgrammableRO.indepTypedROFunc_isReplyBounded`,
  `localProgROProto_isReplyBounded`, `localProgRODriftProto_isReplyBounded`,
  `protocolCap_indepTypedROFunc`, `protocolCap_localProgROProto`,
  `protocolCap_localProgRODriftProto`, `progROExecCutSource_eligible_dummy`,
  `progROExecCutSource_tests_dummy`, `tests_progROExecCutTarget_iff`,
  `tests_progROExecCutSource_iff`, `execCap_indepTypedROFunc_of_cost`,
  `execCap_localProgROProto_of_cost`, `execCap_localProgRODriftProto_of_cost`,
  `localProgRO_execCut_concreteWitness`, `localProgRO_execCut_concreteEmulates`,
  `localProgRO_execCut_witness`, `localProgRO_execCut_emulatesOn`.
* Fixed-instance strict PPT & sharpness: `indepTypedROFunc_isPPT_of_fixedFinite`,
  `localProgROProto_isPPT_of_fixedFinite`, `localProgRODriftProto_isPPT_of_fixedFinite`,
  `localProgRO_boundedEmulation_of_fixedFinite`, `isPPT_real_exec_localProgRO_execCut`,
  `isPPT_ideal_exec_indepTypedRO_execCut`, `not_indepTypedROFunc_isPPT_of_not_dyadic`,
  `not_localProgROProto_isPPT_of_not_dyadic`, `not_localProgRODriftProto_isPPT_of_not_dyadic`,
  `not_indepTypedROFunc_isPPT_of_infinite`, `not_localProgROProto_isPPT_of_infinite`,
  `not_localProgRODriftProto_isPPT_of_infinite`.
* Global-setup PPT: `computable_progRO_patch`, `computable_progRO_program`,
  `progROResource_isReplyBounded`, `progROResource_isPPT_of_fixedFinite`,
  `progROReaderProto_isReplyBounded`, `progROReinstallProto_isReplyBounded`,
  `progROReaderProto_isPPT_of_fixedFinite`, `progROReinstallProto_isPPT_of_fixedFinite`,
  `isPPT_globalExec_progROReader_of_fixedFinite`, `isPPT_globalExec_progROReinstall_of_fixedFinite`.
* Separations: `progRODoublingAdv_isPPT`, `progROFeedbackEnv_isPPT`,
  `not_adversaryCap_progRODoubling`, `progRO_echoDoubling_separation`,
  `localProgRO_drift_execCut_concreteEmulates`, `localProgRODriftCheckEnv_isPPT`,
  `localProgRODriftCheckEnv_hasPolyRequestCost`,
  `exists_budget_not_localProgRO_drift_concreteEmulates`,
  `not_localProgRO_drift_execCut_emulatesOn`, `not_localProgRO_drift_boundedEmulation`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020] (ePrint 2000/067, rev. Feb 2020).
* [R. Canetti, Y. Dodis, R. Pass, S. Walfish, *Universally Composable Security with Global
  Setup*][CanettiDPW2007] (TCC 2007 / ePrint 2006/432).
-/

public section

namespace Cslib.Crypto.Protocols.UC.ProgrammableRO

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.GlobalPort
open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. Word-Level Ports and `Profile.execCut` Profiles -/

section PortsAndProfiles

/-- Canonical unit backdoor word port for plain-UC `ProgrammableRO` protocols. -/
abbrev progROBackPort : WordPort Unit Unit := WordPort.ofDecoder Decoder.unit Decoder.unit

/-- Canonical single-party word port for typed local `ProgrammableRO` protocols on `(X, Val)`. -/
abbrev progROPartyPort {X Val : Type} {encX : X ↪ List Bool} {encVal : Val ↪ List Bool}
    (decX : Decoder encX) (decVal : Decoder encVal) : WordPort (Fin 1 × X) (Option Val) :=
  WordPort.party (n := 1) (WordPort.ofDecoder decX decVal)

/-- Canonical routed network word port for single-party plain-UC `ProgrammableRO` protocols. -/
abbrev progRORoutedNetPort {X Val : Type} {encX : X ↪ List Bool} {encVal : Val ↪ List Bool}
    (decX : Decoder encX) (decVal : Decoder encVal) :
    WordPort (RoutedNetQ 1 X Unit) (RoutedNetR Val Unit) :=
  WordPort.sum (progROPartyPort decX decVal) progROBackPort

/-- Unbounded bitstring control word port used by the `#10521` echo-doubling separation witness. -/
abbrev progROBitsPort : WordPort (List Bool) (List Bool) :=
  WordPort.ofDecoder Decoder.bits Decoder.bits

variable (X Val : Type) [DecidableEq X] [Fintype Val] [Nonempty Val]
variable {AdvQ AdvR : Type} (party : WordPort (Fin 1 × X) (Option Val))
  (back : WordPort Unit Unit) (control : WordPort AdvQ AdvR)

/-- `Profile.execCut`-hardened ideal target profile for `(indepTypedROFunc X Val).toProtocol`. -/
@[expose] noncomputable def progROExecCutTarget :
    Computational.Profile 1 X Val Unit Unit AdvQ AdvR :=
  Computational.Profile.execCut party back control (indepTypedROFunc X Val).toProtocol

/-- `Profile.execCut`-hardened source profile for `localProgROProto X Val`. -/
@[expose] noncomputable def progROExecCutSource :
    Computational.Profile 1 X Val Unit Unit AdvQ AdvR :=
  Computational.Profile.execCut party back control (localProgROProto X Val)

/-- `Profile.execCut`-hardened target profile for `localProgRODriftProto X Val x₀ v₀ v₁`. -/
@[expose] noncomputable def progRODriftExecCutTarget [DecidableEq Val] (x₀ : X) (v₀ v₁ : Val) :
    Computational.Profile 1 X Val Unit Unit AdvQ AdvR :=
  Computational.Profile.execCut party back control (localProgRODriftProto X Val x₀ v₀ v₁)

/-- Concrete `RuntimeBudget` source profile wrapping `progROExecCutSource`. -/
@[expose] noncomputable def progROExecCutRuntimeSource (minCap : ℕ → ℕ) :
    Computational.ConcreteProfile 1 X Val Unit Unit AdvQ AdvR Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime party control
    (progROExecCutSource X Val party back control) minCap

/-- Concrete `RuntimeBudget` ideal target profile wrapping `progROExecCutTarget`. -/
@[expose] noncomputable def progROExecCutRuntimeTarget (minCap : ℕ → ℕ) :
    Computational.ConcreteProfile 1 X Val Unit Unit AdvQ AdvR Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime party control
    (progROExecCutTarget X Val party back control) minCap

/-- Concrete `RuntimeBudget` drift target profile wrapping `progRODriftExecCutTarget`. -/
@[expose] noncomputable def progRODriftExecCutRuntimeTarget [DecidableEq Val]
    (x₀ : X) (v₀ v₁ : Val) (minCap : ℕ → ℕ) :
    Computational.ConcreteProfile 1 X Val Unit Unit AdvQ AdvR Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime party control
    (progRODriftExecCutTarget X Val party back control x₀ v₀ v₁) minCap

/-- The dummy adversary is eligible under `progROExecCutSource` at `WordPort.sum party back`. -/
theorem progROExecCutSource_eligible_dummy :
    (progROExecCutSource X Val party back (WordPort.sum party back)).Eligible
      (WordPort.sum party back) (dummyAdversary 1 (RoutedNetQ 1 X Unit) (RoutedNetR Val Unit)) :=
  ⟨Adversary.isPPT_dummyAdversary 1 (WordPort.sum party back), trivial⟩

/-! ### 2. Dyadic-Free, Arbitrary-`X` Reply Bounds, `ProtocolCap`, and `ExecCap` -/

/-- Global constant reply bound for `(indepTypedROFunc X Val).toProtocol` (dyadic-free). -/
theorem indepTypedROFunc_isReplyBounded :
    Machine.IsReplyBounded (indepTypedROFunc X Val).toProtocol WordInterface.empty
      (WordInterface.protocol party back) :=
  Machine.isReplyBounded_protocol_of_finite _ _ party back

/-- Global constant reply bound for `localProgROProto X Val` (dyadic-free). -/
theorem localProgROProto_isReplyBounded :
    Machine.IsReplyBounded (localProgROProto X Val) WordInterface.empty
      (WordInterface.protocol party back) :=
  Machine.isReplyBounded_protocol_of_finite _ _ party back

/-- Global constant reply bound for `localProgRODriftProto X Val x₀ v₀ v₁` (dyadic-free). -/
theorem localProgRODriftProto_isReplyBounded [DecidableEq Val] (x₀ : X) (v₀ v₁ : Val) :
    Machine.IsReplyBounded (localProgRODriftProto X Val x₀ v₀ v₁) WordInterface.empty
      (WordInterface.protocol party back) :=
  Machine.isReplyBounded_protocol_of_finite _ _ party back

/-- Unconditional `ProtocolCap` for `(indepTypedROFunc X Val).toProtocol`. -/
theorem protocolCap_indepTypedROFunc (S : ExecAdversary 1 X Val Unit Unit AdvQ AdvR)
    (C : Finset (Fin 1)) (Z : Environment 1 X Val AdvQ AdvR) :
    Computational.ProtocolCap party back (indepTypedROFunc X Val).toProtocol S C Z :=
  Computational.ReplyCap.of_global (absorbAdversary C S Z) C
    (indepTypedROFunc_isReplyBounded X Val party back).routeCorrupt

/-- Unconditional `ProtocolCap` for `localProgROProto X Val`. -/
theorem protocolCap_localProgROProto (A : ExecAdversary 1 X Val Unit Unit AdvQ AdvR)
    (C : Finset (Fin 1)) (Z : Environment 1 X Val AdvQ AdvR) :
    Computational.ProtocolCap party back (localProgROProto X Val) A C Z :=
  Computational.ReplyCap.of_global (absorbAdversary C A Z) C
    (localProgROProto_isReplyBounded X Val party back).routeCorrupt

/-- Unconditional `ProtocolCap` for `localProgRODriftProto X Val x₀ v₀ v₁`. -/
theorem protocolCap_localProgRODriftProto [DecidableEq Val] (x₀ : X) (v₀ v₁ : Val)
    (S : ExecAdversary 1 X Val Unit Unit AdvQ AdvR) (C : Finset (Fin 1))
    (Z : Environment 1 X Val AdvQ AdvR) :
    Computational.ProtocolCap party back (localProgRODriftProto X Val x₀ v₀ v₁) S C Z :=
  Computational.ReplyCap.of_global (absorbAdversary C S Z) C
    (localProgRODriftProto_isReplyBounded X Val party back x₀ v₀ v₁).routeCorrupt

/-- Every strict-PPT environment is admitted by `progROExecCutSource` against `dummyAdversary`. -/
theorem progROExecCutSource_tests_dummy (C : Finset (Fin 1))
    {Z : Environment 1 X Val (RoutedNetQ 1 X Unit) (RoutedNetR Val Unit)}
    (hZ : Z.IsPPT party (WordPort.sum party back)) :
    (progROExecCutSource X Val party back (WordPort.sum party back)).Tests party
      (WordPort.sum party back) (dummyAdversary 1 (RoutedNetQ 1 X Unit) (RoutedNetR Val Unit))
      C Z :=
  ⟨hZ, Computational.adversaryCap_dummy party (WordPort.sum party back) C Z,
    protocolCap_localProgROProto X Val party back _ C Z⟩

/-- `progROExecCutTarget` test admission reduces to `Z.IsPPT ∧ AdversaryCap`. -/
theorem tests_progROExecCutTarget_iff (S : ExecAdversary 1 X Val Unit Unit AdvQ AdvR)
    (C : Finset (Fin 1)) (Z : Environment 1 X Val AdvQ AdvR) :
    (progROExecCutTarget X Val party back control).Tests party control S C Z ↔
      Z.IsPPT party control ∧
        Computational.AdversaryCap party (WordPort.sum party back) control S C Z := by
  simp only [progROExecCutTarget, Computational.Profile.tests_execCut_iff, Computational.ExecCap,
    protocolCap_indepTypedROFunc X Val party back S C Z, and_true]

/-- `progROExecCutSource` test admission reduces to `Z.IsPPT ∧ AdversaryCap`. -/
theorem tests_progROExecCutSource_iff (A : ExecAdversary 1 X Val Unit Unit AdvQ AdvR)
    (C : Finset (Fin 1)) (Z : Environment 1 X Val AdvQ AdvR) :
    (progROExecCutSource X Val party back control).Tests party control A C Z ↔
      Z.IsPPT party control ∧
        Computational.AdversaryCap party (WordPort.sum party back) control A C Z := by
  simp only [progROExecCutSource, Computational.Profile.tests_execCut_iff, Computational.ExecCap,
    protocolCap_localProgROProto X Val party back A C Z, and_true]

/-- Steadiness-free `ExecCap` for `(indepTypedROFunc X Val).toProtocol` (`#10521`). -/
theorem execCap_indepTypedROFunc_of_cost {S : ExecAdversary 1 X Val Unit Unit AdvQ AdvR}
    (hS : S.IsPPT (WordPort.sum party back) control) (C : Finset (Fin 1))
    {Z : Environment 1 X Val AdvQ AdvR} (hcost : HasPolyRequestCost party control Z) :
    Computational.ExecCap party back control (indepTypedROFunc X Val).toProtocol S C Z :=
  ⟨(hS.liftAdversary (party := party)).replyCapOn_of_cost C Z hcost,
    protocolCap_indepTypedROFunc X Val party back S C Z⟩

/-- Steadiness-free `ExecCap` for `localProgROProto X Val` (`#10521`). -/
theorem execCap_localProgROProto_of_cost {A : ExecAdversary 1 X Val Unit Unit AdvQ AdvR}
    (hA : A.IsPPT (WordPort.sum party back) control) (C : Finset (Fin 1))
    {Z : Environment 1 X Val AdvQ AdvR} (hcost : HasPolyRequestCost party control Z) :
    Computational.ExecCap party back control (localProgROProto X Val) A C Z :=
  ⟨(hA.liftAdversary (party := party)).replyCapOn_of_cost C Z hcost,
    protocolCap_localProgROProto X Val party back A C Z⟩

/-- Steadiness-free `ExecCap` for `localProgRODriftProto X Val x₀ v₀ v₁` (`#10521`). -/
theorem execCap_localProgRODriftProto_of_cost [DecidableEq Val] (x₀ : X) (v₀ v₁ : Val)
    {S : ExecAdversary 1 X Val Unit Unit AdvQ AdvR}
    (hS : S.IsPPT (WordPort.sum party back) control) (C : Finset (Fin 1))
    {Z : Environment 1 X Val AdvQ AdvR} (hcost : HasPolyRequestCost party control Z) :
    Computational.ExecCap party back control (localProgRODriftProto X Val x₀ v₀ v₁) S C Z :=
  ⟨(hS.liftAdversary (party := party)).replyCapOn_of_cost C Z hcost,
    protocolCap_localProgRODriftProto X Val party back x₀ v₀ v₁ S C Z⟩

/-! ### 3. Concrete & Asymptotic `Profile.execCut` Realization -/

/-- Zero-error `RuntimeBudget` witness for `localProgROProto` into `progROExecCutRuntimeTarget`. -/
theorem localProgRO_execCut_concreteWitness (minCap : ℕ → ℕ)
    {A : ExecAdversary 1 X Val Unit Unit AdvQ AdvR}
    (hA : (progROExecCutSource X Val party back control).Eligible control A) :
    Computational.ConcreteWitness
      (progROExecCutRuntimeSource X Val party back control minCap)
      (progROExecCutRuntimeTarget X Val party back control minCap)
      (localProgROProto X Val) (indepTypedROFunc X Val).toProtocol A A
      (fun _ b => b) (fun _ _ => 0) :=
  Computational.ConcreteWitness.of_eval_eq hA
    (fun _ _ C Z _ ⟨⟨hAdv, _⟩, hRt⟩ =>
      ⟨⟨hAdv, protocolCap_indepTypedROFunc X Val party back A C Z⟩, hRt⟩)
    (eval_exec_localProgROProto X Val A)

/-- Zero-error `RuntimeBudget` concrete emulation of `indepTypedROFunc` by `localProgROProto`. -/
theorem localProgRO_execCut_concreteEmulates (minCap : ℕ → ℕ) :
    Computational.ConcreteEmulates
      (progROExecCutRuntimeSource X Val party back control minCap)
      (progROExecCutRuntimeTarget X Val party back control minCap)
      (localProgROProto X Val) (indepTypedROFunc X Val).toProtocol
      (fun _ b => b) (fun _ _ => 0) :=
  fun _ hA => ⟨_, localProgRO_execCut_concreteWitness X Val party back control minCap hA⟩

/-- Asymptotic `Profile.execCut` witness for `localProgROProto` realizing `indepTypedROFunc`. -/
theorem localProgRO_execCut_witness {A : ExecAdversary 1 X Val Unit Unit AdvQ AdvR}
    (hA : (progROExecCutSource X Val party back control).Eligible control A) :
    Computational.Witness party control
      (progROExecCutSource X Val party back control)
      (progROExecCutTarget X Val party back control)
      (localProgROProto X Val) (indepTypedROFunc X Val).toProtocol A A where
  eligible := hA
  carry C Z := fun ⟨hZ, hAdv, _⟩ =>
    ⟨hZ, hAdv, protocolCap_indepTypedROFunc X Val party back A C Z⟩
  close C Z _ := Computational.Close.of_eval_eq (eval_exec_localProgROProto X Val A C Z)

/-- Asymptotic `EmulatesOn` of `indepTypedROFunc` by `localProgROProto` in `Profile.execCut`. -/
theorem localProgRO_execCut_emulatesOn :
    Computational.EmulatesOn party control
      (progROExecCutSource X Val party back control)
      (progROExecCutTarget X Val party back control)
      (localProgROProto X Val) (indepTypedROFunc X Val).toProtocol :=
  fun _ hA => ⟨_, localProgRO_execCut_witness X Val party back control hA⟩

end PortsAndProfiles

/-! ### 4. Uniform Strict-PPT Certificates, `BoundedEmulation`, and Sharpness Boundaries -/

section StrictPPTAndSharpness

private theorem computable_partyIndex_fin1 {X Val : Type}
    (party : WordPort (Fin 1 × X) (Option Val)) :
    ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1) encBits (encFinite (Fin 1)) :=
  (ComputableInPolyTime.const (0 : Fin 1)).of_enc_eq fun _ => congrArg _ (Fin.eq_zero _)

private theorem finite_progROState (Sid X Val : Type) [Finite Sid] [Finite X] [Finite Val] :
    Finite (State (X := X) Sid (fun _ => Val)) :=
  Finite.of_injective (fun s : State (X := X) Sid (fun _ => Val) => s.cells)
    fun ⟨_⟩ ⟨_⟩ h => congrArg State.mk h

private theorem queriesSatisfy_read_dyadic {Sid X Val : Type} [DecidableEq Sid] [DecidableEq X]
    [Fintype Val] [Nonempty Val] (hdyad : ∃ k, Fintype.card Val = 2 ^ k)
    (sid : Sid) (x : X) (s : State (X := X) Sid (fun _ => Val)) :
    OracleComp.QueriesSatisfy IsDyadicDraw (read (X := X) (V := fun _ => Val) sid x s) := by
  cases h : s.cells sid x with
  | some v =>
    rw [read_hit sid x s v h]
    exact .pure _
  | none =>
    obtain ⟨k, hk⟩ := hdyad
    rw [read_miss sid x s h, OracleComp.queriesSatisfy_map_iff]
    exact (OracleComp.queriesSatisfy_map_iff _ _).mpr
      (OracleComp.QueriesSatisfy.query ⟨k, (Nat.sub_add_cancel Fintype.card_pos).trans hk⟩)

private theorem areDyadicDraws_sample {ι : Type} {S : ι → Type} {α : Type} {p : ProbComp α}
    (hp : OracleComp.QueriesSatisfy IsDyadicDraw p) :
    AreDyadicDraws (ProbOracleComp.sample (spec := S) p) := by
  induction p using OracleComp.induction with
  | pure _ => exact .pure _
  | query_bind q k ih =>
    obtain ⟨hq, hk⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hp
    exact OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨hq, fun a => ih a (hk a)⟩

private theorem progRO_closed_protocol_isPPT {X Val : Type} [Finite X]
    (π : Protocol 1 X Val Unit Unit) (hconst : ∀ κ C, π κ C = π 0 ∅)
    (hfin : Finite (π 0 ∅).State)
    (hinit : OracleComp.QueriesSatisfy IsDyadicDraw (π 0 ∅).init)
    (hstep : ∀ q s, AreDyadicDraws (((π 0 ∅).handle q).run s))
    (party : WordPort (Fin 1 × X) (Option Val)) (back : WordPort Unit Unit) :
    π.IsPPT party back := by
  let _ : ∀ q : Empty, Finite (OracleSpec.empty q) := fun q => q.elim
  let _ : ∀ _ : Finset (Fin 1), Finite (π 0 ∅).State := fun _ => hfin
  have hEq : π = fun _ _ => π 0 ∅ := funext fun κ => funext fun C => hconst κ C
  rw [hEq]
  obtain ⟨cert, _, _⟩ := PPTCertificate.exists_of_fixedFinite (n := 1) (fun _ => π 0 ∅)
    WordInterface.empty (WordInterface.protocol party back) (fun _ => hinit) (fun _ => hstep)
  exact ⟨cert⟩

section FixedFinitePlainUC

variable (X Val : Type) [Finite X] [DecidableEq X] [Fintype Val] [Nonempty Val]
  (party : WordPort (Fin 1 × X) (Option Val)) (back : WordPort Unit Unit)

/-- Fixed-instance (`#5285`) strict-PPT certificate for `indepTypedROFunc X Val` (sharp). -/
theorem indepTypedROFunc_isPPT_of_fixedFinite (hdyad : ∃ k, Fintype.card Val = 2 ^ k) :
    (indepTypedROFunc X Val).IsPPT party back := by
  let _ : Finite (State (X := X) Unit (fun _ => Val)) := finite_progROState Unit X Val
  let _ : Nonempty (State (X := X) Unit (fun _ => Val)) := ⟨empty⟩
  let decS := Decoder.finite (State (X := X) Unit (fun _ => Val))
  let codec := WordCodec.ofDecoder decS
  let _ := party.queryDecoder.computableInPolyTime
  let _ := decS.computableInPolyTime
  refine ⟨{
    stateCodec := codec
    init := (ComputableInPolyTime.const (codec.enc empty)).isPPTOn.congr fun _ => by
      simp only [indepTypedROFunc, map_pure]
      rfl
    onInput := (IsPPTOn.finite_cases
      (tag := fun p : List Bool × List Bool => (party.queryDecoder.decode p.1, decS.decode p.2))
      (tagEncoding := encProd party.query (encFinite (State (X := X) Unit (fun _ => Val))))
      (branch := fun ⟨⟨_, x⟩, s⟩ _ => (fun r => (party.reply r.1, codec.enc r.2)) <$>
        (((indepTypedROFunc X Val).onInput 0 x).run s))
      (by polytime) fun ⟨⟨_, x⟩, s⟩ =>
        isPPTOn_fixedDyadic (encProd encBits encBits) (encProd encBits encBits) _ (by
          dsimp only [indepTypedROFunc, StateT.run]
          rw [OracleComp.queriesSatisfy_map_iff, OracleComp.queriesSatisfy_map_iff]
          exact queriesSatisfy_read_dyadic hdyad () x s)).congr fun ⟨w, sw⟩ => by
        dsimp only [IdealFunctionality.wordStep, codec, WordCodec.ofDecoder]
        rw [Fin.eq_zero (party.queryDecoder.decode w).1]
        rfl
    onBackdoor := IdealFunctionality.wordStep_isPPTOn decS (fun p => ((), p.2))
      (indepTypedROFunc X Val).onBackdoor (fun _ _ => rfl) (ComputableInPolyTime.of_finite _)
    normalize := decS.computableInPolyTime.encoding_comp
    growth := fun _ => Nat.card (State (X := X) Unit (fun _ => Val))
    growth_poly := PolyBounded.const _
    preserve_onInput := fun _ _ res _ =>
      (@length_encFinite_lt (State (X := X) Unit (fun _ => Val)) _ res.2).le.trans
        (Nat.le_add_left _ _)
    preserve_onBackdoor := fun _ _ res _ =>
      (@length_encFinite_lt (State (X := X) Unit (fun _ => Val)) _ res.2).le.trans
        (Nat.le_add_left _ _) }⟩

/-- Fixed-instance (`#5285`) strict-PPT certificate for `localProgROProto X Val` (sharp). -/
theorem localProgROProto_isPPT_of_fixedFinite (hdyad : ∃ k, Fintype.card Val = 2 ^ k) :
    (localProgROProto X Val).IsPPT party back := by
  let _ : Finite (State (X := X) Unit (fun _ => Val)) := finite_progROState Unit X Val
  refine progRO_closed_protocol_isPPT (localProgROProto X Val) (fun _ _ => rfl)
    (inferInstanceAs (Finite (Unit × State (X := X) Unit (fun _ => Val))))
    (.pure _) (fun q ⟨⟨⟩, s⟩ => ?_) party back
  rcases q with ⟨_, x⟩ | ⟨⟩
  · change AreDyadicDraws (Equiv.prodAssoc (Option Val) Unit (localProgROSetup X Val 0 ∅).State <$>
      (localProgROSetup X Val 0 ∅).runFrom
        ((some <$> ProbOracleComp.query (spec := fun _ : X => Val) x) >>= fun a => pure (a, ())) s)
    rw [bind_pure_comp, Functor.map_map, Machine.runFrom_map, Machine.runFrom_query,
      AreDyadicDraws, OracleComp.queriesSatisfy_map_iff, OracleComp.queriesSatisfy_map_iff]
    exact areDyadicDraws_sample (queriesSatisfy_read_dyadic hdyad () x s)
  · exact .pure _

/-- Fixed-instance (`#5285`) strict-PPT certificate for `localProgRODriftProto X Val x₀ v₀ v₁`. -/
theorem localProgRODriftProto_isPPT_of_fixedFinite [DecidableEq Val] (x₀ : X) (v₀ v₁ : Val)
    (hdyad : ∃ k, Fintype.card Val = 2 ^ k) :
    (localProgRODriftProto X Val x₀ v₀ v₁).IsPPT party back := by
  let _ : Finite (State (X := X) Unit (fun _ => Val)) := finite_progROState Unit X Val
  refine progRO_closed_protocol_isPPT (localProgRODriftProto X Val x₀ v₀ v₁) (fun _ _ => rfl)
    (inferInstanceAs (Finite (Unit × State (X := X) Unit (fun _ => Val))))
    (.pure _) (fun q ⟨⟨⟩, s⟩ => ?_) party back
  rcases q with ⟨_, x⟩ | ⟨⟩
  · change AreDyadicDraws
      (Equiv.prodAssoc (Option Val) Unit (localProgRODriftSetup X Val x₀ v₀ v₁ 0 ∅).State <$>
        (localProgRODriftSetup X Val x₀ v₀ v₁ 0 ∅).runFrom
          ((some <$> ProbOracleComp.query (spec := fun _ : X => Val) x) >>=
            fun a => pure (a, ())) s)
    rw [bind_pure_comp, Functor.map_map, Machine.runFrom_map, Machine.runFrom_query,
      AreDyadicDraws, OracleComp.queriesSatisfy_map_iff, OracleComp.queriesSatisfy_map_iff]
    exact areDyadicDraws_sample ((queriesSatisfy_read_dyadic hdyad () x s).bind fun _ => by
      dsimp only
      split_ifs <;> exact .pure _)
  · exact .pure _

/-- Fixed-instance (`#5285`) `Computational.BoundedEmulation` for `localProgROProto` (`#10521`). -/
theorem localProgRO_boundedEmulation_of_fixedFinite (hdyad : ∃ k, Fintype.card Val = 2 ^ k)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR) :
    Computational.BoundedEmulation party control back back
      (localProgROProto X Val) (indepTypedROFunc X Val).toProtocol where
  routing := computable_partyIndex_fin1 party
  real := localProgROProto_isPPT_of_fixedFinite X Val party back hdyad
  ideal := (indepTypedROFunc_isPPT_of_fixedFinite X Val party back hdyad).toProtocol
  emulates := localProgRO_execCut_emulatesOn X Val party back control

/-- Closed untruncated real-world `IsPPT encBool` law for `localProgROProto` (`#10521`). -/
theorem isPPT_real_exec_localProgRO_execCut (hdyad : ∃ k, Fintype.card Val = 2 ^ k)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {A : ExecAdversary 1 X Val Unit Unit AdvQ AdvR}
    (hA : (progROExecCutSource X Val party back control).Eligible control A) (C : Finset (Fin 1))
    {Z : Environment 1 X Val AdvQ AdvR}
    (hZ : (progROExecCutSource X Val party back control).Tests party control A C Z) :
    IsPPT encBool fun κ z => exec (localProgROProto X Val) A C Z κ z := by
  obtain ⟨hZppt, hAdv, hProto⟩ := hZ
  exact isPPT_exec_of_reachable (computable_partyIndex_fin1 party)
    (localProgROProto_isPPT_of_fixedFinite X Val party back hdyad) hA.1 hZppt C hAdv hProto

/-- Closed untruncated ideal-world `IsPPT encBool` law for `indepTypedROFunc` (`#10521`). -/
theorem isPPT_ideal_exec_indepTypedRO_execCut (hdyad : ∃ k, Fintype.card Val = 2 ^ k)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {S : ExecAdversary 1 X Val Unit Unit AdvQ AdvR}
    (hS : (progROExecCutTarget X Val party back control).Eligible control S) (C : Finset (Fin 1))
    {Z : Environment 1 X Val AdvQ AdvR}
    (hZ : (progROExecCutTarget X Val party back control).Tests party control S C Z) :
    IsPPT encBool fun κ z => exec (indepTypedROFunc X Val).toProtocol S C Z κ z := by
  obtain ⟨hZppt, hAdv, hProto⟩ := hZ
  exact isPPT_exec_of_reachable (computable_partyIndex_fin1 party)
    (indepTypedROFunc_isPPT_of_fixedFinite X Val party back hdyad).toProtocol hS.1 hZppt C hAdv
    hProto

end FixedFinitePlainUC

/-! #### Sharpness of the dyadic-range and finite-domain hypotheses for `IsPPT` -/

private def progROPeekEnv {X Val : Type} [DecidableEq Val] (x₀ : X) (v₀ : Val) :
    Environment 1 X Val (RoutedNetQ 1 X Unit) (RoutedNetR Val Unit) := fun _ _ =>
  (fun r => decide (r = some v₀)) <$> ProbOracleComp.query
    (spec := execSpec 1 X Val (RoutedNetQ 1 X Unit) (RoutedNetR Val Unit)) (.inl ((0 : Fin 1), x₀))

private theorem progROPeekEnv_isPPT {X Val : Type} [Finite Val] [DecidableEq Val]
    (x₀ : X) (v₀ : Val) (party : WordPort (Fin 1 × X) (Option Val)) (back : WordPort Unit Unit) :
    (progROPeekEnv x₀ v₀).IsPPT party (WordPort.sum party back) := by
  let iE := WordInterface.exec party (WordPort.sum party back)
  refine (iE.isOraclePPTOn_lowerWith_queryBind
    (q := fun _ : EnvParam => (.inl ((0 : Fin 1), x₀) : (Fin 1 × X) ⊕ RoutedNetQ 1 X Unit))
    (k := fun _ w => pure (decide (party.replyDecoder.decode w = some v₀)))
    (.const _) (.const _) (by realize_ppt)
    (iE.isOraclePPTOn_lowerWith_pure (lim := fun p : EnvParam × List Bool => p.1.replyBound)
      ((ComputableInPolyTime.of_finite fun r : Option Val => decide (r = some v₀)).comp
        (party.replyDecoder.computableInPolyTime.comp (.snd encEnvParam encBits))))).congr
    fun _ _ _ _ => ?_
  refine congrArg (fun m => ProbOracleComp.runWith _ (ProbOracleComp.lowerWith iE _ m) _) ?_
  rw [progROPeekEnv, map_eq_bind_pure_comp]
  congr 1
  funext r
  change pure (decide (party.replyDecoder.decode (party.reply r) = some v₀)) = _
  rw [party.replyDecoder.decode_enc]
  rfl

private theorem exists_odd_prime_dvd_of_not_two_pow {m : ℕ} (hm : 0 < m)
    (hnd : ¬ ∃ k, m = 2 ^ k) : ∃ p, p.Prime ∧ p ≠ 2 ∧ p ∣ m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h2 : 2 ∣ m
    · obtain ⟨q, rfl⟩ := h2
      obtain ⟨p, hpp, hp2, hpq⟩ := ih q (by omega) (by omega)
        fun ⟨k, hk⟩ => hnd ⟨k + 1, by rw [hk, pow_succ']⟩
      exact ⟨p, hpp, hp2, dvd_mul_of_dvd_right hpq 2⟩
    · obtain ⟨p, hpp, hpm⟩ := Nat.exists_prime_and_dvd fun h1 => hnd ⟨0, h1⟩
      exact ⟨p, hpp, fun h => h2 (h ▸ hpm), hpm⟩

private theorem not_isPPT_of_eval_peek_uniform {X Val : Type} [Fintype Val] [Nonempty Val]
    [DecidableEq Val] (x₀ : X) (v₀ : Val) (hnd : ¬ ∃ k, Fintype.card Val = 2 ^ k)
    (party : WordPort (Fin 1 × X) (Option Val)) (back : WordPort Unit Unit)
    {π : Protocol 1 X Val Unit Unit} (hπ : π.IsPPT party back)
    (heval : (exec π (dummyAdversary 1 _ _) ∅ (progROPeekEnv x₀ v₀) 0 []).eval =
      (PMF.uniformOfFintype Val).map fun v => decide (v = v₀)) : False := by
  obtain ⟨p, hpp, hp2, hpm⟩ := exists_odd_prime_dvd_of_not_two_pow Fintype.card_pos hnd
  have hp : IsPPT encBool fun κ z => exec π (dummyAdversary 1 _ _) ∅ (progROPeekEnv x₀ v₀) κ z :=
    isPPT_exec (computable_partyIndex_fin1 party) hπ
      (Machine.isReplyBounded_protocol_of_finite _ _ party back)
      (Adversary.isPPT_dummyAdversary 1 (WordPort.sum party back))
      (Machine.isReplyBounded_id (WordInterface.net (WordPort.sum party back)))
      (progROPeekEnv_isPPT x₀ v₀ party back) ∅
  obtain ⟨_, _, _, machine, _, _, hrun⟩ := hp.on.exists_halting_polyClock
  have htm := congrArg (fun d : PMF (List Bool) => d (encBool true)) (hrun (0, [])).1
  have hne : encBool true ≠ encBool false := fun h => Bool.noConfusion (encBool.injective h)
  have hmap : ((exec π (dummyAdversary 1 _ _) ∅ (progROPeekEnv x₀ v₀) 0 []).eval.map encBool)
      (encBool true) = (Fintype.card Val : ℝ≥0∞)⁻¹ := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool, heval,
      Probability.PMF.map_decide_eq_apply_true, Probability.PMF.uniformOfFintype_apply]
    simp only [hne, ↓reduceIte, add_zero]
  exact machine.eval_runClosed_apply_ne_inv _ _ (encBool true) hpp hp2 hpm (htm.symm.trans hmap)

private theorem eval_exec_indepTypedRO_peek {X Val : Type} [DecidableEq X] [Fintype Val]
    [Nonempty Val] [DecidableEq Val] (x₀ : X) (v₀ : Val) :
    (exec (indepTypedROFunc X Val).toProtocol (dummyAdversary 1 _ _) ∅
        (progROPeekEnv x₀ v₀) 0 []).eval =
      (PMF.uniformOfFintype Val).map fun v => decide (v = v₀) := by
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  uc_norm [corruptRouter, IdealFunctionality.toProtocol, indepTypedROFunc, progROPeekEnv,
    Finset.notMem_empty, ↓reduceIte, StateT.run, read_miss () x₀ empty rfl, ProbComp.eval_uniform,
    Option.some.injEq]

private theorem not_injective_state_listBool {X Val : Type} [Infinite X] [Nonempty Val]
    (enc : State (X := X) Unit (fun _ => Val) → List Bool) (hinj : Function.Injective enc) :
    False := by
  classical
  let emb : ℕ ↪ X := Infinite.natEmbedding X
  let toState : (ℕ → Bool) → State (X := X) Unit (fun _ => Val) := fun f =>
    ⟨fun _ x => if h : ∃ n, emb n = x then if f (Classical.choose h) then
      some (Classical.arbitrary Val) else none else none⟩
  have htoState : Function.Injective toState := fun f g hfg => funext fun n => by
    have hcell := congrFun (congrFun (congrArg State.cells hfg) ()) (emb n)
    have hch : ∀ h : ∃ m, emb m = emb n, Classical.choose h = n :=
      fun h => emb.injective (Classical.choose_spec h)
    simp only [toState, dite_eq_left (⟨n, rfl⟩ : ∃ m, emb m = emb n), hch] at hcell
    cases hf : f n <;> cases hg : g n <;>
      simp only [hf, hg, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hcell ⊢
  have _ : Countable (ℕ → Bool) := Function.Injective.countable (hinj.comp htoState)
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨k, hk⟩ := he fun n => !(e n n)
  have hkk := congrFun hk k
  cases h : e k k <;> simp only [h, Bool.not_true, Bool.not_false, Bool.false_eq_true,
    Bool.true_eq_false] at hkk

section SharpnessTheorems

variable (X Val : Type) [DecidableEq X] [Fintype Val] [Nonempty Val]
  (party : WordPort (Fin 1 × X) (Option Val)) (back : WordPort Unit Unit)

/-- Dyadic sharpness for `indepTypedROFunc X Val` (holds without `[Finite X]`). -/
theorem not_indepTypedROFunc_isPPT_of_not_dyadic (hnd : ¬ ∃ k, Fintype.card Val = 2 ^ k) :
    ¬ (indepTypedROFunc X Val).IsPPT party back :=
  fun hF => by
    classical
    exact not_isPPT_of_eval_peek_uniform (party.queryDecoder.decode []).2
      (Classical.arbitrary Val) hnd party back hF.toProtocol (eval_exec_indepTypedRO_peek _ _)

/-- Dyadic sharpness for `localProgROProto X Val` (holds without `[Finite X]`). -/
theorem not_localProgROProto_isPPT_of_not_dyadic (hnd : ¬ ∃ k, Fintype.card Val = 2 ^ k) :
    ¬ (localProgROProto X Val).IsPPT party back :=
  fun hP => by
    classical
    exact not_isPPT_of_eval_peek_uniform (party.queryDecoder.decode []).2
      (Classical.arbitrary Val) hnd party back hP
      ((eval_exec_localProgROProto X Val _ _ _ _ _).trans (eval_exec_indepTypedRO_peek _ _))

/-- Dyadic sharpness for `localProgRODriftProto X Val x₀ v₀ v₁`. -/
theorem not_localProgRODriftProto_isPPT_of_not_dyadic [DecidableEq Val] (x₀ : X) (v₀ v₁ : Val)
    (hnd : ¬ ∃ k, Fintype.card Val = 2 ^ k) :
    ¬ (localProgRODriftProto X Val x₀ v₀ v₁).IsPPT party back := fun hP => by
  refine not_isPPT_of_eval_peek_uniform x₀ v₀ hnd party back hP ?_
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  uc_norm [corruptRouter, localProgRODriftProto, HybridFunctionality.close,
    HybridFunctionality.toMachine, Machine.comp, localProgROFront, localProgRODriftSetup,
    progROPeekEnv, Finset.notMem_empty, ↓reduceIte, StateT.run, StateT.lift, Equiv.prodAssoc_apply,
    read_miss () x₀ empty rfl, ProbComp.eval_uniform]
  refine congrArg (PMF.bind _) (funext fun v => ?_)
  by_cases hv : v = v₀ <;>
    simp only [hv, empty_cells, and_self, and_false, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind,
      Function.comp_apply]
  · change PMF.pure (decide (some v₀ = some v₀)) = PMF.pure true
    simp only [decide_true]
  · change PMF.pure (decide (some v = some v₀)) = PMF.pure false
    simp only [Option.some.injEq, hv, decide_false]

/-- Finite-domain sharpness for `indepTypedROFunc X Val` (`[Infinite X]`). -/
theorem not_indepTypedROFunc_isPPT_of_infinite [Infinite X] :
    ¬ (indepTypedROFunc X Val).IsPPT party back :=
  fun ⟨cert⟩ => not_injective_state_listBool cert.stateCodec.enc cert.stateCodec.enc.injective

/-- Finite-domain sharpness for `localProgROProto X Val` (`[Infinite X]`). -/
theorem not_localProgROProto_isPPT_of_infinite [Infinite X] :
    ¬ (localProgROProto X Val).IsPPT party back :=
  fun ⟨cert⟩ => not_injective_state_listBool (fun s => (cert.codec 0 ∅).enc ((), s))
    ((cert.codec 0 ∅).enc.injective.comp fun _ _ h => (Prod.mk.inj h).2)

/-- Finite-domain sharpness for `localProgRODriftProto X Val x₀ v₀ v₁` (`[Infinite X]`). -/
theorem not_localProgRODriftProto_isPPT_of_infinite [Infinite X] [DecidableEq Val]
    (x₀ : X) (v₀ v₁ : Val) : ¬ (localProgRODriftProto X Val x₀ v₀ v₁).IsPPT party back :=
  fun ⟨cert⟩ => not_injective_state_listBool (fun s => (cert.codec 0 ∅).enc ((), s))
    ((cert.codec 0 ∅).enc.injective.comp fun _ _ h => (Prod.mk.inj h).2)

end SharpnessTheorems

end StrictPPTAndSharpness

/-! ### 5. Authenticated Global-Setup Word Interface and Strict-PPT Certificates -/

section GlobalSetupPPT

private def posEquiv (Sid : Type) (n : ℕ) : Position Sid n ≃ Sid × Option (Fin n) :=
  ⟨fun p => (p.sid, p.party), fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩

private def callerEquiv (I : Type) : Caller I ≃ Bool ⊕ I :=
  ⟨fun | .environment => .inl false | .adversary => .inl true | .component i => .inr i,
   fun | .inl false => .environment | .inl true => .adversary | .inr i => .component i,
   fun c => by cases c <;> rfl, fun x => by rcases x with (_ | _) | _ <;> rfl⟩

private def writesEquiv (X Val : Type) : Writes (fun _ : X => Val) ≃ List (X × Val) :=
  ⟨fun w => w.map fun e => (e.1, e.2), fun l => l.map fun p => ⟨p.1, p.2⟩,
   fun w => by induction w with | nil => rfl | cons e _ ih => exact congrArg (List.cons e) ih,
   fun l => by induction l with | nil => rfl | cons p _ ih => exact congrArg (List.cons p) ih⟩

private noncomputable def callerEnc (n : ℕ) {Sid : Type} (encSid : Sid ↪ List Bool) :
    Caller (Position Sid n) ↪ List Bool :=
  (callerEquiv (Position Sid n)).toEmbedding.trans
    (encSum encBool ((posEquiv Sid n).toEmbedding.trans
      (encProd encSid (encFinite (Option (Fin n))))))

private noncomputable def callerDecoder (n : ℕ) {Sid : Type} {encSid : Sid ↪ List Bool}
    (decSid : Decoder encSid) : Decoder (callerEnc n encSid) :=
  let _ : Nonempty (Option (Fin n)) := ⟨none⟩
  Decoder.mapEquiv
    (Decoder.sum Decoder.bool
      (Decoder.mapEquiv (Decoder.pair decSid (Decoder.finite (Option (Fin n)))) (posEquiv Sid n)))
    (callerEquiv (Position Sid n))

/-- Constructive two-channel `WordInterface` for
`Stamped (Position Sid n) (Reply Sid (fun _ : X => Val))`: channel `false` carries `.read sid x`
(reply `Val`) and channel `true` carries `.program w` batch writes (reply `Bool`). -/
noncomputable def progROGlobalInterface (n : ℕ) {Sid X Val : Type}
    {encSid : Sid ↪ List Bool} {encX : X ↪ List Bool} {encVal : Val ↪ List Bool}
    (decSid : Decoder encSid) (decX : Decoder encX) (decVal : Decoder encVal) :
    WordInterface (Stamped (Position Sid n) (Reply Sid (fun _ : X => Val))) :=
  let encRead := encProd (callerEnc n encSid) (encProd encSid encX)
  let encProg := encProd (callerEnc n encSid)
    ((writesEquiv X Val).toEmbedding.trans (encList (encProd encX encVal)))
  let dRead : Decoder encRead := (callerDecoder n decSid).pair (decSid.pair decX)
  let dProg : Decoder encProg :=
    (callerDecoder n decSid).pair ((decX.pair decVal).list.mapEquiv (writesEquiv X Val))
  { Channel := Bool
    channel := fun | (_, .read _ _) => false | (_, .program _) => true
    request := fun | (c, .read sid x) => encRead (c, (sid, x)) | (c, .program w) => encProg (c, w)
    decodeQuery := fun
      | false, w => let ⟨c, sid, x⟩ := dRead.decode w; (c, .read sid x)
      | true, w => let ⟨c, ws⟩ := dProg.decode w; (c, .program ws)
    decodeQuery_request
      | (_, .read _ _) => by simp only [dRead.decode_enc]
      | (_, .program _) => by simp only [dProg.decode_enc]
    reply := fun | (_, .read _ _) => encVal | (_, .program _) => encBool
    decodeReply := fun | (_, .read _ _) => decVal.decode | (_, .program _) => Decoder.bool.decode
    decodeReply_reply
      | (_, .read _ _), v => decVal.decode_enc v
      | (_, .program _), b => Decoder.bool.decode_enc b
    replyNormalize := fun
      | false, w => encVal (decVal.decode w)
      | true, w => encBool (Decoder.bool.decode w)
    reply_decodeReply | (_, .read _ _), _ => rfl | (_, .program _), _ => rfl
    computable_replyNormalize :=
      (ComputableInPolyTime.finite_cases (tag := Prod.fst)
        (branch := fun b (p : Bool × List Bool) =>
          cond b (encBool (Decoder.bool.decode p.2)) (encVal (decVal.decode p.2)))
        (.fst _ _) fun
          | false => decVal.computableInPolyTime.encoding_comp.comp (.snd _ _)
          | true => Decoder.bool.computableInPolyTime.encoding_comp.comp (.snd _ _)).of_enc_eq
        fun ⟨b, _⟩ => by cases b <;> rfl
    requestNormalize := fun
      | false, w => encRead (dRead.decode w)
      | true, w => encProg (dProg.decode w)
    request_decodeQuery | false, _ => ⟨rfl, rfl⟩ | true, _ => ⟨rfl, rfl⟩
    computable_requestNormalize :=
      (ComputableInPolyTime.finite_cases (tag := Prod.fst)
        (branch := fun b (p : Bool × List Bool) =>
          cond b (encProg (dProg.decode p.2)) (encRead (dRead.decode p.2)))
        (.fst _ _) fun
          | false => dRead.computableInPolyTime.encoding_comp.comp (.snd _ _)
          | true => dProg.computableInPolyTime.encoding_comp.comp (.snd _ _)).of_enc_eq
        fun ⟨b, _⟩ => by cases b <;> rfl }

/-- Global reply bound for `ProgrammableRO.resource n Sid (fun _ => Val)` (dyadic-free). -/
theorem progROResource_isReplyBounded (n : ℕ) {Sid X Val : Type} [DecidableEq Sid] [DecidableEq X]
    [Fintype Val] [Nonempty Val]
    {encSid : Sid ↪ List Bool} {encX : X ↪ List Bool} {encVal : Val ↪ List Bool}
    (decSid : Decoder encSid) (decX : Decoder encX) (decVal : Decoder encVal) :
    Machine.IsReplyBounded (n := 0) (fun κ _ => resource n Sid (fun _ => Val) κ)
      WordInterface.empty (progROGlobalInterface n decSid decX decVal) := by
  obtain ⟨B, hB⟩ := (Set.finite_range fun v : Val => (encVal v).length).bddAbove
  refine ⟨fun _ => max B 1, PolyBounded.const _, fun _ q _ x _ => ?_⟩
  rcases q with ⟨_, ⟨_, _⟩ | _⟩
  · exact (hB ⟨x.1, rfl⟩).trans (le_max_left _ _)
  · exact (show (encBool x.1).length ≤ 1 by cases x.1 <;> decide).trans (le_max_right _ _)

private theorem finite_progROCaller (n : ℕ) (Sid : Type) [Finite Sid] :
    Finite (Caller (Position Sid n)) :=
  let _ : Finite (Position Sid n) := Finite.of_equiv _ (posEquiv Sid n).symm
  Finite.of_equiv _ (callerEquiv (Position Sid n)).symm

/-- Polynomial-time evaluation of `ProgrammableRO.patch` on arbitrary-length write lists
`List (X × Val)` over a fixed finite domain `X` (`#5285`). -/
theorem computable_progRO_patch {X Val : Type} [Finite X] [DecidableEq X] [Finite Val]
    {encX : X ↪ List Bool} {encVal : Val ↪ List Bool} :
    ComputableInPolyTime
      (fun p : List (X × Val) × (X → Option Val) =>
        patch (X := X) (V := fun _ => Val) (p.1.map fun q => ⟨q.1, q.2⟩) p.2)
      (encProd (encList (encProd encX encVal)) (encFinite (X → Option Val)))
      (encFinite (X → Option Val)) := by
  let _ := Fintype.ofFinite X
  have hrec : ∀ xs : List X, ComputableInPolyTime
      (fun w : List (X × Val) => fun x : X => if x ∈ xs then w.lookup x else none)
      (encList (encProd encX encVal)) (encFinite (X → Option Val)) := fun xs => by
    induction xs with
    | nil =>
      exact (ComputableInPolyTime.const (fun _ : X => (none : Option Val))).of_enc_eq fun _ =>
        congrArg _ (funext fun _ => by simp only [List.not_mem_nil, ↓reduceIte])
    | cons x₀ rest ih =>
      refine ((ComputableInPolyTime.of_finite
          (encIn := encProd (encSilentOption encVal) (encFinite (X → Option Val)))
          fun p => Function.update p.2 x₀ p.1).comp
        ((ComputableInPolyTime.listLookup_with (encK := encX) (encV := encVal) .id'
          (.const x₀)).prod ih)).of_enc_eq fun _ => congrArg _ (funext fun x => by
            by_cases hx : x = x₀
            · subst hx
              simp only [Function.comp_apply, Function.update_self, List.mem_cons, true_or,
                ↓reduceIte]
            · simp only [Function.comp_apply, Function.update_of_ne hx, List.mem_cons, hx,
                false_or])
  have htbl : ComputableInPolyTime (fun w : List (X × Val) => fun x : X => w.lookup x)
      (encList (encProd encX encVal)) (encFinite (X → Option Val)) :=
    (hrec Finset.univ.toList).of_enc_eq fun _ =>
      congrArg _ (funext fun _ => by simp only [Finset.mem_toList, Finset.mem_univ, ↓reduceIte])
  refine ((ComputableInPolyTime.of_finite
      (encIn := encProd (encFinite (X → Option Val)) (encFinite (X → Option Val)))
      (fun p : (X → Option Val) × (X → Option Val) => fun x => (p.1 x).or (p.2 x))).comp
    ((htbl.comp (.fst _ _)).prod (.snd _ _))).of_enc_eq fun ⟨w, c⟩ =>
    congrArg _ (funext fun x => ?_)
  dsimp only [Function.comp_apply]
  rw [patch_apply]
  induction w with
  | nil => rfl
  | cons q ws ih =>
    rcases q with ⟨y, v⟩
    by_cases h : x = y
    · subst h
      simp only [List.map_cons, List.lookup_cons_self, List.dlookup_cons_eq]
    · simp only [List.map_cons, List.lookup, beq_false_of_ne h]
      rw [List.dlookup_cons_ne (β := fun _ : X => Val) _ ⟨y, v⟩ h, ih]

/-- Polynomial-time evaluation of authenticated batch writes `ProgrammableRO.program` on
arbitrary-length `List (X × Val)` batches for fixed finite `Sid, X, Val` (`#5285`). -/
theorem computable_progRO_program (n : ℕ) {Sid X Val : Type}
    [Finite Sid] [DecidableEq Sid] [Finite X] [DecidableEq X] [Finite Val]
    [Finite (State (X := X) Sid (fun _ => Val))]
    {encC : Caller (Position Sid n) ↪ List Bool} {encX : X ↪ List Bool} {encVal : Val ↪ List Bool} :
    ComputableInPolyTime
      (fun ⟨c, ls, s⟩ => program c (ls.map fun q => ⟨q.1, q.2⟩) s)
      (encProd encC
        (encProd (encList (encProd encX encVal)) (encFinite (State (X := X) Sid (fun _ => Val)))))
      (encProd encBool (encFinite (State (X := X) Sid (fun _ => Val)))) := by
  let _ := finite_progROCaller n Sid
  let applyTab : Caller (Position Sid n) × (X → Option Val) × State (X := X) Sid (fun _ => Val) →
      Bool × State (X := X) Sid (fun _ => Val) := fun
    | ⟨.component ⟨i, none⟩, tab, s⟩ =>
      (true, ⟨Function.update s.cells i fun x => (tab x).or (s.cells i x)⟩)
    | ⟨_, _, s⟩ => (false, s)
  refine ((ComputableInPolyTime.of_finite
    (encIn := encProd encC (encProd (encFinite (X → Option Val))
      (encFinite (State (X := X) Sid (fun _ => Val))))) applyTab).comp
    ((ComputableInPolyTime.fst _ _).prod
      ((((computable_progRO_patch (encX := encX) (encVal := encVal)).comp
          (.prod .id' (.const fun _ => none))).comp
        ((ComputableInPolyTime.fst _ _).comp (.snd _ _))).prod
        ((ComputableInPolyTime.snd _ _).comp (.snd _ _))))).of_enc_eq fun ⟨c, ls, s⟩ =>
    congrArg _ ?_
  rcases c with _ | _ | ⟨i, _ | _⟩ <;> try rfl
  simp only [Function.comp_apply, applyTab, program_component_none, commit, Prod.mk.injEq, true_and,
    State.mk.injEq]
  congr 1
  funext x
  simp only [patch_apply, Option.or_none]

/-- Fixed-instance (`#5285`) uniform strict-PPT certificate (`GlobalSetup.IsPPT`) for
`ProgrammableRO.resource n Sid (fun _ => Val)` over `progROGlobalInterface` (handling
arbitrary-length `.program` batches in polynomial time). -/
theorem progROResource_isPPT_of_fixedFinite (n : ℕ) {Sid X Val : Type}
    [Finite Sid] [DecidableEq Sid] [Finite X] [DecidableEq X] [Fintype Val] [Nonempty Val]
    (hdyad : ∃ k, Fintype.card Val = 2 ^ k)
    {encSid : Sid ↪ List Bool} {encX : X ↪ List Bool} {encVal : Val ↪ List Bool}
    (decSid : Decoder encSid) (decX : Decoder encX) (decVal : Decoder encVal) :
    (resource n Sid (fun _ => Val)).IsPPT (progROGlobalInterface n decSid decX decVal) := by
  let _ : Finite (State (X := X) Sid (fun _ => Val)) := finite_progROState Sid X Val
  let _ : Nonempty (State (X := X) Sid (fun _ => Val)) := ⟨empty⟩
  let _ := finite_progROCaller n Sid
  let decS := Decoder.finite (State (X := X) Sid (fun _ => Val))
  let codec := WordCodec.ofDecoder decS
  let encCall := encHandlerCall (encPPTParam 0) (encFinite Bool) encBits
  let dRead := (callerDecoder n decSid).pair (decSid.pair decX)
  let dPairs := (callerDecoder n decSid).pair (decX.pair decVal).list
  let getCh : ComputableInPolyTime (fun ⟨_, ⟨ch, _⟩, _⟩ => ch) encCall (encFinite Bool) :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp (.snd _ _))
  let getW : ComputableInPolyTime (fun ⟨_, ⟨_, w⟩, _⟩ => w) encCall encBits :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp (.snd _ _))
  let getS : ComputableInPolyTime (fun ⟨_, _, sw⟩ => sw) encCall encBits :=
    (ComputableInPolyTime.snd _ _).comp (.snd _ _)
  refine ⟨{
    codec := fun _ _ => codec
    init := (ComputableInPolyTime.const (codec.enc empty)).isPPTOn.congr fun _ => rfl
    handle := by
      change IsOraclePPTOn encCall (encProd encBits encBits) _
      refine (IsOraclePPTOn.finite_cases (tag := fun ⟨_, ⟨ch, _⟩, _⟩ => ch)
          (branch := fun b ⟨p, ⟨_, w⟩, sw⟩ => wordHandle (n := 0)
            (fun κ _ => resource n Sid (fun _ => Val) κ) WordInterface.empty
            (progROGlobalInterface n decSid decX decVal) (fun _ _ => codec) p (b, w) sw)
          getCh fun b => ?_).congr fun ⟨_, ⟨ch, _⟩, _⟩ _ _ _ => by cases ch <;> rfl
      cases b
      · refine (IsPPTOn.finite_cases
          (tag := fun ⟨_, ⟨_, w⟩, sw⟩ => (dRead.decode w, decS.decode sw))
          (tagEncoding := encProd (encProd (callerEnc n encSid) (encProd encSid encX))
            (encFinite (State (X := X) Sid (fun _ => Val))))
          (branch := fun ⟨⟨_, sid, x₀⟩, s⟩ _ => (fun r => (encVal r.1, codec.enc r.2)) <$>
            read (X := X) (V := fun _ => Val) sid x₀ s)
          ((dRead.computableInPolyTime.comp getW).prod (decS.computableInPolyTime.comp getS))
          fun ⟨⟨_, sid, x₀⟩, s⟩ => isPPTOn_fixedDyadic encCall (encProd encBits encBits) _
            ((OracleComp.queriesSatisfy_map_iff _ _).mpr
              (queriesSatisfy_read_dyadic hdyad sid x₀ s))).isOraclePPTOn.congr
          fun ⟨p, ⟨_, w⟩, sw⟩ _ _ _ => congrArg (fun m => ProbOracleComp.runWith _ m _)
            ((ProbOracleComp.sample_map (Prod.map encVal codec.enc) _).trans
              (congrArg (Prod.map encVal codec.enc <$> ·)
                (ProbOracleComp.lowerWith_sample WordInterface.empty p.replyBound _).symm))
      · refine ((((ComputableInPolyTime.fst _ _).encoding_comp).prod
          ((ComputableInPolyTime.snd _ _).encoding_comp)).comp
            ((computable_progRO_program n (encC := callerEnc n encSid) (encX := encX)
              (encVal := encVal)).comp
              (((ComputableInPolyTime.fst _ _).comp (dPairs.computableInPolyTime.comp getW)).prod
                (((ComputableInPolyTime.snd _ _).comp (dPairs.computableInPolyTime.comp getW)).prod
                  (decS.computableInPolyTime.comp getS))))).isPPTOn.isOraclePPTOn.congr
          fun ⟨p, ⟨_, w⟩, sw⟩ _ _ _ => congrArg (fun m => ProbOracleComp.runWith _ m _)
            ((ProbOracleComp.sample_pure _).trans ((map_pure _ _).symm.trans
              (congrArg (Prod.map encBool codec.enc <$> ·)
                (ProbOracleComp.lowerWith_pure WordInterface.empty p.replyBound _).symm)))
    normalize := WordCodec.computable_normalize_ofDecoder decS
    growth := fun _ _ => Nat.card (State (X := X) Sid (fun _ => Val))
    growth_poly := PolyBounded.const _
    preserve := fun _ _ _ res hr => by
      obtain ⟨v, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
      exact (@length_encFinite_lt (State (X := X) Sid (fun _ => Val)) _ v.2).le.trans
        (Nat.le_add_left _ _) }⟩

section GlobalProtocols

variable {n : ℕ} {Sid X Val : Type}
variable {encSid : Sid ↪ List Bool} {encX : X ↪ List Bool} {encVal : Val ↪ List Bool}
variable (t : Sid) (D : Set (Position Sid n))
variable (decSid : Decoder encSid) (decX : Decoder encX) (decVal : Decoder encVal)
variable (party : WordPort (Fin n × X) (Option Val)) (back : WordPort Unit Unit)

private theorem progRO_globalProto_isPPT [Finite X] [Finite Val]
    (π : GlobalProtocol n X Val Unit Unit (Inside D (Reply Sid (fun _ : X => Val))))
    (hconst : ∀ κ C, π κ C = π 0 ∅)
    (hfin : ∀ C, Finite (bindTarget (B := Stamped (Position Sid n) (Reply Sid (fun _ : X => Val)))
      (inside D) π 0 C).State)
    (hinit : ∀ C, OracleComp.QueriesSatisfy IsDyadicDraw
      (bindTarget (B := Stamped (Position Sid n) (Reply Sid (fun _ : X => Val)))
        (inside D) π 0 C).init)
    (hstep : ∀ C q s, AreDyadicDraws
      (((bindTarget (B := Stamped (Position Sid n) (Reply Sid (fun _ : X => Val)))
        (inside D) π 0 C).handle q).run s)) :
    (bindTarget (B := Stamped (Position Sid n) (Reply Sid (fun _ : X => Val)))
      (inside D) π).IsPPT party back (progROGlobalInterface n decSid decX decVal) := by
  let _ : ∀ q : Caller (Position Sid n) × Request Sid (fun _ : X => Val),
      Finite (Stamped (Position Sid n) (Reply Sid (fun _ : X => Val)) q) := fun
    | (_, .read _ _) => inferInstanceAs (Finite Val)
    | (_, .program _) => inferInstanceAs (Finite Bool)
  have hEq : bindTarget (B := Stamped (Position Sid n) (Reply Sid (fun _ : X => Val)))
      (inside D) π = fun _ C => bindTarget (inside D) π 0 C :=
    funext fun κ => funext fun C => congrArg
      (fun m : Machine (Inside D (Reply Sid (fun _ : X => Val))) _ =>
        ({ State := m.State, init := m.init
           handle := fun q s => ProbOracleComp.simulate
             (fun x => ProbOracleComp.query (inside D x)) ((m.handle q).run s) } :
          Machine (Stamped (Position Sid n) (Reply Sid (fun _ : X => Val))) _))
      ((hconst κ C).trans (hconst 0 C).symm)
  rw [hEq]
  obtain ⟨cert, _, _⟩ := PPTCertificate.exists_of_fixedFinite (n := n)
    (fun C => bindTarget (B := Stamped (Position Sid n) (Reply Sid (fun _ : X => Val)))
      (inside D) π 0 C) (progROGlobalInterface n decSid decX decVal)
    (WordInterface.protocol party back) hinit hstep
  exact ⟨cert⟩

/-- Global reply bound for `bindTarget (inside D) (progROReaderProto X Val t D ht_party)`. -/
theorem progROReaderProto_isReplyBounded [Finite Val]
    (ht_party : ∀ i : Fin n, (⟨t, some i⟩ : Position Sid n) ∈ D) :
    Machine.IsReplyBounded
      (bindTarget (B := Stamped (Position Sid n) (Reply Sid (fun _ : X => Val)))
        (inside D) (progROReaderProto X Val t D ht_party))
      (progROGlobalInterface n decSid decX decVal) (WordInterface.protocol party back) :=
  Machine.isReplyBounded_protocol_of_finite _ _ party back

/-- Global reply bound for `bindTarget (inside D) (progROReinstallProto ...)`. -/
theorem progROReinstallProto_isReplyBounded [Finite Val]
    (ht_ctrl : (⟨t, none⟩ : Position Sid n) ∈ D)
    (ht_party : ∀ i : Fin n, (⟨t, some i⟩ : Position Sid n) ∈ D) :
    Machine.IsReplyBounded
      (bindTarget (B := Stamped (Position Sid n) (Reply Sid (fun _ : X => Val)))
        (inside D) (progROReinstallProto X Val t D ht_ctrl ht_party))
      (progROGlobalInterface n decSid decX decVal) (WordInterface.protocol party back) :=
  Machine.isReplyBounded_protocol_of_finite _ _ party back

/-- Fixed-instance (`#5285`) uniform strict-PPT certificate for `progROReaderProto`. -/
theorem progROReaderProto_isPPT_of_fixedFinite [Finite X] [Finite Val]
    (ht_party : ∀ i : Fin n, (⟨t, some i⟩ : Position Sid n) ∈ D) :
    (bindTarget (B := Stamped (Position Sid n) (Reply Sid (fun _ : X => Val)))
      (inside D) (progROReaderProto X Val t D ht_party)).IsPPT
      party back (progROGlobalInterface n decSid decX decVal) :=
  progRO_globalProto_isPPT D decSid decX decVal party back (progROReaderProto X Val t D ht_party)
    (fun _ _ => rfl) (fun _ => inferInstanceAs (Finite Unit)) (fun _ => .pure _) fun _ q _ => by
      rcases q with ⟨_, _⟩ | ⟨⟩
      · simp only [bindTarget, progROReaderProto, StateT.run]
        exact OracleComp.QueriesSatisfy.bind (.query trivial) fun _ => .pure _
      · exact .pure _

/-- Fixed-instance (`#5285`) uniform strict-PPT certificate for `progROReinstallProto`. -/
theorem progROReinstallProto_isPPT_of_fixedFinite [Finite X] [Finite Val]
    (ht_ctrl : (⟨t, none⟩ : Position Sid n) ∈ D)
    (ht_party : ∀ i : Fin n, (⟨t, some i⟩ : Position Sid n) ∈ D) :
    (bindTarget (B := Stamped (Position Sid n) (Reply Sid (fun _ : X => Val)))
      (inside D) (progROReinstallProto X Val t D ht_ctrl ht_party)).IsPPT
      party back (progROGlobalInterface n decSid decX decVal) :=
  progRO_globalProto_isPPT D decSid decX decVal party back
    (progROReinstallProto X Val t D ht_ctrl ht_party) (fun _ _ => rfl)
    (fun _ => inferInstanceAs (Finite Unit)) (fun _ => .pure _) fun _ q _ => by
      rcases q with ⟨_, _⟩ | ⟨⟩
      · simp only [bindTarget, progROReinstallProto, StateT.run]
        exact OracleComp.QueriesSatisfy.bind (.query trivial) fun _ =>
          OracleComp.QueriesSatisfy.bind (.query trivial) fun _ => .pure _
      · exact .pure _

section GlobalExecPPT

variable {AdvQ AdvR : Type} [Finite Sid] [DecidableEq Sid] [Finite X] [DecidableEq X]
  [Fintype Val] [Nonempty Val] (adv : WordPort AdvQ AdvR)
  {A : GlobalExecAdversary n X Val Unit Unit AdvQ AdvR
    (Stamped (Position Sid n) (Reply Sid (fun _ : X => Val)))}
  {Z : GlobalEnvironment n X Val AdvQ AdvR
    (Stamped (Position Sid n) (Reply Sid (fun _ : X => Val)))}

/-- Closed untruncated `GlobalExec` `IsPPT encBool` law for `progROReaderProto` (`#6043`). -/
theorem isPPT_globalExec_progROReader_of_fixedFinite (hdyad : ∃ k, Fintype.card Val = 2 ^ k)
    (ht_party : ∀ i : Fin n, (⟨t, some i⟩ : Position Sid n) ∈ D)
    (hA : A.IsPPT (WordPort.sum party back) adv (progROGlobalInterface n decSid decX decVal))
    (hAR : Machine.IsReplyBounded A
      ((WordInterface.net (WordPort.sum party back)).sum
        (progROGlobalInterface n decSid decX decVal)) (WordInterface.net adv))
    (hZ : Z.IsPPT party adv (progROGlobalInterface n decSid decX decVal)) (C : Finset (Fin n)) :
    IsPPT encBool fun κ z => GlobalExec (resource n Sid (fun _ => Val))
      (bindTarget (inside D) (progROReaderProto X Val t D ht_party)) A C Z κ z :=
  isPPT_globalExec (WordPort.computable_partyIndex_of_finite party)
    (progROResource_isPPT_of_fixedFinite n hdyad decSid decX decVal)
    (progROResource_isReplyBounded n decSid decX decVal)
    (progROReaderProto_isPPT_of_fixedFinite t D decSid decX decVal party back ht_party)
    (progROReaderProto_isReplyBounded t D decSid decX decVal party back ht_party) hA hAR hZ C

/-- Closed untruncated `GlobalExec` `IsPPT encBool` law for `progROReinstallProto` (`#6043`). -/
theorem isPPT_globalExec_progROReinstall_of_fixedFinite (hdyad : ∃ k, Fintype.card Val = 2 ^ k)
    (ht_ctrl : (⟨t, none⟩ : Position Sid n) ∈ D)
    (ht_party : ∀ i : Fin n, (⟨t, some i⟩ : Position Sid n) ∈ D)
    (hA : A.IsPPT (WordPort.sum party back) adv (progROGlobalInterface n decSid decX decVal))
    (hAR : Machine.IsReplyBounded A
      ((WordInterface.net (WordPort.sum party back)).sum
        (progROGlobalInterface n decSid decX decVal)) (WordInterface.net adv))
    (hZ : Z.IsPPT party adv (progROGlobalInterface n decSid decX decVal)) (C : Finset (Fin n)) :
    IsPPT encBool fun κ z => GlobalExec (resource n Sid (fun _ => Val))
      (bindTarget (inside D) (progROReinstallProto X Val t D ht_ctrl ht_party)) A C Z κ z :=
  isPPT_globalExec (WordPort.computable_partyIndex_of_finite party)
    (progROResource_isPPT_of_fixedFinite n hdyad decSid decX decVal)
    (progROResource_isReplyBounded n decSid decX decVal)
    (progROReinstallProto_isPPT_of_fixedFinite t D decSid decX decVal party back ht_ctrl ht_party)
    (progROReinstallProto_isReplyBounded t D decSid decX decVal party back ht_ctrl ht_party)
    hA hAR hZ C

end GlobalExecPPT

end GlobalProtocols

end GlobalSetupPPT

/-! ### 6. Echo-Doubling `#10521` and Sharp `< 1` Drift `Profile.execCut` Separations -/

section Separations

/-- Stateless strict-PPT control-doubling adversary over `progROBitsPort`. -/
@[expose] def progRODoublingAdv (X Val : Type) :
    ExecAdversary 1 X Val Unit Unit (List Bool) (List Bool) :=
  fun _ _ => ⟨PUnit, pure PUnit.unit, fun w _ => pure (w ++ w, PUnit.unit)⟩

/-- `κ + 1`-round adaptive feedback environment over `progROBitsPort` outputting `true`. -/
@[expose] def progROFeedbackEnv (X Val : Type) : Environment 1 X Val (List Bool) (List Bool) :=
  fun κ _ => (fun _ => true) <$>
    OracleComp.iterate (κ + 1) (fun w => queryAdv (n := 1) (In := X) (Out := Val) w) [true]

private theorem stateless_adv_isPPT {X Val AdvQ AdvR : Type}
    (party : WordPort (Fin 1 × X) (Option Val)) (back : WordPort Unit Unit)
    (control : WordPort AdvQ AdvR) (f : AdvQ → AdvR)
    (hf : ComputableInPolyTime (fun ⟨_, ⟨_, w⟩, _⟩ =>
        (control.reply (f (control.queryDecoder.decode w)), ([] : List Bool)))
      (encHandlerCall (encPPTParam 1) (encFinite Unit) encBits) (encProd encBits encBits)) :
    Adversary.IsPPT
      (fun _ _ => ⟨PUnit, pure PUnit.unit, fun q _ => pure (f q, .unit)⟩ :
        ExecAdversary 1 X Val Unit Unit AdvQ AdvR) (WordPort.sum party back) control :=
  ⟨{ codec := fun _ _ => punitWordCodec
     init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn.congr fun _ => by
       simp only [punitWordCodec, map_pure]
       rfl
     handle := hf.isPPTOn.isOraclePPTOn.congr fun _ _ _ _ => by
       rw [ProbOracleComp.sample_pure]
       refine congrArg (fun m => ProbOracleComp.runWith _ m _) ?_
       dsimp only [wordHandle, punitWordCodec, StateT.run]
       rw [ProbOracleComp.lowerWith_pure, map_pure]
       rfl
     normalize := by realize_ppt [punitWordCodec]
     growth := fun _ _ => 0
     growth_poly := PolyBounded.const 0
     preserve := fun _ _ _ res hmem => by
       dsimp only [wordHandle, StateT.run] at hmem
       rw [ProbOracleComp.lowerWith_pure, map_pure] at hmem
       obtain rfl := Set.mem_singleton_iff.mp hmem
       exact Nat.zero_le _ }⟩

/-- `progRODoublingAdv X Val` is uniform strict PPT over any routed network port and
`progROBitsPort`. -/
theorem progRODoublingAdv_isPPT (X Val : Type) (party : WordPort (Fin 1 × X) (Option Val))
    (back : WordPort Unit Unit) :
    (progRODoublingAdv X Val).IsPPT (WordPort.sum party back) progROBitsPort :=
  stateless_adv_isPPT party back progROBitsPort (fun w => w ++ w)
    ((by realize_ppt : ComputableInPolyTime (fun w : List Bool => (w ++ w, ([] : List Bool)))
        encBits (encProd encBits encBits)).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp (.snd _ _))))

/-- `progROFeedbackEnv X Val` is uniform strict oracle PPT over `party` and `progROBitsPort`. -/
theorem progROFeedbackEnv_isPPT (X Val : Type) (party : WordPort (Fin 1 × X) (Option Val)) :
    (progROFeedbackEnv X Val).IsPPT party progROBitsPort := by
  let iE := WordInterface.exec party progROBitsPort
  have hStep : IsOraclePPTOn (Operation := iE.Channel) (encProd encEnvParam encBits) encBits
      (fun pair : EnvParam × List Bool =>
        List.take pair.1.replyBound <$> ProbOracleComp.query
          (spec := fun _ : iE.Channel × List Bool => List Bool)
          (iE.channel (.inr pair.2), iE.request (.inr pair.2))) :=
    IsOraclePPTOn.query_take_with (opEncoding := encFinite iE.Channel)
      (.const (iE.channel (.inr [])))
      ((ComputableInPolyTime.snd encEnvParam encBits).of_enc_eq fun ⟨_, w⟩ => by
        simp only [iE, WordInterface.sum, WordInterface.net, progROBitsPort, WordPort.ofDecoder,
          Decoder.bits, Sum.elim_inr, encBits_apply]) (by realize_ppt)
  have hSize : PolyBounded (fun e : EnvParam => (encEnvParam e).length)
      (fun e => 1 + e.replyBound) :=
    ((PolyBounded.const 1).add PolyBounded.self).mono fun e => by
      have : e.replyBound ≤ (encEnvParam e).length := by enc_len [encEnvParam_apply]
      omega
  have hIter : IsOraclePPTOn (Operation := iE.Channel) encEnvParam encBits
      (fun e : EnvParam => OracleComp.iterate (e.secParam + 1)
        (fun w : List Bool => List.take e.replyBound <$> ProbOracleComp.query
          (spec := fun _ : iE.Channel × List Bool => List Bool)
          (iE.channel (.inr w), iE.request (.inr w))) [true]) :=
    (IsOraclePPTOn.iterateWith_spec (initial := fun _ : EnvParam => [true])
      (count := fun e : EnvParam => e.secParam + 1) (by realize_ppt) (.const [true]) hStep
      (fun e _ w => w.length ≤ 1 + e.replyBound)
      (fun _ => by simp only [List.length_singleton, Nat.le_add_right])
      (fun _ _ _ _ _ _ hmem => by
        obtain ⟨_, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hmem
        exact (List.length_take_le _ _).trans (Nat.le_add_left _ _))
      (size := fun e => 1 + e.replyBound) hSize
      (fun _ _ _ _ h => by simpa only [encBits_apply] using h)).1
  refine (hIter.map (.const true)).congr fun e _ _ _ => ?_
  have hlo : ∀ k w, ProbOracleComp.lowerWith iE e.replyBound
      (OracleComp.iterate k (fun u => queryAdv (n := 1) (In := X) (Out := Val) u) w) =
      OracleComp.iterate k (fun u => List.take e.replyBound <$> ProbOracleComp.query
        (spec := fun _ : iE.Channel × List Bool => List Bool)
        (iE.channel (.inr u), iE.request (.inr u))) w := fun k => by
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro w
      rw [OracleComp.iterate_succ, OracleComp.iterate_succ, ProbOracleComp.lowerWith_bind, ih]
      rfl
  change ProbOracleComp.runWith _ _ _ =
    ProbOracleComp.runWith _ (ProbOracleComp.lowerWith iE e.replyBound _) _
  simp only [progROFeedbackEnv, ProbOracleComp.lowerWith_map, hlo]

private theorem progRO_repliesFitOn_of_map {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {iI : WordInterface I} {iE : WordInterface E} {m : Machine I E}
    {limit L : ℕ} {State : Type} {oracle : iI.Channel × List Bool → StateT State PMF (List Bool)}
    {α β : Type} (f : α → β) {p : ProbOracleComp E α} {s0 : m.State} {s : State}
    (h : RepliesFitOn m iI iE limit L oracle (f <$> p) s0 s) :
    RepliesFitOn m iI iE limit L oracle p s0 s := by
  induction p using OracleComp.induction generalizing s0 s with
  | pure _ => exact .pure _ _ _
  | query_bind q _ ih =>
    rcases q with _ | _
    · cases h with | coin next => exact .coin fun a => ih a (next a)
    · cases h with
      | query fits next => exact .query fits fun ⟨⟨a, _⟩, _⟩ hx => ih a (next _ hx)

private theorem progRO_two_pow_mul_le_of_repliesFitOn {X Val : Type} {ιI : Type} {I : ιI → Type}
    {iI : WordInterface I} {party : WordPort (Fin 1 × X) (Option Val)}
    {m : Machine I (execSpec 1 X Val (List Bool) (List Bool))} {L : ℕ} {State : Type}
    (oracle : iI.Channel × List Bool → StateT State PMF (List Bool))
    (hm : ∀ (w : List Bool) (s0 : m.State) (s : State),
      ProbOracleComp.runWith oracle (ProbOracleComp.lowerWith iI 0
        ((m.handle (.inr w)).run s0)) s = PMF.pure ((w ++ w, s0), s))
    (k : ℕ) (w : List Bool) (s0 : m.State) (s : State)
    (hfit : RepliesFitOn m iI (WordInterface.exec party progROBitsPort) 0 L oracle
      (OracleComp.iterate (k + 1) (fun u => queryAdv (n := 1) (In := X) (Out := Val) u) w)
      s0 s) :
    w.length * 2 ^ (k + 1) ≤ L := by
  induction k generalizing w s0 s with
  | zero =>
    rw [OracleComp.iterate_succ_bind] at hfit
    cases hfit with
    | query fits _ =>
      have hlen := fits _ ((hm w s0 s).symm ▸ (PMF.mem_support_pure_iff _ _).mpr rfl)
      simp only [WordInterface.exec, WordInterface.sum, WordInterface.net, progROBitsPort,
        WordPort.ofDecoder, Decoder.bits, encBits_apply, List.length_append] at hlen
      omega
  | succ k ih =>
    rw [OracleComp.iterate_succ_bind] at hfit
    cases hfit with
    | query _ next =>
      have hsub := ih (w ++ w) s0 s (by
        simpa only [PFunctor.FreeM.bind_eq_bind, pure_bind] using
          next _ ((hm w s0 s).symm ▸ (PMF.mem_support_pure_iff _ _).mpr rfl))
      rw [List.length_append] at hsub
      calc w.length * 2 ^ (k + 2) = (w.length + w.length) * 2 ^ (k + 1) := by ring
        _ ≤ L := hsub

/-- `progRODoublingAdv X Val` paired with `progROFeedbackEnv X Val` fails `AdversaryCap` across
every static corruption set `C : Finset (Fin 1)` (`#10521`). -/
theorem not_adversaryCap_progRODoubling (X Val : Type)
    (party : WordPort (Fin 1 × X) (Option Val)) (back : WordPort Unit Unit) (C : Finset (Fin 1)) :
    ¬ Computational.AdversaryCap party (WordPort.sum party back) progROBitsPort
      (progRODoublingAdv X Val) C (progROFeedbackEnv X Val) := by
  rintro ⟨cap, hcap, hfit⟩
  obtain ⟨c₀, d₀, hbound⟩ := hcap.polyBounded.exists_le
  have hpow : ∀ κ : ℕ, 2 ^ (κ + 1) ≤ c₀ * (2 * κ + 12) ^ d₀ := fun κ => by
    have hf := hfit ⟨κ, 0, []⟩ Unit (fun _ => StateT.lift (PMF.pure [])) () PUnit.unit (by
      simp only [liftAdversary, Machine.liftRight, progRODoublingAdv, ProbComp.eval_pure,
        PMF.support_pure]
      exact Set.mem_singleton PUnit.unit)
    have hmul : 2 ^ (κ + 1) ≤ cap ⟨κ, 0, []⟩ := by
      simpa only [List.length_singleton, one_mul] using
        progRO_two_pow_mul_le_of_repliesFitOn (party := party)
          (m := liftAdversary (progRODoublingAdv X Val κ C))
          (fun _ => StateT.lift (PMF.pure []))
          (fun u s0 s => by
            change ProbOracleComp.runWith _
              (ProbOracleComp.lowerWith _ 0 (pure (u ++ u, s0))) s = _
            simp only [ProbOracleComp.lowerWith_pure, ProbOracleComp.runWith_pure])
          κ [true] PUnit.unit () (progRO_repliesFitOn_of_map (fun _ => true) hf)
    have henc : (encEnvParam ⟨κ, 0, []⟩).length + 1 ≤ 2 * κ + 12 := by enc_len [encEnvParam_apply]
    exact hmul.trans
      ((hbound ⟨κ, 0, []⟩).trans (Nat.mul_le_mul_left c₀ (Nat.pow_le_pow_left henc d₀)))
  obtain ⟨n, hn⟩ := (Cslib.ForMathlib.eventually_mul_add_one_pow_lt_pow
    ((c₀ : ℝ) * 12 ^ d₀) d₀ (by norm_num : (1 : ℝ) < 2)).exists
  have hleR : ((2 : ℝ) ^ (n + 1)) ≤ (c₀ : ℝ) * ((2 * (n : ℝ) + 12) ^ d₀) := by
    exact_mod_cast hpow n
  have h2 : (2 * (n : ℝ) + 12) ^ d₀ ≤ (12 : ℝ) ^ d₀ * ((n : ℝ) + 1) ^ d₀ := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) d₀
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n, pow_succ (2 : ℝ) n]

/-- `#10521` echo-doubling separation: uncapped `Profile.all` admits `(progRODoublingAdv,
progROFeedbackEnv)` (and `ProtocolCap` holds unconditionally), whereas `progROExecCutSource` and
`progROExecCutTarget` reject it across all `C : Finset (Fin 1)`. -/
theorem progRO_echoDoubling_separation (X Val : Type) [DecidableEq X] [Fintype Val] [Nonempty Val]
    (party : WordPort (Fin 1 × X) (Option Val)) (back : WordPort Unit Unit) (C : Finset (Fin 1)) :
    (Computational.Profile.all (n := 1) (I := X) (O := Val) (Q := List Bool) (R := List Bool)
        (WordPort.sum party back)).Eligible progROBitsPort (progRODoublingAdv X Val) ∧
      (Computational.Profile.all (n := 1) (I := X) (O := Val) (Q := List Bool) (R := List Bool)
        (WordPort.sum party back)).Tests party progROBitsPort (progRODoublingAdv X Val) C
        (progROFeedbackEnv X Val) ∧
      Computational.ProtocolCap party back (localProgROProto X Val)
        (progRODoublingAdv X Val) C (progROFeedbackEnv X Val) ∧
      Computational.ProtocolCap party back (indepTypedROFunc X Val).toProtocol
        (progRODoublingAdv X Val) C (progROFeedbackEnv X Val) ∧
      ¬ (progROExecCutSource X Val party back progROBitsPort).Tests party progROBitsPort
        (progRODoublingAdv X Val) C (progROFeedbackEnv X Val) ∧
      ¬ (progROExecCutTarget X Val party back progROBitsPort).Tests party progROBitsPort
        (progRODoublingAdv X Val) C (progROFeedbackEnv X Val) :=
  ⟨⟨progRODoublingAdv_isPPT X Val party back, trivial⟩,
    ⟨progROFeedbackEnv_isPPT X Val party, trivial⟩,
    protocolCap_localProgROProto X Val party back _ C _,
    protocolCap_indepTypedROFunc X Val party back _ C _,
    fun ⟨_, hAdv, _⟩ => not_adversaryCap_progRODoubling X Val party back C hAdv,
    fun ⟨_, hAdv, _⟩ => not_adversaryCap_progRODoubling X Val party back C hAdv⟩

/-! #### Sharp `< 1` programming-drift `Profile.execCut` bound and refutations -/

/-- `localProgRODriftCheckEnv X Val x₀` is uniform strict oracle PPT over arbitrary `X`, finite
`Val`, and arbitrary `(party, control)` (dyadic-free). -/
theorem localProgRODriftCheckEnv_isPPT (X Val : Type) [Finite Val] [DecidableEq Val]
    {AdvQ AdvR : Type} (x₀ : X) (party : WordPort (Fin 1 × X) (Option Val))
    (control : WordPort AdvQ AdvR) :
    (localProgRODriftCheckEnv X Val (AdvQ := AdvQ) (AdvR := AdvR) x₀).IsPPT party control := by
  let iE := WordInterface.exec party control
  have hpost : ComputableInPolyTime
      (fun ⟨⟨_, w₁⟩, w₂⟩ => decide (party.replyDecoder.decode w₁ = party.replyDecoder.decode w₂))
      (encProd (encProd encEnvParam encBits) encBits) encBool :=
    (ComputableInPolyTime.of_finite fun r : Option Val × Option Val => decide (r.1 = r.2)).comp
      ((party.replyDecoder.computableInPolyTime.comp
          ((ComputableInPolyTime.snd _ _).comp (.fst _ _))).prod
        (party.replyDecoder.computableInPolyTime.comp (.snd _ _)))
  have hlim₂ : ComputableInPolyTime (fun p : EnvParam × List Bool => p.1.replyBound)
      (encProd encEnvParam encBits) encUnary := by realize_ppt
  have hinner := iE.isOraclePPTOn_lowerWith_queryBind
    (q := fun _ : EnvParam × List Bool => (.inl ((0 : Fin 1), x₀) : (Fin 1 × X) ⊕ AdvQ))
    (k := fun p w₂ => pure (decide (party.replyDecoder.decode p.2 = party.replyDecoder.decode w₂)))
    (.const _) (.const _) hlim₂
    (iE.isOraclePPTOn_lowerWith_pure (lim := fun ⟨⟨e, _⟩, _⟩ => e.replyBound) hpost)
  refine (iE.isOraclePPTOn_lowerWith_queryBind
    (q := fun _ : EnvParam => (.inl ((0 : Fin 1), x₀) : (Fin 1 × X) ⊕ AdvQ))
    (k := fun _ w₁ => ProbOracleComp.query (.inl ((0 : Fin 1), x₀)) >>= fun r₂ =>
      pure (decide (party.replyDecoder.decode w₁ = party.replyDecoder.decode (party.reply r₂))))
    (.const _) (.const _) (by realize_ppt)
    (hinner.congr fun _ _ _ _ => rfl)).congr fun _ _ _ _ => ?_
  refine congrArg (fun m => ProbOracleComp.runWith _ (ProbOracleComp.lowerWith iE _ m) _) ?_
  dsimp only [localProgRODriftCheckEnv]
  congr 1
  funext r₁
  congr 1
  funext r₂
  change pure (decide (party.replyDecoder.decode (party.reply r₁) =
    party.replyDecoder.decode (party.reply r₂))) = _
  rw [party.replyDecoder.decode_enc, party.replyDecoder.decode_enc]

/-- `localProgRODriftCheckEnv X Val x₀` satisfies `HasPolyRequestCost` unconditionally. -/
theorem localProgRODriftCheckEnv_hasPolyRequestCost (X Val : Type) [DecidableEq Val]
    {AdvQ AdvR : Type} (x₀ : X) (party : WordPort (Fin 1 × X) (Option Val))
    (control : WordPort AdvQ AdvR) :
    HasPolyRequestCost party control
      (localProgRODriftCheckEnv X Val (AdvQ := AdvQ) (AdvR := AdvR) x₀) :=
  ⟨fun _ => 2 * (WordInterface.exec party control).requestCost (.inr (.inl ((0 : Fin 1), x₀))),
    .const _, fun _ _ => ((OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by
          dsimp only
          omega)⟩

private def constReplyAdv {X Val AdvQ AdvR : Type} (control : WordPort AdvQ AdvR) :
    ExecAdversary 1 X Val Unit Unit AdvQ AdvR :=
  fun _ _ => ⟨PUnit, pure PUnit.unit, fun _ _ => pure (control.replyDecoder.decode [], .unit)⟩

private theorem constReplyAdv_isPPT {X Val AdvQ AdvR : Type}
    (party : WordPort (Fin 1 × X) (Option Val)) (back : WordPort Unit Unit)
    (control : WordPort AdvQ AdvR) :
    (constReplyAdv (X := X) (Val := Val) control).IsPPT (WordPort.sum party back) control :=
  stateless_adv_isPPT party back control (fun _ => control.replyDecoder.decode []) (.const _)

section DriftExecCut

variable (X Val : Type) [DecidableEq X] [Fintype Val] [Nonempty Val] [DecidableEq Val]
  (x₀ : X) (v₀ v₁ : Val) {AdvQ AdvR : Type}
  (party : WordPort (Fin 1 × X) (Option Val)) (back : WordPort Unit Unit)
  (control : WordPort AdvQ AdvR)

/-- Concrete `RuntimeBudget` `Profile.execCut` emulation between `localProgROProto X Val` and
`localProgRODriftProto X Val x₀ v₀ v₁` with sharp error `(Fintype.card Val : ℝ≥0)⁻¹`. -/
theorem localProgRO_drift_execCut_concreteEmulates (minCap : ℕ → ℕ) :
    Computational.ConcreteEmulates
      (progROExecCutRuntimeSource X Val party back control minCap)
      (progRODriftExecCutRuntimeTarget X Val party back control x₀ v₀ v₁ minCap)
      (localProgROProto X Val) (localProgRODriftProto X Val x₀ v₀ v₁)
      (fun _ b => b) (fun _ _ => (Fintype.card Val : ℝ≥0)⁻¹) := fun A hA =>
  ⟨A, hA,
    fun _ _ C Z _ ⟨⟨hAdv, _⟩, hRt⟩ =>
      ⟨⟨hAdv, protocolCap_localProgRODriftProto X Val party back x₀ v₀ v₁ A C Z⟩, hRt⟩,
    fun κ _ C Z draw _ =>
      Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
        localProgROProto_drift_advantage_le X Val x₀ v₀ v₁ A C Z κ z⟩

/-- Sharp concrete `< 1` drift refutation in `Profile.execCut`: along a polynomial `RuntimeBudget`
schedule, no `ConcreteEmulates` into **any** target profile achieves error `< (card Val)⁻¹`. -/
theorem exists_budget_not_localProgRO_drift_concreteEmulates (hv : v₁ ≠ v₀)
    (minCap : ℕ → ℕ) (hcap : PolynomiallyBounded minCap) :
    ∃ budget : ℕ → Computational.RuntimeBudget,
      Computational.RuntimeBudget.IsPolynomial budget ∧
      ∀ {Res : Type*}
        (tgt : Computational.ConcreteProfile 1 X Val Unit Unit AdvQ AdvR Res)
        (Φ : ℕ → Computational.RuntimeBudget → Res)
        (ε : ℕ → Computational.RuntimeBudget → ℝ≥0) (κ : ℕ),
        ε κ (budget κ) < (Fintype.card Val : ℝ≥0)⁻¹ →
        ¬ Computational.ConcreteEmulates
            (progROExecCutRuntimeSource X Val party back control minCap) tgt
            (localProgROProto X Val) (localProgRODriftProto X Val x₀ v₀ v₁) Φ ε := by
  have hdraw : IsPPTOn encUnary encBits (fun _ => pure []) :=
    (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
  obtain ⟨budget, hpoly, hmin, hrt⟩ := Computational.exists_polyRuntimeSchedule
    (localProgRODriftCheckEnv_isPPT X Val x₀ party control) hdraw minCap hcap
  refine ⟨budget, hpoly, fun _ _ _ κ hlt hem => ?_⟩
  have hA₀ := constReplyAdv_isPPT (X := X) (Val := Val) party back control
  obtain ⟨S, w⟩ := hem (constReplyAdv control) ⟨hA₀, trivial⟩
  exact not_concreteWitness_localProgRO_drift_of_lt X Val x₀ v₀ v₁ hv (constReplyAdv control) S κ
    (budget κ)
    (show (progROExecCutRuntimeSource X Val party back control minCap).tester κ (budget κ)
        (constReplyAdv control) ∅ (localProgRODriftCheckEnv X Val x₀) (fun _ => pure []) from
      ⟨execCap_localProgROProto_of_cost X Val party back control hA₀ ∅
        (localProgRODriftCheckEnv_hasPolyRequestCost X Val x₀ party control), hmin κ, hrt κ⟩)
    hlt w

/-- Asymptotic programming-drift refutation in `Profile.execCut` into **any** target profile `tgt`
whenever `v₁ ≠ v₀` (dyadic-free and arbitrary `X`). -/
theorem not_localProgRO_drift_execCut_emulatesOn (hv : v₁ ≠ v₀)
    (tgt : Computational.Profile 1 X Val Unit Unit AdvQ AdvR) :
    ¬ Computational.EmulatesOn party control
        (progROExecCutSource X Val party back control) tgt
        (localProgROProto X Val) (localProgRODriftProto X Val x₀ v₀ v₁) := by
  intro hem
  have hA₀ := constReplyAdv_isPPT (X := X) (Val := Val) party back control
  obtain ⟨S, w⟩ := hem (constReplyAdv control) ⟨hA₀, trivial⟩
  have hneg := w.close ∅ (localProgRODriftCheckEnv X Val x₀)
    ⟨localProgRODriftCheckEnv_isPPT X Val x₀ party control,
      execCap_localProgROProto_of_cost X Val party back control hA₀ ∅
        (localProgRODriftCheckEnv_hasPolyRequestCost X Val x₀ party control)⟩
    (fun _ => pure []) (ComputableInPolyTime.const ([] : List Bool)).isPPTOn 0
  have hpos : (0 : ℝ≥0) < (Fintype.card Val : ℝ≥0)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  obtain ⟨κ, hκ⟩ := (hneg.eventually_lt_const hpos).exists
  have hadv := localProgROProto_drift_advantage_eq X Val x₀ v₀ v₁ hv (constReplyAdv control) S κ []
  dsimp only [advantage] at hadv
  simp only [pow_zero, one_mul, Computational.sampled, ProbComp.eval_pure, PMF.pure_bind,
    hadv] at hκ
  exact lt_irrefl _ hκ

/-- `localProgROProto X Val` does not satisfy `Computational.BoundedEmulation` against
`localProgRODriftProto X Val x₀ v₀ v₁` whenever `v₁ ≠ v₀` (dyadic-free and arbitrary `X`). -/
theorem not_localProgRO_drift_boundedEmulation (hv : v₁ ≠ v₀) :
    ¬ Computational.BoundedEmulation party control back back
        (localProgROProto X Val) (localProgRODriftProto X Val x₀ v₀ v₁) :=
  fun h => not_localProgRO_drift_execCut_emulatesOn X Val x₀ v₀ v₁ party back control hv _
    h.emulates

end DriftExecCut

end Separations

end Cslib.Crypto.Protocols.UC.ProgrammableRO
