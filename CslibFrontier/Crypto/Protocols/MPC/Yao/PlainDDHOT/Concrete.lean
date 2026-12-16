/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.WithKey.ControlConcrete
public import CslibFrontier.Crypto.Computational.ElGamal.KDFControl
public import CslibFrontier.Crypto.Game.TwoStageControl
public import CslibFrontier.Crypto.Primitives.Garbling.PointPermute
public import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.DrawnTransfer
public import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.Factor
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Computational.Encryption.StageControl
import CslibFrontier.Crypto.Primitives.Garbling.PointPermute.Efficient
import CslibFrontier.Crypto.Protocols.MPC.EmptyCoalitionConcrete
import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.Simulators
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete finite-control security, recovery, and separations for plain-model Yao over DDH OT

This module establishes finite-control concrete security (`ProtocolFamily.SemiHonestWithin`) for
the plain-model two-party protocol family `Yao.kdfDDHProbFamily` (Yao's garbled-circuit protocol
over `seqBatchOT`, `maskedOT`, and `F.ddhOTProbProtocol`) against static semi-honest corruptions
of `∅`, `{0}`, and `{1}`, together with non-vacuous `< 1` operating-regime lemmas,
concrete-to-asymptotic recovery to `ProtocolFamily.SemiHonestSecure`, and concrete separations
for weak primitives.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.Yao.PlainYaoEnvControlProfile`,
  `Cslib.Crypto.Protocols.MPC.Yao.polyControlBudgetToProfile`,
  `Cslib.Crypto.Protocols.MPC.Yao.plainYaoChooseProg`,
  `Cslib.Crypto.Protocols.MPC.Yao.WithinPlainYaoEnvControl`: finite-control resource profile,
  budget coercion, stage-1 program view, and admissibility predicate for two-stage plain-model Yao
  environments.
* `Cslib.Crypto.Protocols.MPC.Yao.kdfDDHProbGarblerSim`,
  `Cslib.Crypto.Protocols.MPC.Yao.kdfDDHProbEvaluatorSim`: concrete composed simulators for `{0}`
  and `{1}`.
* `Cslib.Crypto.Protocols.MPC.Yao.andGateCircuit`,
  `Cslib.Crypto.Protocols.MPC.Yao.andGateParams`, `Cslib.Crypto.Protocols.MPC.Yao.zeroKDF`,
  `Cslib.Crypto.Protocols.MPC.Yao.zeroKDFEnv`: concrete two-input AND witness, all-zero
  key-derivation function, and uniform-strict-PPT evaluator-corrupting distinguishing environment.

## Main results

* `Cslib.Crypto.Protocols.MPC.Yao.not_withinPlainYaoEnvControl_choose_zero_states`,
  `Cslib.Crypto.Protocols.MPC.Yao.not_withinPlainYaoEnvControl_guess_zero_states`,
  `Cslib.Crypto.Protocols.MPC.Yao.exists_withinPlainYaoEnvControl_of_isPPT`: zero-state
  finite-control impossibilities for both environment stages and finite-control extraction from
  `Environment.IsPPT`.
* `Cslib.Crypto.Protocols.MPC.Yao.isPPT_kdfDDHProbGarblerSim`,
  `Cslib.Crypto.Protocols.MPC.Yao.indistinguishableWithin_kdfDDHProbFamily_garbler`,
  `Cslib.Crypto.Protocols.MPC.Yao.kdfDDHProbFamily_semiHonestWithin_garbler`,
  `Cslib.Crypto.Protocols.MPC.Yao.kdfDDHProbFamily_semiHonestWithin_empty`,
  `Cslib.Crypto.Protocols.MPC.Yao.garbler_bound_lt_one`,
  `Cslib.Crypto.Protocols.MPC.Yao.kdfDDHProbFamily_semiHonestSecure_garbler_of_within`:
  unconditional statistical finite-resource security, `< 1` regime, and asymptotic recovery for
  corrupted garbler (`{0}`) and empty coalition (`∅`).
* `Cslib.Crypto.Protocols.MPC.Yao.exists_kdfDDHProbEnvToPrvSim_twoStageControl`,
  `Cslib.Crypto.Protocols.MPC.Yao.exists_roundEnvToKDF_withinKDFControl`,
  `Cslib.Crypto.Protocols.MPC.Yao.exists_roundEnvToDDH_withinDDHControl`: environment-independent
  control-profile lifts into `TwoStageControlWithin`, `WithinKDFControl`, and `WithinDDHControl`.
* `Cslib.Crypto.Protocols.MPC.Yao.kdfDDHProbFamily_semiHonestWithin_evaluator`,
  `Cslib.Crypto.Protocols.MPC.Yao.evaluator_bound_lt_one`,
  `Cslib.Crypto.Protocols.MPC.Yao.kdfDDHProbFamily_semiHonestSecure_evaluator_of_controlWithin`:
  concrete finite-control `{1}` security, hoisting fixed overhead maps
  `(mapPrv, mapKDF, mapDDH)` outside the simulator, side-information map, and primitive error
  bounds `(εPrv, εKDF, εDDH)`, with `< 1` operating regime and asymptotic recovery.
* `Cslib.Crypto.Protocols.MPC.Yao.isPPT_zeroKDFEnv`,
  `Cslib.Crypto.Protocols.MPC.Yao.realGame_zeroKDFEnv_eq_pure_true`,
  `Cslib.Crypto.Protocols.MPC.Yao.idealGame_zeroKDFEnv_eq_uniformBool`,
  `Cslib.Crypto.Protocols.MPC.Yao.not_semiHonestWithin_kdfDDHProbFamily_zeroKDF`,
  `Cslib.Crypto.Protocols.MPC.Yao.not_semiHonestWithin_kdfDDHProbFamily_zeroKDF_control`:
  concrete separation showing that replacing the KDF with `zeroKDF n F` breaks
  `ProtocolFamily.SemiHonestWithin` for every simulator with advantage `2⁻¹`.

## References

* [M. Bellare, V. T. Hoang, P. Rogaway, *Foundations of Garbled Circuits*][BellareHoangRogaway2012]
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023]
* [Y. Lindell, B. Pinkas, *A Proof of Security of Yao's Protocol for Two-Party
  Computation*][LindellPinkas2009]
-/

public section

namespace Cslib.Crypto.Protocols.MPC.Yao

open Cslib Cslib.Probability Cslib.ProbComp Cslib.Crypto Cslib.Crypto.Garbling
open _root_.Cslib.Crypto.Protocols.MPC _root_.Cslib.Crypto.Protocols.MPC.Composition
open Turing.MultiTapeTM ControlTime
open scoped NNReal

/-! ### Finite-control environment resource model -/

section ResourceModel

/-- Finite-control resource profile for a two-stage plain-model Yao environment `Z`: stage 1
(`Z.choose`) runs within `ControlProfile`, and stage 2 (`Z.guess`) runs within a length-indexed
polynomial `PolyControlBudget`. -/
structure PlainYaoEnvControlProfile where
  /-- Stage-1 (`choose`) finite-control profile. -/
  choose : ControlProfile
  /-- Stage-2 (`guess`) polynomial finite-control budget. -/
  guess : PolyControlBudget

/-- Convert a `PolyControlBudget` to a `ControlProfile`. -/
@[expose] def polyControlBudgetToProfile (b : PolyControlBudget) : ControlProfile where
  tapes := b.tapes
  states := b.states
  profile m := b.coeff * (m + 1) ^ b.degree

/-- Word representation of the stage-1 output of a plain-model Yao environment `Z`. -/
@[expose] noncomputable def plainYaoChooseProg {Fn : Type} {Gs : Scheme Fn}
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (c : ℕ → Params Gs)
    {I : Finset (Fin 2)} (Z : Environment (kdfDDHProbFamily Gs F H c) I) :
    ℕ × F.Desc → ProbComp (((i : Fin 2) → (kdfDDHProbEncoding Gs F H c).input.Rep i) × List Bool)
  | (n, d) =>
    (fun ch => ((fun i => (kdfDDHProbEncoding Gs F H c).input.rep n d i (ch.inputs i)), ch.state))
      <$> Z.choose n d

/-- Finite-control admissibility for a plain-model Yao environment `Z` at security parameter `n`
under `B : PlainYaoEnvControlProfile`. -/
@[expose] def WithinPlainYaoEnvControl {Fn : Type} {Gs : Scheme Fn}
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (c : ℕ → Params Gs)
    {I : Finset (Fin 2)} (n : ℕ) (B : PlainYaoEnvControlProfile)
    (Z : Environment (kdfDDHProbFamily Gs F H c) I) : Prop :=
  let E := kdfDDHProbEncoding Gs F H c
  WithinControlProfile (encProd encUnary E.desc) (encProd (encDPi E.input.enc) encBits) n
      B.choose (plainYaoChooseProg F H c Z) ∧
    WithinControlProfile (encGuessInput (I := I) E) encBool n (polyControlBudgetToProfile B.guess)
      (fun x => Z.guess x.secParam x.desc x.state (x.views, x.outputs))

/-- Zero stage-1 control states cannot satisfy `WithinPlainYaoEnvControl`. -/
theorem not_withinPlainYaoEnvControl_choose_zero_states {Fn : Type} {Gs : Scheme Fn}
    {F : PrimeOrderGroupFamily} {H : F.Desc × List Bool → List Bool} {c : ℕ → Params Gs}
    {I : Finset (Fin 2)} (n tapes : ℕ) (profile : ℕ → ℕ) (guess : PolyControlBudget)
    (Z : Environment (kdfDDHProbFamily Gs F H c) I) :
    ¬ WithinPlainYaoEnvControl F H c n ⟨⟨tapes, 0, profile⟩, guess⟩ Z := by
  rintro ⟨hc, _⟩
  exact not_computesInControlTimeOn_zero_states hc

/-- Zero stage-2 control states cannot satisfy `WithinPlainYaoEnvControl`. -/
theorem not_withinPlainYaoEnvControl_guess_zero_states {Fn : Type} {Gs : Scheme Fn}
    {F : PrimeOrderGroupFamily} {H : F.Desc × List Bool → List Bool} {c : ℕ → Params Gs}
    {I : Finset (Fin 2)} (n : ℕ) (choose : ControlProfile) (tapes coeff degree : ℕ)
    (Z : Environment (kdfDDHProbFamily Gs F H c) I) :
    ¬ WithinPlainYaoEnvControl F H c n ⟨choose, ⟨tapes, 0, coeff, degree⟩⟩ Z := by
  rintro ⟨_, hg⟩
  exact not_computesInControlTimeOn_zero_states hg

/-- Every uniform strict-PPT plain-model Yao environment admits a fixed
`PlainYaoEnvControlProfile` with polynomially bounded stage-1 step profile covering all security
parameters `n`. -/
theorem exists_withinPlainYaoEnvControl_of_isPPT {Fn : Type} {Gs : Scheme Fn}
    {F : PrimeOrderGroupFamily} {H : F.Desc × List Bool → List Bool} {c : ℕ → Params Gs}
    {I : Finset (Fin 2)} {Z : Environment (kdfDDHProbFamily Gs F H c) I}
    (hZ : Z.IsPPT (kdfDDHProbEncoding Gs F H c)) :
    ∃ B : PlainYaoEnvControlProfile, PolynomiallyBounded B.choose.profile ∧
      ∀ n, WithinPlainYaoEnvControl F H c n B Z := by
  obtain ⟨b₁, hb₁, hw₁⟩ := ControlTime.exists_withinControlProfile_of_isPPTOn hZ.choose
  obtain ⟨t₂, s₂, c₂, d₂, -, -, hc₂⟩ :=
    ControlTime.exists_computesInControlTimeOn_of_isPPTOn hZ.guess
  refine ⟨⟨b₁, ⟨t₂, s₂, 2 * c₂, d₂⟩⟩, hb₁, fun n => ⟨hw₁ n, ?_⟩⟩
  refine hc₂.mono le_rfl le_rfl fun x => ?_
  have hp : 1 ≤ (encGuessInput (I := I) (kdfDDHProbEncoding Gs F H c) x).length + 1 := by omega
  have hpow :
      1 ≤ ((encGuessInput (I := I) (kdfDDHProbEncoding Gs F H c) x).length + 1) ^ d₂ :=
    Nat.one_le_pow d₂ _ hp
  dsimp only [polyControlBudgetToProfile, ControlTime.gluePoly]
  nlinarith

end ResourceModel

/-! ### Unconditional concrete security against `{0}` and `∅` -/

section GarblerAndEmpty

/-- Fill missing party inputs with defaults and run `proto` against an executable oracle handler
`handler` as a fallback `CoalitionSimulator` for coalitions not targeted by a singleton simulator.
-/
private noncomputable def fallbackCoalitionSim {spec : MultiOracleSpec} {sc : Schedule 2 spec}
    {In Coins Out : Fin 2 → Type} (proto : Protocol 2 spec sc In Coins Out)
    (handler : (op : spec.Op) → ((s : Fin (spec.arity op)) → spec.Query op s) →
      ProbComp ((s : Fin (spec.arity op)) → spec.Answer op s))
    (defIn : (i : Fin 2) → In i) (J : Finset (Fin 2)) :
    CoalitionSimulator sc In Coins Out J :=
  fun xJ _ => do
    let x : (i : Fin 2) → In i := fun i => if h : i ∈ J then xJ ⟨i, h⟩ else defIn i
    let res ← OracleComp.interpret
      (fun | .inl u => OracleComp.query u | .inr ⟨op, q⟩ => handler op q) (proto.run x)
    return fun i => res.1 i.val

/-- Override a fallback `CoalitionSimulator` at coalition `K`. -/
private noncomputable def atCoalition {spec : MultiOracleSpec} {sc : Schedule 2 spec}
    {In Coins Out : Fin 2 → Type} (proto : Protocol 2 spec sc In Coins Out)
    (handler : (op : spec.Op) → ((s : Fin (spec.arity op)) → spec.Query op s) →
      ProbComp ((s : Fin (spec.arity op)) → spec.Answer op s))
    (defIn : (i : Fin 2) → In i) (K : Finset (Fin 2))
    (S : CoalitionSimulator sc In Coins Out K) (J : Finset (Fin 2)) :
    CoalitionSimulator sc In Coins Out J :=
  if h : J = K then h ▸ S else fallbackCoalitionSim proto handler defIn J

/-- Executable oracle handler for `batchOTSpec k M`. -/
private noncomputable def batchOTHandler (k : ℕ) (M : Type) :
    (op : (batchOTSpec k M).Op) →
      ((s : Fin ((batchOTSpec k M).arity op)) → (batchOTSpec k M).Query op s) →
      ProbComp ((s : Fin ((batchOTSpec k M).arity op)) → (batchOTSpec k M).Answer op s) :=
  fun _ q => pure (Fin.cases (motive := (batchOTSpec k M).Answer ()) () (fun _ t => q 0 t (q 1 t)))

/-- Executable oracle handler for `otSpec M`. -/
private noncomputable def otHandler (M : Type) :
    (op : (otSpec M).Op) → ((s : Fin ((otSpec M).arity op)) → (otSpec M).Query op s) →
      ProbComp ((s : Fin ((otSpec M).arity op)) → (otSpec M).Answer op s) :=
  fun _ q => pure (Fin.cases (motive := (otSpec M).Answer ()) () fun _ =>
    let b : Bool := q 1
    if b then (q 0).2 else (q 0).1)

/-- Concrete composed garbler simulator (`{0}`) for `Yao.kdfDDHProbFamily`. -/
noncomputable def kdfDDHProbGarblerSim {Fn : Type} (Gs : Scheme Fn)
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (c : ℕ → Params Gs) :
    SimulatorFamily (kdfDDHProbFamily Gs F H c) {0} :=
  kdfDDHProbSim F H c
    (fun n => atCoalition (protocol Gs n (c n)) (batchOTHandler (c n).evaluatorLen (List Bool))
      (Fin.cases (motive := Input (c n)) (fun _ => false) (fun _ _ => false)) {0}
      (garblerSim Gs n (c n)))
    (fun n d => atCoalition (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d))
      (otHandler (F.Carrier d)) (Fin.cases (motive := OTIn (List Bool)) ([], []) (fun _ => false))
      {0} (maskedOTSenderSim (F.kdfPadsProb n d)))
    (fun n d => atCoalition (F.ddhOTProbProtocol n d) (fun op => Empty.elim op)
      (Fin.cases (motive := OTIn (F.Carrier d)) (0, 0) (fun _ => false)) {0}
      (F.ddhOTSenderSimProb n d))
    {0}

/-- `kdfDDHProbGarblerSim` is uniform strict PPT under polynomial-time `c`, `Gs.inLen`, and
`Gs.coins`. -/
theorem isPPT_kdfDDHProbGarblerSim {Fn : Type} {Gs : Scheme Fn} {encFn : Fn ↪ List Bool}
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (c : ℕ → Params Gs)
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hinLen : ComputableInPolyTime Gs.inLen encFn encUnary)
    (hcoins : ComputableInPolyTime (fun (k, f) => Gs.coins k f)
      (encProd encUnary encFn) encUnary) :
    (kdfDDHProbGarblerSim Gs F H c).IsPPT (kdfDDHProbEncoding Gs F H c) :=
  isPPT_kdfDDHProbSim_garbler F H c _ _ _ hc hinLen hcoins
    (fun _ => by simp only [atCoalition, ↓reduceDIte])
    (fun _ _ => by simp only [atCoalition, ↓reduceDIte])
    (fun _ _ => by simp only [atCoalition, ↓reduceDIte])

/-- Unconditional statistical concrete security of `Yao.kdfDDHProbFamily` against static
semi-honest garbler corruption (`{0}`) over arbitrary `(Resource, Within)` whenever `0 < n`. -/
theorem indistinguishableWithin_kdfDDHProbFamily_garbler {Fn : Type} {Gs : Scheme Fn}
    (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (c : ℕ → Params Gs)
    {Resource : Type*} {Within : ℕ → Resource → Environment (kdfDDHProbFamily Gs F H c) {0} → Prop}
    (hproj : Gs.encode = projectiveEncode) (hcorrect : Gs.Correct)
    (hH : ∀ n, ∀ d ∈ (setup n).support, ∀ r : F.Carrier d, (H (d, F.encode d r)).length = msgLen n)
    (hlabel : ∀ n, Gs.HasTokenLength n (c n).fn (msgLen n)) :
    Game.IndistinguishableWithin
      ((kdfDDHProbFamily Gs F H c).realGame (fun _ _ => noOracleWorld) setup {0})
      ((kdfDDHProbFamily Gs F H c).idealGame (fun n _ => functionality Gs (c n)) setup {0}
        (kdfDDHProbGarblerSim Gs F H c))
      (fun n r Z => 0 < n ∧ Within n r Z)
      (fun n _ => (c n).evaluatorLen * (2 / 2 ^ n)) := by
  rintro n r Z ⟨hn, _⟩
  rw [Game.advantage_comm]
  exact advantage_idealGame_realGame_kdfDDHProbFamily_garbler_le hproj hcorrect F setup H msgLen c
    _ _ _ Z hn (by simp only [atCoalition, ↓reduceDIte])
    (fun _ => by simp only [atCoalition, ↓reduceDIte])
    (fun _ => by simp only [atCoalition, ↓reduceDIte]) (hH n) (hlabel n)

/-- Concrete `ProtocolFamily.SemiHonestWithin` against `{0}` for `Yao.kdfDDHProbFamily`. -/
theorem kdfDDHProbFamily_semiHonestWithin_garbler {Fn : Type} {Gs : Scheme Fn}
    {encFn : Fn ↪ List Bool} (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (c : ℕ → Params Gs)
    {Resource : Type*} (Within : ℕ → Resource → Environment (kdfDDHProbFamily Gs F H c) {0} → Prop)
    (hproj : Gs.encode = projectiveEncode) (hcorrect : Gs.Correct)
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hinLen : ComputableInPolyTime Gs.inLen encFn encUnary)
    (hcoins : ComputableInPolyTime (fun (k, f) => Gs.coins k f) (encProd encUnary encFn) encUnary)
    (hH : ∀ n, ∀ d ∈ (setup n).support, ∀ r : F.Carrier d, (H (d, F.encode d r)).length = msgLen n)
    (hlabel : ∀ n, Gs.HasTokenLength n (c n).fn (msgLen n)) :
    (kdfDDHProbFamily Gs F H c).SemiHonestWithin (fun _ _ => noOracleWorld)
      (fun n _ => functionality Gs (c n)) setup {0} (kdfDDHProbEncoding Gs F H c)
      (fun n r Z => 0 < n ∧ Within n r Z) (fun n _ => (c n).evaluatorLen * (2 / 2 ^ n)) :=
  ⟨kdfDDHProbGarblerSim Gs F H c,
    isPPT_kdfDDHProbGarblerSim F H c hc hinLen hcoins,
    indistinguishableWithin_kdfDDHProbFamily_garbler F setup H msgLen c hproj hcorrect hH hlabel⟩

/-- Concrete `ProtocolFamily.SemiHonestWithin` against `∅` for `Yao.kdfDDHProbFamily`, derived
via `ProtocolFamily.semiHonestWithin_empty_of_forgetViews` from `{0}` indistinguishability. -/
theorem kdfDDHProbFamily_semiHonestWithin_empty {Fn : Type} {Gs : Scheme Fn}
    (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (c : ℕ → Params Gs)
    {Resource : Type*} (Within : ℕ → Resource → Environment (kdfDDHProbFamily Gs F H c) ∅ → Prop)
    (hproj : Gs.encode = projectiveEncode) (hcorrect : Gs.Correct)
    (hH : ∀ n, ∀ d ∈ (setup n).support, ∀ r : F.Carrier d, (H (d, F.encode d r)).length = msgLen n)
    (hlabel : ∀ n, Gs.HasTokenLength n (c n).fn (msgLen n)) :
    (kdfDDHProbFamily Gs F H c).SemiHonestWithin (fun _ _ => noOracleWorld)
      (fun n _ => functionality Gs (c n)) setup ∅ (kdfDDHProbEncoding Gs F H c)
      (fun n r Z => 0 < n ∧ Within n r Z) (fun n _ => (c n).evaluatorLen * (2 / 2 ^ n)) :=
  ProtocolFamily.semiHonestWithin_empty_of_forgetViews (kdfDDHProbEncoding Gs F H c)
    (WithinI := fun n (_ : Resource) (_ : Environment (kdfDDHProbFamily Gs F H c) {0}) => 0 < n)
    (fun _ r => r) (fun _ _ _ ⟨hn, _⟩ => hn)
    ((indistinguishableWithin_kdfDDHProbFamily_garbler F setup H msgLen c
      (Within := fun _ (_ : Resource) (_ : Environment (kdfDDHProbFamily Gs F H c) {0}) => True)
      hproj hcorrect hH hlabel).of_within
      (fun _ r => r) fun _ _ _ hn => ⟨hn, trivial⟩)

/-- Non-vacuous `< 1` operating regime for the unconditional `{0}`/`∅` bound: whenever
`2 * (c n).evaluatorLen < 2 ^ n`, `(c n).evaluatorLen * (2 / 2 ^ n) < 1`. -/
theorem garbler_bound_lt_one {Fn : Type} {Gs : Scheme Fn} (c : ℕ → Params Gs) {n : ℕ}
    (hreg : 2 * (c n).evaluatorLen < 2 ^ n) :
    ((c n).evaluatorLen : ℝ≥0) * (2 / (2 : ℝ≥0) ^ n) < 1 := by
  have hpos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n := by positivity
  rw [mul_div_assoc', div_lt_one hpos]
  exact_mod_cast (by omega : (c n).evaluatorLen * 2 < 2 ^ n)

/-- Concrete-to-asymptotic recovery for garbler corruption (`{0}`) from
`kdfDDHProbFamily_semiHonestWithin_garbler` via
`ProtocolFamily.SemiHonestWithin.semiHonestSecure_of_schedule`. -/
theorem kdfDDHProbFamily_semiHonestSecure_garbler_of_within {Fn : Type} {Gs : Scheme Fn}
    {encFn : Fn ↪ List Bool} (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (c : ℕ → Params Gs)
    (hproj : Gs.encode = projectiveEncode) (hcorrect : Gs.Correct)
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hinLen : ComputableInPolyTime Gs.inLen encFn encUnary)
    (hcoins : ComputableInPolyTime (fun (k, f) => Gs.coins k f) (encProd encUnary encFn) encUnary)
    (hH : ∀ n, ∀ d ∈ (setup n).support, ∀ r : F.Carrier d, (H (d, F.encode d r)).length = msgLen n)
    (hlabel : ∀ n, Gs.HasTokenLength n (c n).fn (msgLen n)) :
    (kdfDDHProbFamily Gs F H c).SemiHonestSecure (fun _ _ => noOracleWorld)
      (fun n _ => functionality Gs (c n)) setup {0} (kdfDDHProbEncoding Gs F H c) := by
  have hwithin := kdfDDHProbFamily_semiHonestWithin_garbler F setup H msgLen c
    (WithinPlainYaoEnvControl F H c) hproj hcorrect hc hinLen hcoins hH hlabel
  refine hwithin.semiHonestSecure_of_schedule
    (fun B => (∀ n, B n = B 0) ∧ PolynomiallyBounded (B 0).choose.profile)
    (fun Z hZ => by
      obtain ⟨B, hpoly, hB⟩ := exists_withinPlainYaoEnvControl_of_isPPT hZ
      exact ⟨fun _ => B, ⟨fun _ => rfl, hpoly⟩, Filter.eventually_atTop.mpr
        ⟨1, fun n hn => ⟨hn, hB n⟩⟩⟩)
    (fun _ _ => by
      have heval_poly : PolynomiallyBounded (fun n => (c n).evaluatorLen) := by
        have hin : PolynomiallyBounded (fun n => Gs.inLen (c n).fn) :=
          (hinLen.comp (encParams_fn_polyTime hc)).polynomiallyBounded
        exact hin.mono (Filter.Eventually.of_forall fun n => Nat.sub_le _ _)
      negligible)

end GarblerAndEmpty

/-! ### Evaluator (`{1}`) environment-independent finite-control reductions -/

section EvaluatorReductions

/-- Build a `PolyControlBudget` from any `PolynomiallyBounded` step function. -/
private noncomputable def polyControlBudgetOfPoly (tapes states : ℕ) {f : ℕ → ℕ}
    (hf : PolynomiallyBounded f) : PolyControlBudget where
  tapes := tapes
  states := states
  coeff := 1 + (Finset.range (Filter.eventually_atTop.mp (Exists.choose_spec hf)).choose).sup f
  degree := Exists.choose hf

private theorem le_polyControlBudgetOfPoly (tapes states : ℕ) {f : ℕ → ℕ}
    (hf : PolynomiallyBounded f) (m : ℕ) :
    f m ≤ (polyControlBudgetToProfile (polyControlBudgetOfPoly tapes states hf)).profile m := by
  dsimp only [polyControlBudgetToProfile, polyControlBudgetOfPoly]
  set d := Exists.choose hf
  set hfd : f ≤ᶠ[Filter.atTop] fun x => x ^ d := Exists.choose_spec hf
  set N := (Filter.eventually_atTop.mp hfd).choose
  have hN : ∀ x ≥ N, f x ≤ x ^ d := (Filter.eventually_atTop.mp hfd).choose_spec
  by_cases hm : m < N
  · have hle : f m ≤ (Finset.range N).sup f := Finset.le_sup (Finset.mem_range.mpr hm)
    have hpow : 1 ≤ (m + 1) ^ d := Nat.one_le_pow _ _ (by omega)
    nlinarith
  · have hge : N ≤ m := Nat.le_of_not_lt hm
    have hfm : f m ≤ m ^ d := hN m hge
    have hpow : m ^ d ≤ (m + 1) ^ d := Nat.pow_le_pow_left (by omega) _
    have h1 : 1 ≤ 1 + (Finset.range N).sup f := by omega
    nlinarith

/-- Lift a `PolyControlBudget` across `ControlTime.samplePrepareSteps c d`. -/
private noncomputable def samplePreparePolyControlBudget (kGlue sGlue c d : ℕ)
    (b : PolyControlBudget) : PolyControlBudget :=
  polyControlBudgetOfPoly (b.tapes + kGlue) (b.states + sGlue)
    (ControlTime.polynomiallyBounded_samplePrepareSteps (c := c) (d := d)
      (show PolynomiallyBounded (polyControlBudgetToProfile b).profile by
        simpa [polyControlBudgetToProfile] using
          (PolynomiallyBounded.const b.coeff).mul
            ((PolynomiallyBounded.id.add (.const 1)).pow b.degree)))

private theorem samplePrepareControlProfile_le_polyControlBudget (kGlue sGlue c d : ℕ)
    (b : PolyControlBudget) (m : ℕ) :
    (ControlTime.samplePrepareControlProfile kGlue sGlue c d
        (polyControlBudgetToProfile b)).profile m ≤
      (polyControlBudgetToProfile (samplePreparePolyControlBudget kGlue sGlue c d b)).profile m :=
  le_polyControlBudgetOfPoly (b.tapes + kGlue) (b.states + sGlue) _ m

/-- Lift a `PolyControlBudget` across `ControlTime.wrapSteps c d`. -/
private noncomputable def wrapPolyControlBudget (kGlue sGlue c d : ℕ)
    (b : PolyControlBudget) : PolyControlBudget :=
  polyControlBudgetOfPoly (b.tapes + kGlue) (b.states + sGlue)
    (ControlTime.polynomiallyBounded_wrapSteps (c := c) (d := d)
      (show PolynomiallyBounded (polyControlBudgetToProfile b).profile by
        simpa [polyControlBudgetToProfile] using
          (PolynomiallyBounded.const b.coeff).mul
            ((PolynomiallyBounded.id.add (.const 1)).pow b.degree)))

private theorem wrapControlProfile_le_polyControlBudget (kGlue sGlue c d : ℕ)
    (b : PolyControlBudget) (m : ℕ) :
    (ControlTime.wrapControlProfile kGlue sGlue c d (polyControlBudgetToProfile b)).profile m ≤
      (polyControlBudgetToProfile (wrapPolyControlBudget kGlue sGlue c d b)).profile m :=
  le_polyControlBudgetOfPoly (b.tapes + kGlue) (b.states + sGlue) _ m

/-- Clock-wrapped `PolyControlBudget` for factoring a Boolean `WithinControlProfile` onto `γ`. -/
private noncomputable def factorBoolClockBudget (b : PolyControlBudget) : PolyControlBudget :=
  let hprep := Turing.MultiTapeTM.PolynomialClock.exists_prepare b.coeff b.degree
  let r := hprep.choose
  let PrepareState := hprep.choose_spec.choose
  let cp := hprep.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let dp := hprep.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let hb : Turing.MultiTapeTM.PolyBounded List.length
      (fun input : List Bool => b.coeff * (input.length + 1) ^ b.degree) :=
    .of_forall_le b.coeff b.degree fun _ => le_rfl
  let hp : Turing.MultiTapeTM.PolyBounded List.length
      (fun input : List Bool => cp * (input.length + 1) ^ dp) :=
    .of_forall_le cp dp fun _ => le_rfl
  let hbound :=
    (hp.add (((Turing.MultiTapeTM.PolyBounded.const 2).mul hb).add (.const 1))).exists_le
  ⟨b.tapes + r + 1, @Nat.card PrepareState + 2 * (b.states + 1),
    hbound.choose, hbound.choose_spec.choose⟩

private theorem compiledClockMachine_eq_halting {k r : ℕ} {State PrepareState : Type}
    (machine : Turing.MultiTapePTM k Bool State)
    (prepare : Turing.MultiTapeTM (r + 1) Bool PrepareState)
    (cp dp cb db ch dh : ℕ)
    (hprep : ∀ w : List Bool,
      prepare.runFrom (prepare.initCfg w) (cp * (w.length + 1) ^ dp) =
        Turing.wordsCfg w none
          (Function.update (fun _ => []) (Fin.last r)
            (Turing.MultiTapeTM.PolynomialClock.budget cb db w)) [])
    (hle : ∀ w : List Bool,
      cp * (w.length + 1) ^ dp + (2 * (cb * (w.length + 1) ^ db) + 1) ≤
        ch * (w.length + 1) ^ dh)
    (w : List Bool) :
    ((Turing.MultiTapePTM.PolynomialClock.compile machine prepare).runClosed
        (ch * (w.length + 1) ^ dh) w).eval =
      (machine.runClosed (cb * (w.length + 1) ^ db) w).eval ∧
    ∀ final ∈ (ProbComp.eval
        ((Turing.MultiTapePTM.PolynomialClock.compile machine prepare).runClosedConfigFrom
          (ch * (w.length + 1) ^ dh)
          (Turing.MultiTapeMachine.initialConfig
            (Turing.MultiTapePTM.PolynomialClock.compile machine prepare) w))).support,
      final.tapes.state = none := by
  have hrun := Turing.MultiTapePTM.PolynomialClock.run_interpret_compile machine prepare
    (ProbComp.uniform Bool) (fun oracle => oracle.elim)
    (fun q s => (·, s) <$> ProbComp.unifOracle q)
    (PMF.uniformOfFintype Bool) (fun s => by
      rw [OracleComp.run_interpret_stateless, PMF.monad_map_eq_map]
      have hu := ProbComp.eval_uniform Bool
      simp only [ProbComp.eval, OracleComp.evalWith_eq_interpret] at hu
      rw [hu])
    w (cb * (w.length + 1) ^ db) (cp * (w.length + 1) ^ dp)
    (ch * (w.length + 1) ^ dh - (cp * (w.length + 1) ^ dp + (2 * (cb * (w.length + 1) ^ db) + 1)))
    () (hprep w)
  rw [show cp * (w.length + 1) ^ dp + (2 * (cb * (w.length + 1) ^ db) + 1 +
        (ch * (w.length + 1) ^ dh -
          (cp * (w.length + 1) ^ dp + (2 * (cb * (w.length + 1) ^ db) + 1)))) =
      ch * (w.length + 1) ^ dh from by
    have := hle w
    omega] at hrun
  refine ⟨by
    have hout := congrArg (PMF.map fun res => res.1.tapes.output) hrun
    rw [OracleComp.run_interpret_stateless, OracleComp.run_interpret_stateless] at hout
    simp only [PMF.monad_map_eq_map, PMF.map_comp, Function.comp_def] at hout
    simpa [Turing.MultiTapePTM.runClosed, Turing.MultiTapePTM.run, Turing.MultiTapePTM.runFrom,
      ProbComp.eval, OracleComp.evalWith_eq_interpret, OracleComp.interpret_map,
      Turing.MultiTapePTM.PolynomialClock.finish, Turing.MultiTapeMachine.Sequential.right,
      Turing.Cfg.mapState, Turing.MultiTapeMachine.AuxiliaryTape.stopped_output] using hout,
    fun final hfinal => ?_⟩
  rw [Turing.MultiTapePTM.runClosedConfigFrom, ProbComp.eval,
    OracleComp.evalWith_eq_interpret] at hfinal
  have hmem := (PMF.mem_support_map_iff (fun a => (a, ())) _ (final, ())).mpr ⟨final, hfinal, rfl⟩
  rw [← PMF.monad_map_eq_map, ← OracleComp.run_interpret_stateless, hrun] at hmem
  supp_cases hmem
  rfl

/-- Factor a `WithinControlProfile input encBool n (polyControlBudgetToProfile b) program` through
`toWords : α → γ` with an environment-independent `PolyControlBudget` map `mapW`. -/
private theorem exists_withinControlProfile_factor_bool {α γ : Type} {input : α ↪ List Bool}
    {words : γ ↪ List Bool} (toWords : α → γ) (hinput : ∀ a, input a = words (toWords a)) :
    ∃ mapW : PolyControlBudget → PolyControlBudget,
      ∀ n (b : PolyControlBudget) (program : α → ProbComp Bool),
        WithinControlProfile input encBool n (polyControlBudgetToProfile b) program →
        ∃ W : γ → ProbComp Bool, (∀ a, program a = W (toWords a)) ∧
          WithinControlProfile words encBool n (polyControlBudgetToProfile (mapW b)) W := by
  obtain ⟨kGlue, sGlue, cGlue, dGlue, -, -, hwrap⟩ := ControlTime.exists_withinControlProfile_wrap
    (ComputableInPolyTime.encoding_comp (ComputableInPolyTime.id' (encIn := words)))
    (ComputableInPolyTime.beq (.snd encBits encBits) (.const [true]))
  refine ⟨fun b => wrapPolyControlBudget kGlue sGlue cGlue dGlue (factorBoolClockBudget b), ?_⟩
  intro n b program ⟨k, State, hfin, machine, hk, hst, hm⟩
  let hprep := Turing.MultiTapeTM.PolynomialClock.exists_prepare b.coeff b.degree
  let r := hprep.choose
  let PrepareState := hprep.choose_spec.choose
  let hfinP : Finite PrepareState := hprep.choose_spec.choose_spec.choose
  let prepare := hprep.choose_spec.choose_spec.choose_spec.choose
  let cp := hprep.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let dp := hprep.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let hbound := ((by growth_poly : Turing.MultiTapeTM.PolyBounded
    (size := (List.length : List Bool → ℕ)) fun w : List Bool =>
      cp * (w.length + 1) ^ dp + (2 * (b.coeff * (w.length + 1) ^ b.degree) + 1))).exists_le
  let target := Turing.MultiTapePTM.PolynomialClock.compile machine prepare
  let ext₀ : List Bool → ProbComp (List Bool) :=
    fun w => target.runClosed (hbound.choose * (w.length + 1) ^ hbound.choose_spec.choose) w
  have hext₀_eq_halting := compiledClockMachine_eq_halting machine prepare cp dp b.coeff b.degree
    hbound.choose hbound.choose_spec.choose
    hprep.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    hbound.choose_spec.choose_spec
  have hcards : Nat.card (PrepareState ⊕ Turing.MultiTapeMachine.Clock.Control State) ≤
      @Nat.card PrepareState + 2 * (b.states + 1) := by
    have : Fintype State := Fintype.ofFinite State
    rw [Nat.card_sum, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
      Nat.card_eq_fintype_card (α := Option State), Fintype.card_option, ← Nat.card_eq_fintype_card]
    dsimp [polyControlBudgetToProfile] at hst
    omega
  have hext₀ : WithinControlProfile encBits encBits n
      (polyControlBudgetToProfile (factorBoolClockBudget b)) ext₀ := by
    refine ⟨k + r + 1, _, inferInstance, target, ?_, hcards, fun w => ⟨?_, (hext₀_eq_halting w).2⟩⟩
    · exact Nat.add_le_add_right (Nat.add_le_add_right hk r) 1
    · simp only [show (⇑(encBits : List Bool ↪ List Bool) : List Bool → List Bool) = id from
        funext fun _ => rfl, PMF.map_id, id_eq]
      rfl
  let ext₁ : γ → ProbComp Bool := fun g => (fun bs => bs == [true]) <$> ext₀ (words g)
  let W : γ → ProbComp Bool := Function.extend toWords program ext₁
  have hinj : Function.Injective toWords := fun a a' h =>
    input.injective (by rw [hinput a, hinput a', h])
  refine ⟨W, fun a => (Function.Injective.extend_apply hinj program ext₁ a).symm,
    ((hwrap n (polyControlBudgetToProfile (factorBoolClockBudget b)) ext₀ hext₀).mono
      (by dsimp [ControlTime.wrapControlProfile, wrapPolyControlBudget, polyControlBudgetOfPoly,
            polyControlBudgetToProfile]
          omega)
      (by dsimp [ControlTime.wrapControlProfile, wrapPolyControlBudget, polyControlBudgetOfPoly,
            polyControlBudgetToProfile]
          omega)
      fun g => wrapControlProfile_le_polyControlBudget kGlue sGlue cGlue dGlue
        (factorBoolClockBudget b) (words g).length).congr fun g => ?_⟩
  by_cases hg : ∃ a, toWords a = g
  · obtain ⟨a, rfl⟩ := hg
    have hma : (program a).eval.map encBool = _ := (hm a).1
    dsimp only [polyControlBudgetToProfile] at hma
    simp only [W, Function.Injective.extend_apply hinj program ext₁ a, ext₀, target,
      ProbComp.eval_map, ← hinput a, (hext₀_eq_halting (input a)).1, ← hma, PMF.map_comp,
      show ((fun bs : List Bool => bs == [true]) ∘ ⇑encBool) = id from
        funext fun x => by cases x <;> rfl,
      PMF.map_id]
  · exact (congrArg ProbComp.eval (Function.extend_apply' program ext₁ g hg)).symm

/-- `WithinControlProfile` factoring onto `guessTuple` for `kdfDDHProbEncoding`. -/
private noncomputable def guessInputTuple {Fn : Type} {Gs : Scheme Fn}
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (c : ℕ → Params Gs)
    (x : GuessInput (kdfDDHProbFamily Gs F H c) {1}) :
    ℕ × F.Desc × List Bool × List Bool × List Bool :=
  let E := kdfDDHProbEncoding Gs F H c
  (x.secParam, x.desc, x.state, E.view.encCoalition x.secParam x.desc {1} x.views,
    E.output.encAll x.secParam x.desc x.outputs)

/-- Postprocessing helper for `kdfDDHProbEnvToPrvSim.choose`. -/
private noncomputable def choosePrvPost {Fn : Type} {Gs : Scheme Fn}
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (c : ℕ → Params Gs)
    (p : (ℕ × F.Desc) ×
      (((i : Fin 2) → (kdfDDHProbEncoding Gs F H c).input.Rep i) × List Bool)) :
    Garbling.Query Fn × KDFDDHProbPrvSimState F :=
  let n := p.1.1
  let d := p.1.2
  let rep0 : List Bool := p.2.1 0
  let rep1 : List Bool := p.2.1 1
  let st := p.2.2
  let xWord : List Bool := rep0 ++ rep1
  (⟨(c n).fn, xWord⟩, ⟨d, st, rep1, Gs.ev (c n).fn xWord⟩)

/-- Fixed environment-independent finite-control lift from `WithinPlainYaoEnvControl` into
`TwoStageControlWithin` for `Yao.kdfDDHProbEnvToPrvSim`. -/
theorem exists_kdfDDHProbEnvToPrvSim_twoStageControl {Fn : Type} {Gs : Scheme Fn}
    {encFn : Fn ↪ List Bool} (F : PrimeOrderGroupFamily) (setup : ℕ → ProbComp F.Desc)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (c : ℕ → Params Gs)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
      (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (hsamp : IsPPTOn encUnary F.encDesc setup)
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hinLen : ComputableInPolyTime Gs.inLen encFn encUnary)
    (hev : ComputableInPolyTime (fun p : Fn × List Bool => Gs.ev p.1 p.2)
      (encProd encFn encBits) encBits)
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hSm : ∀ n d, Sm n d {1} = maskedOTReceiverSim (F.kdfMask H d) (F.kdfPadsProb n d)
      (BitString.sampleList (msgLen n)))
    (hS₂ : ∀ n d, S₂ n d {1} = F.ddhOTReceiverSimProb n d) :
    ∃ mapPrv : ℕ → PlainYaoEnvControlProfile → TwoStageControlBudget,
      (∀ B : ℕ → PlainYaoEnvControlProfile,
        (∀ n, B n = B 0) → PolynomiallyBounded (B 0).choose.profile →
        TwoStageControlBudget.IsPolynomial fun n => mapPrv n (B n)) ∧
      ∀ n B (Z : Environment (kdfDDHProbFamily Gs F H c) {1}),
        WithinPlainYaoEnvControl F H c n B Z →
        TwoStageControlWithin encUnit (encQuery Fn encFn) (encSilentOption encPrvView) encBool
          (encKDFDDHProbPrvSimState F) n (mapPrv n B)
          (kdfDDHProbEnvToPrvSim F setup H c Sm S₂ Z) := by
  let E := kdfDDHProbEncoding Gs F H c
  have hpost₁ : ComputableInPolyTime (choosePrvPost F H c)
      (encProd (encProd encUnary F.encDesc) (encProd (encDPi E.input.enc) encBits))
      (encProd (encQuery Fn encFn) (encKDFDDHProbPrvSimState F)) := by
    have hrep (i : Fin 2) : ComputableInPolyTime
        (fun p : (ℕ × F.Desc) × (((j : Fin 2) → E.input.Rep j) × List Bool) =>
          (p.2.1 i : List Bool))
        (encProd (encProd encUnary F.encDesc) (encProd (encDPi E.input.enc) encBits)) encBits :=
      ((ComputableInPolyTime.dpi_apply E.input.enc i).of_enc_eq fun _ => rfl).comp
        ((ComputableInPolyTime.fst (encDPi E.input.enc) encBits).comp (.snd _ _))
    have hr0 := hrep 0
    have hr1 := hrep 1
    have hfn := encParams_fn_polyTime hc
    realize_ppt [choosePrvPost]
  obtain ⟨k₁, s₁, c₁, d₁, -, -, hwrap₁⟩ := ControlTime.exists_withinControlProfile_wrap .id' hpost₁
  obtain ⟨k₁s, s₁s, c₁s, d₁s, -, -, hsp₁⟩ := ControlTime.exists_withinControlProfile_samplePrepare
    (hsamp.preprocess (.fst encUnary encUnit))
    (((ComputableInPolyTime.fst encUnary encUnit).comp (.fst _ _)).prod (.snd _ _))
  obtain ⟨mapW, hfactorW⟩ := exists_withinControlProfile_factor_bool
    (input := encGuessInput (kdfDDHProbEncoding Gs F H c))
    (words := encGuessInputFields (kdfDDHProbEncoding Gs F H c))
    (guessInputTuple F H c) fun _ => rfl
  obtain ⟨k₂, s₂, c₂, d₂, -, -, hsp₂⟩ := ControlTime.exists_withinControlProfile_samplePrepare
    (isPPTOn_kdfDDHProbEnvToPrvSimGuessPrep hc hinLen hH hmsgLen) (.snd _ _)
  let mkP₁ := fun B : PlainYaoEnvControlProfile =>
    ControlTime.samplePrepareControlProfile k₁s s₁s c₁s d₁s
      (ControlTime.wrapControlProfile k₁ s₁ c₁ d₁ B.choose)
  refine ⟨fun n B => ⟨⟨(mkP₁ B).tapes, (mkP₁ B).states,
      (mkP₁ B).profile (encProd encUnary encUnit (n, ())).length⟩,
        samplePreparePolyControlBudget k₂ s₂ c₂ d₂ (mapW B.guess)⟩,
    fun B hconst hpoly => ?_, fun n B Z ⟨hZc, hZg⟩ => ?_⟩
  · have hstep₁s := ControlTime.polynomiallyBounded_samplePrepareSteps (c := c₁s) (d := d₁s)
      (ControlTime.polynomiallyBounded_wrapSteps (c := c₁) (d := d₁) (hconst 0 ▸ hpoly))
    have hlen : ComputableInPolyTime (fun n => (encProd encUnary encUnit (n, ())).length)
        encUnary encUnary := by realize_ppt
    refine ⟨⟨fun _ => by simp [mkP₁, hconst], fun _ => by simp [mkP₁, hconst], ?_⟩,
      fun _ => by simp [hconst]⟩
    simpa [mkP₁, ControlTime.samplePrepareControlProfile, ControlTime.wrapControlProfile,
      hconst] using hstep₁s.comp hlen.polynomiallyBounded
  · refine ⟨⟨fun p => (mkP₁ B).profile (encProd encUnary encUnit p).length,
        fun _ _ => le_rfl, ?_⟩,
      ⟨fun p => (polyControlBudgetToProfile (samplePreparePolyControlBudget k₂ s₂ c₂ d₂
          (mapW B.guess))).profile (encProd encUnary (encProd (encKDFDDHProbPrvSimState F)
            (encSilentOption encPrvView)) p).length,
        fun p => le_rfl, ?_⟩⟩
    · exact (hsp₁ n (ControlTime.wrapControlProfile k₁ s₁ c₁ d₁ B.choose) _
        (hwrap₁ n B.choose (plainYaoChooseProg F H c Z) hZc)).congr fun p => by
        dsimp only [kdfDDHProbEnvToPrvSim, plainYaoChooseProg, choosePrvPost, E,
          kdfDDHProbEncoding, inputEncoding]
        simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure]
        refine congrArg (PMF.bind _) (funext fun d => ?_)
        rw [PMF.map_comp, ← PMF.bind_pure_comp]
        congr 1
    · obtain ⟨W, hWZ, hWctrl⟩ := hfactorW n B.guess
        (fun y => Z.guess y.secParam y.desc y.state (y.views, y.outputs)) hZg
      refine ((hsp₂ n (polyControlBudgetToProfile (mapW B.guess)) W hWctrl).mono le_rfl le_rfl
        fun p => samplePrepareControlProfile_le_polyControlBudget k₂ s₂ c₂ d₂
          (mapW B.guess) _).congr fun ⟨n', st, optV⟩ => ?_
      simpa using (eval_kdfDDHProbEnvToPrvSim_guess_factor F setup H msgLen c Sm S₂ Z W
        hWZ hSm hS₂ n' st optV).symm

/-- Convert `(encProd encX (encProd (encDPi E.input.enc) encBits))` to `encPi encBits` input
expected by `kdfDDHDrawnTransfer{KDF,DDH}Glue`. -/
private theorem computableInPolyTime_gluePair {Fn : Type} {Gs : Scheme Fn}
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (c : ℕ → Params Gs)
    {X : Type} (encX : X ↪ List Bool) :
    let E := kdfDDHProbEncoding Gs F H c
    ComputableInPolyTime
      (fun p : X × (((i : Fin 2) → E.input.Rep i) × List Bool) =>
        (p.1, (fun i => (p.2.1 i : List Bool), p.2.2)))
      (encProd encX (encProd (encDPi E.input.enc) encBits))
      (encProd encX (encProd (encPi encBits) encBits)) := by
  let E := kdfDDHProbEncoding Gs F H c
  have hrep (i : Fin 2) : ComputableInPolyTime
      (fun p : X × (((j : Fin 2) → E.input.Rep j) × List Bool) =>
        (fun j : Fin 2 => (p.2.1 j : List Bool)) i)
      (encProd encX (encProd (encDPi E.input.enc) encBits)) encBits :=
    ((ComputableInPolyTime.dpi_apply E.input.enc i).of_enc_eq fun _ => rfl).comp
      ((ComputableInPolyTime.fst (encDPi E.input.enc) encBits).comp
        (ComputableInPolyTime.snd encX (encProd (encDPi E.input.enc) encBits)))
  have hfun : ComputableInPolyTime
      (fun p : X × (((i : Fin 2) → E.input.Rep i) × List Bool) =>
        (fun i : Fin 2 => (p.2.1 i : List Bool)))
      (encProd encX (encProd (encDPi E.input.enc) encBits)) (encPi encBits) := by
    have h0 := hrep 0
    have h1 := hrep 1
    realize_ppt
  exact (ComputableInPolyTime.fst _ _).prod (hfun.prod
    ((ComputableInPolyTime.snd (encDPi E.input.enc) encBits).comp
      (ComputableInPolyTime.snd encX (encProd (encDPi E.input.enc) encBits))))

/-- Shared two-stage finite-control lift from `WithinPlainYaoEnvControl` into
`ControlTime.WithinControlProfile` for KDF and DDH distinguishers. -/
private theorem exists_roundEnvToDist_withinControl {Fn : Type} {Gs : Scheme Fn}
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (c : ℕ → Params Gs)
    {X : Type} (encX : X ↪ List Bool) (toPair : X → ℕ × F.Desc)
    (Glue : X × ((Fin 2 → List Bool) × List Bool) →
      ProbComp (ℕ × F.Desc × List Bool × List Bool × List Bool))
    (mkDist : Environment (kdfDDHProbFamily Gs F H c) {1} → X → ProbComp Bool)
    (hprep₁ : ComputableInPolyTime toPair encX (encProd encUnary F.encDesc))
    (hglue : IsPPTOn (encProd encX (encProd (encPi encBits) encBits))
      (encGuessInputFields (kdfDDHProbEncoding Gs F H c)) Glue)
    (hfac : ∀ (Z : Environment (kdfDDHProbFamily Gs F H c) {1})
      (W : ℕ × F.Desc × List Bool × List Bool × List Bool → ProbComp Bool),
      (∀ x : GuessInput (kdfDDHProbFamily Gs F H c) {1},
        Z.guess x.secParam x.desc x.state (x.views, x.outputs) = W (x.secParam, x.desc, x.state,
          (kdfDDHProbEncoding Gs F H c).view.encCoalition x.secParam x.desc {1} x.views,
          (kdfDDHProbEncoding Gs F H c).output.encAll x.secParam x.desc x.outputs)) →
      ∀ x : X, ProbComp.eval (mkDist Z x) = ProbComp.eval (do
        let c₁ ← (fun ch => ((fun i : Fin 2 =>
          (kdfDDHProbEncoding Gs F H c).input.rep (toPair x).1 (toPair x).2 i (ch.inputs i)),
          ch.state)) <$> Z.choose (toPair x).1 (toPair x).2
        Glue (x, c₁) >>= W)) :
    ∃ mapX : PlainYaoEnvControlProfile → ControlTime.ControlProfile,
      (∀ B : PlainYaoEnvControlProfile,
        PolynomiallyBounded B.choose.profile → PolynomiallyBounded (mapX B).profile) ∧
      ∀ n B (Z : Environment (kdfDDHProbFamily Gs F H c) {1}),
        WithinPlainYaoEnvControl F H c n B Z →
        ControlTime.WithinControlProfile encX encBool n (mapX B) (mkDist Z) := by
  let E := kdfDDHProbEncoding Gs F H c
  obtain ⟨mapW, hfactorW⟩ := exists_withinControlProfile_factor_bool
    (input := encGuessInput E) (words := encGuessInputFields E)
    (guessInputTuple F H c) fun _ => rfl
  have hprep₂ : ComputableInPolyTime
      (fun q : (X × (((i : Fin 2) → E.input.Rep i) × List Bool)) ×
          (ℕ × F.Desc × List Bool × List Bool × List Bool) => q.2)
      (encProd (encProd encX (encProd (encDPi E.input.enc) encBits))
        (encGuessInputFields E))
      (encGuessInputFields E) :=
    ComputableInPolyTime.snd _ _
  have hpost : ComputableInPolyTime
      (fun q : ((X × (((i : Fin 2) → E.input.Rep i) × List Bool)) ×
          (ℕ × F.Desc × List Bool × List Bool × List Bool)) × Bool => q.2)
      (encProd (encProd (encProd encX (encProd (encDPi E.input.enc) encBits))
        (encGuessInputFields E)) encBool)
      encBool :=
    ComputableInPolyTime.snd _ _
  obtain ⟨kGlue, sGlue, cG, dG, -, -, htwo⟩ := Encryption.exists_twoStage_controlTime
    hprep₁ (hglue.preprocess (computableInPolyTime_gluePair F H c encX)) hprep₂ hpost
  refine ⟨fun B => Encryption.twoStageWrapperControlProfile kGlue sGlue cG dG
      ⟨B.choose, polyControlBudgetToProfile (mapW B.guess)⟩,
    fun B hpoly => Encryption.polynomiallyBounded_twoStageWrapperSteps hpoly (by
      simpa [polyControlBudgetToProfile] using
        (PolynomiallyBounded.const (mapW B.guess).coeff).mul
          ((PolynomiallyBounded.id.add (.const 1)).pow (mapW B.guess).degree)),
    fun n B Z ⟨hZc, hZg⟩ => ?_⟩
  obtain ⟨W, hWZ, hWctrl⟩ := hfactorW n B.guess
    (fun y => Z.guess y.secParam y.desc y.state (y.views, y.outputs)) hZg
  refine (htwo n ⟨B.choose, polyControlBudgetToProfile (mapW B.guess)⟩
    (plainYaoChooseProg F H c Z) W hZc hWctrl).congr fun x => ?_
  have hheq := hfac Z W hWZ x
  dsimp only [E, kdfDDHProbEncoding, PartyEncoding.rep, plainYaoChooseProg] at hheq ⊢
  simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_map,
    PMF.bind_pure, Function.comp_def] at hheq ⊢
  exact hheq.symm

/-- Fixed environment-independent finite-control lift from `WithinPlainYaoEnvControl` into
`WithinKDFControl` for `roundEnvToKDFDistinguisher`. -/
theorem exists_roundEnvToKDF_withinKDFControl {Fn : Type} {Gs : Scheme Fn}
    {encFn : Fn ↪ List Bool} (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool)
    (msgLen : ℕ → ℕ) (c : ℕ → Params Gs) (L : ℕ → ℕ)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
      (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hinLen : ComputableInPolyTime Gs.inLen encFn encUnary)
    (hcoins : ComputableInPolyTime (fun p : ℕ × Fn => Gs.coins p.1 p.2)
      (encProd encUnary encFn) encUnary)
    (hgb : ComputableInPolyTime (fun p : ℕ × Fn × List Bool => Gs.gb p.1 p.2.1 p.2.2)
      (encPlainYaoGarbleInput encFn) Scheme.encGarbled)
    (heval : ComputableInPolyTime (fun p : List Bool × List Bool => Gs.evalGarbled p.1 p.2)
      (encProd encBits encBits) encBits)
    (hdec : ComputableInPolyTime (fun p : List Bool × List Bool => Gs.decode p.1 p.2)
      (encProd encBits encBits) (encSilentOption encBits))
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hL : ComputableInPolyTime L encUnary encUnary)
    (hSm : ∀ n d, Sm n d {1} = maskedOTReceiverSim (F.kdfMask H d) (F.kdfPadsProb n d)
      (BitString.sampleList (msgLen n)))
    (hS₂ : ∀ n d, S₂ n d {1} = F.ddhOTReceiverSimProb n d) :
    ∃ mapKDF : PlainYaoEnvControlProfile → ControlProfile,
      (∀ B : PlainYaoEnvControlProfile,
        PolynomiallyBounded B.choose.profile → PolynomiallyBounded (mapKDF B).profile) ∧
      ∀ n B (Z : Environment (kdfDDHProbFamily Gs F H c) {1}),
        WithinPlainYaoEnvControl F H c n B Z →
        F.WithinKDFControl n (mapKDF B)
          (F.roundEnvToKDFDistinguisher H
            (F.padHidingEnv H F.kdfPadsProb S₂ (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L))) :=
  exists_roundEnvToDist_withinControl F H c F.encKDFInput
    (fun k : F.KDFInput => (k.secParam, k.groupParameters))
    (kdfDDHDrawnTransferKDFGlue F H msgLen c L)
    (fun Z k => F.roundEnvToKDFDistinguisher H
      (F.padHidingEnv H F.kdfPadsProb S₂ (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L))
      k.secParam k.groupParameters k.leftPublic k.rightPublic k.key)
    ((F.encKDFInput_secParam_polyTime .id').prod (F.encKDFInput_groupParameters_polyTime .id'))
    (isPPTOn_kdfDDHDrawnTransferKDFGlue hc hinLen hcoins hgb heval hdec hH hmsgLen hL)
    fun Z W hWZ k => eval_roundEnvToKDFDistinguisher_padHidingEnv_factor F H msgLen c Sm S₂ Z L W
      hWZ hSm hS₂ k

/-- Fixed environment-independent finite-control lift from `WithinPlainYaoEnvControl` into
`WithinDDHControl` for `roundEnvToDDHDistinguisher`. -/
theorem exists_roundEnvToDDH_withinDDHControl {Fn : Type} {Gs : Scheme Fn}
    {encFn : Fn ↪ List Bool} (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool)
    (msgLen : ℕ → ℕ) (c : ℕ → Params Gs) (L : ℕ → ℕ)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
      (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hinLen : ComputableInPolyTime Gs.inLen encFn encUnary)
    (hcoins : ComputableInPolyTime (fun p : ℕ × Fn => Gs.coins p.1 p.2)
      (encProd encUnary encFn) encUnary)
    (hgb : ComputableInPolyTime (fun p : ℕ × Fn × List Bool => Gs.gb p.1 p.2.1 p.2.2)
      (encPlainYaoGarbleInput encFn) Scheme.encGarbled)
    (heval : ComputableInPolyTime (fun p : List Bool × List Bool => Gs.evalGarbled p.1 p.2)
      (encProd encBits encBits) encBits)
    (hdec : ComputableInPolyTime (fun p : List Bool × List Bool => Gs.decode p.1 p.2)
      (encProd encBits encBits) (encSilentOption encBits))
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hL : ComputableInPolyTime L encUnary encUnary)
    (hSm : ∀ n d, Sm n d {1} = maskedOTReceiverSim (F.kdfMask H d) (F.kdfPadsProb n d)
      (BitString.sampleList (msgLen n)))
    (hS₂ : ∀ n d, S₂ n d {1} = F.ddhOTReceiverSimProb n d) :
    ∃ mapDDH : PlainYaoEnvControlProfile → ControlProfile,
      (∀ B : PlainYaoEnvControlProfile,
        PolynomiallyBounded B.choose.profile → PolynomiallyBounded (mapDDH B).profile) ∧
      ∀ n B (Z : Environment (kdfDDHProbFamily Gs F H c) {1}),
        WithinPlainYaoEnvControl F H c n B Z →
        F.WithinDDHControl n (mapDDH B)
          (F.roundEnvToDDHDistinguisher
            (F.padTransferEnv H F.kdfPadsProb S₂ (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L))) :=
  exists_roundEnvToDist_withinControl F H c F.encDDHInput
    (fun x : F.DDHInput => (x.secParam, x.groupParameters))
    (kdfDDHDrawnTransferDDHGlue F H msgLen c L)
    (fun Z x => F.roundEnvToDDHDistinguisher
      (F.padTransferEnv H F.kdfPadsProb S₂ (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L))
      x.secParam x.groupParameters x.leftPublic x.rightPublic x.candidateShared)
    ((F.encDDHInput_secParam_polyTime .id').prod (F.encDDHInput_groupParameters_polyTime .id'))
    (isPPTOn_kdfDDHDrawnTransferDDHGlue hc hinLen hcoins hgb heval hdec hH hmsgLen hL)
    fun Z W hWZ x => eval_roundEnvToDDHDistinguisher_padTransferEnv_factor F H msgLen c Sm S₂ Z L W
      hWZ hSm hS₂ x

end EvaluatorReductions

/-! ### Concrete evaluator (`{1}`) security, operating regime, and asymptotic recovery -/

section EvaluatorSecurity

/-- Concrete composed evaluator simulator (`{1}`) for `Yao.kdfDDHProbFamily`. -/
noncomputable def kdfDDHProbEvaluatorSim {Fn Λ : Type} (Gs : Scheme Fn)
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ)
    (c : ℕ → Params Gs) (Φ : SideInfo Fn Λ) (S : ℕ → PrvSimulator Λ) :
    SimulatorFamily (kdfDDHProbFamily Gs F H c) {1} :=
  kdfDDHProbSim F H c
    (fun n => atCoalition (protocol Gs n (c n)) (batchOTHandler (c n).evaluatorLen (List Bool))
      (Fin.cases (motive := Input (c n)) (fun _ => false) (fun _ _ => false)) {1}
      (evaluatorSim Gs Φ S n (c n)))
    (fun n d => atCoalition (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d))
      (otHandler (F.Carrier d)) (Fin.cases (motive := OTIn (List Bool)) ([], []) (fun _ => false))
      {1} (maskedOTReceiverSim (F.kdfMask H d) (F.kdfPadsProb n d)
        (BitString.sampleList (msgLen n))))
    (fun n d => atCoalition (F.ddhOTProbProtocol n d) (fun op => Empty.elim op)
      (Fin.cases (motive := OTIn (F.Carrier d)) (0, 0) (fun _ => false)) {1}
      (F.ddhOTReceiverSimProb n d))
    {1}

/-- Concrete `{1}` advantage bound and `ProtocolFamily.SemiHonestWithin` theorem for
`Yao.kdfDDHProbFamily`, hoisting environment- and adversary-independent primitive overhead maps
`(mapPrv, mapKDF, mapDDH)` outside `{Λ, Φ, S, εPrv, εKDF, εDDH}` and their hypotheses. -/
theorem kdfDDHProbFamily_semiHonestWithin_evaluator {Fn : Type} {Gs : Scheme Fn}
    {encFn : Fn ↪ List Bool} (F : PrimeOrderGroupFamily)
    (setup : ℕ → ProbComp F.Desc) (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ)
    (c : ℕ → Params Gs) (L : ℕ → ℕ)
    (hproj : Gs.encode = projectiveEncode) (hcorrect : Gs.Correct)
    (hsamp : IsPPTOn encUnary F.encDesc setup)
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hinLen : ComputableInPolyTime Gs.inLen encFn encUnary)
    (hcoins : ComputableInPolyTime (fun p : ℕ × Fn => Gs.coins p.1 p.2)
      (encProd encUnary encFn) encUnary)
    (hgb : ComputableInPolyTime (fun p : ℕ × Fn × List Bool => Gs.gb p.1 p.2.1 p.2.2)
      (encPlainYaoGarbleInput encFn) Scheme.encGarbled)
    (hev : ComputableInPolyTime (fun p : Fn × List Bool => Gs.ev p.1 p.2)
      (encProd encFn encBits) encBits)
    (heval : ComputableInPolyTime (fun p : List Bool × List Bool => Gs.evalGarbled p.1 p.2)
      (encProd encBits encBits) encBits)
    (hdec : ComputableInPolyTime (fun p : List Bool × List Bool => Gs.decode p.1 p.2)
      (encProd encBits encBits) (encSilentOption encBits))
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hL : ComputableInPolyTime L encUnary encUnary)
    (hH_len : ∀ n, ∀ d ∈ (setup n).eval.support,
      ∀ r : F.Carrier d, (H (d, F.encode d r)).length = msgLen n)
    (hlabel : ∀ n, Gs.HasTokenLength n (c n).fn (msgLen n)) :
    ∃ (mapPrv : ℕ → PlainYaoEnvControlProfile → TwoStageControlBudget)
      (mapKDF : PlainYaoEnvControlProfile → ControlProfile)
      (mapDDH : PlainYaoEnvControlProfile → ControlProfile),
      (∀ B : ℕ → PlainYaoEnvControlProfile,
        (∀ n, B n = B 0) → PolynomiallyBounded (B 0).choose.profile →
        TwoStageControlBudget.IsPolynomial fun n => mapPrv n (B n)) ∧
      (∀ B : PlainYaoEnvControlProfile,
        PolynomiallyBounded B.choose.profile → PolynomiallyBounded (mapKDF B).profile) ∧
      (∀ B : PlainYaoEnvControlProfile,
        PolynomiallyBounded B.choose.profile → PolynomiallyBounded (mapDDH B).profile) ∧
      ∀ {Λ : Type} {encΛ : Λ ↪ List Bool} {Φ : SideInfo Fn Λ} {S : ℕ → PrvSimulator Λ}
        {εPrv : ℕ → TwoStageControlBudget → ℝ≥0}
        {εKDF : ℕ → ControlProfile → ℝ≥0}
        {εDDH : ℕ → ControlProfile → ℝ≥0},
        ComputableInPolyTime Φ.phi encFn encΛ →
        IsPPTOn (encProd encUnary (encProd encBits encΛ)) encPrvView
          (fun p : ℕ × List Bool × Λ => S p.1 p.2.1 p.2.2) →
        (∀ n b (A : ℕ → PrvSimAdversary Fn (KDFDDHProbPrvSimState F)),
          TwoStageControlWithin encUnit (encQuery Fn encFn) (encSilentOption encPrvView) encBool
            (encKDFDDHProbPrvSimState F) n b A →
          prvSimAdvantage Gs Φ n (S n) (A n) ≤ εPrv n b) →
        Game.IndistinguishableWithin (F.kdfRealGame (fun n => (setup n).eval) H)
          (F.kdfIdealGame (fun n => (setup n).eval) msgLen) F.WithinKDFControl εKDF →
        Game.IndistinguishableWithin (F.ddhRealGame (fun n => (setup n).eval))
          (F.ddhRandomGame (fun n => (setup n).eval)) F.WithinDDHControl εDDH →
        (kdfDDHProbFamily Gs F H c).SemiHonestWithin (fun _ _ => noOracleWorld)
          (fun n _ => functionality Gs (c n)) (fun n => (setup n).eval) {1}
          (kdfDDHProbEncoding Gs F H c)
          (fun n B Z => 0 < n ∧ (c n).evaluatorLen ≤ 2 ^ L n ∧
            WithinPlainYaoEnvControl F H c n B Z)
          (fun n B => εPrv n (mapPrv n B) +
            2 ^ L n * (εKDF n (mapKDF B) + (εDDH n (mapDDH B) + 18 / 2 ^ n))) := by
  let Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J :=
    fun n d => atCoalition (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPadsProb n d))
      (otHandler (F.Carrier d)) (Fin.cases (motive := OTIn (List Bool)) ([], []) (fun _ => false))
      {1} (maskedOTReceiverSim (F.kdfMask H d) (F.kdfPadsProb n d)
        (BitString.sampleList (msgLen n)))
  let S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
      (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J :=
    fun n d => atCoalition (F.ddhOTProbProtocol n d) (fun op => Empty.elim op)
      (Fin.cases (motive := OTIn (F.Carrier d)) (0, 0) (fun _ => false)) {1}
      (F.ddhOTReceiverSimProb n d)
  have hSm : ∀ n d, Sm n d {1} = maskedOTReceiverSim (F.kdfMask H d) (F.kdfPadsProb n d)
      (BitString.sampleList (msgLen n)) :=
    fun _ _ => by simp [Sm, atCoalition]
  have hS₂ : ∀ n d, S₂ n d {1} = F.ddhOTReceiverSimProb n d :=
    fun _ _ => by simp [S₂, atCoalition]
  obtain ⟨mapPrv, hPrv_poly, hPrv_ctrl⟩ := exists_kdfDDHProbEnvToPrvSim_twoStageControl F setup H
    msgLen c Sm S₂ hsamp hc hinLen hev hH hmsgLen hSm hS₂
  obtain ⟨mapKDF, hKDF_poly, hKDF_ctrl⟩ := exists_roundEnvToKDF_withinKDFControl F H msgLen c L
    Sm S₂ hc hinLen hcoins hgb heval hdec hH hmsgLen hL hSm hS₂
  obtain ⟨mapDDH, hDDH_poly, hDDH_ctrl⟩ := exists_roundEnvToDDH_withinDDHControl F H msgLen c L
    Sm S₂ hc hinLen hcoins hgb heval hdec hH hmsgLen hL hSm hS₂
  refine ⟨mapPrv, mapKDF, mapDDH, hPrv_poly, hKDF_poly, hDDH_poly,
    fun {Λ encΛ Φ S εPrv εKDF εDDH} hside hS hPrv hKDF hDDH =>
      ⟨kdfDDHProbEvaluatorSim Gs F H msgLen c Φ S, ?_, ?_⟩⟩
  · exact isPPT_kdfDDHProbSim_evaluator F H msgLen c Φ S
      (fun n => atCoalition (protocol Gs n (c n)) (batchOTHandler (c n).evaluatorLen (List Bool))
        (Fin.cases (motive := Input (c n)) (fun _ => false) (fun _ _ => false)) {1}
        (evaluatorSim Gs Φ S n (c n)))
      Sm S₂ hc hinLen hside hS hH hmsgLen
      (fun _ => by simp only [atCoalition, ↓reduceDIte]) hSm hS₂
  · rintro n B Z ⟨hn, hL_le, hZ⟩
    rw [Game.advantage_comm]
    have hmul := advantage_idealGame_realGame_kdfDDHProbFamily_evaluator_le_mul hproj hcorrect F
      setup H msgLen c Φ S
      (fun n => atCoalition (protocol Gs n (c n)) (batchOTHandler (c n).evaluatorLen (List Bool))
        (Fin.cases (motive := Input (c n)) (fun _ => false) (fun _ _ => false)) {1}
        (evaluatorSim Gs Φ S n (c n)))
      Sm S₂ Z L hn (by simp only [atCoalition, ↓reduceDIte])
      (fun _ => hSm n _) (fun _ => hS₂ n _) (hH_len n) (hlabel n) hL_le
    have h1 := hPrv n (mapPrv n B) (kdfDDHProbEnvToPrvSim F setup H c Sm S₂ Z) (hPrv_ctrl n B Z hZ)
    have h2 := hKDF n (mapKDF B) _ (hKDF_ctrl n B Z hZ)
    rw [Game.advantage_comm] at h2
    have h3 := hDDH n (mapDDH B) _ (hDDH_ctrl n B Z hZ)
    calc _ ≤ _ := hmul
      _ ≤ εPrv n (mapPrv n B) +
            2 ^ L n * (εKDF n (mapKDF B) + (εDDH n (mapDDH B) + 18 / 2 ^ n)) := by
          gcongr

/-- Non-vacuous `< 1` operating regime for the concrete `{1}` bound. -/
theorem evaluator_bound_lt_one {εPrv εKDF εDDH : ℝ≥0} {L n : ℕ}
    (hPrv : εPrv < 1 / 2) (hKDF : (2 : ℝ≥0) ^ L * εKDF < 1 / 6)
    (hDDH : (2 : ℝ≥0) ^ L * εDDH < 1 / 6) (hreg : 108 * 2 ^ L < 2 ^ n) :
    εPrv + (2 : ℝ≥0) ^ L * (εKDF + (εDDH + 18 / (2 : ℝ≥0) ^ n)) < 1 := by
  have h18 : (2 : ℝ≥0) ^ L * (18 / (2 : ℝ≥0) ^ n) < 1 / 6 := by
    have hpos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n := by positivity
    rw [← mul_div_assoc, div_lt_iff₀ hpos]
    have hcast : ((108 * 2 ^ L : ℕ) : ℝ≥0) < ((2 ^ n : ℕ) : ℝ≥0) := by exact_mod_cast hreg
    push_cast at hcast
    calc (2 : ℝ≥0) ^ L * 18 = 108 * (2 : ℝ≥0) ^ L / 6 := by ring
      _ < (2 : ℝ≥0) ^ n / 6 := div_lt_div_of_pos_right hcast (by norm_num)
      _ = 1 / 6 * (2 : ℝ≥0) ^ n := by ring
  calc εPrv + (2 : ℝ≥0) ^ L * (εKDF + (εDDH + 18 / (2 : ℝ≥0) ^ n))
      = εPrv + ((2 : ℝ≥0) ^ L * εKDF + (2 : ℝ≥0) ^ L * εDDH +
          (2 : ℝ≥0) ^ L * (18 / (2 : ℝ≥0) ^ n)) := by ring
    _ < 1 / 2 + (1 / 6 + 1 / 6 + 1 / 6) := by gcongr
    _ = 1 := by norm_num

/-- Concrete-to-asymptotic recovery for evaluator corruption (`{1}`) from
`kdfDDHProbFamily_semiHonestWithin_evaluator` via
`ProtocolFamily.SemiHonestWithin.semiHonestSecure_of_schedule`. -/
theorem kdfDDHProbFamily_semiHonestSecure_evaluator_of_controlWithin {Fn Λ : Type} {Gs : Scheme Fn}
    {encFn : Fn ↪ List Bool} {encΛ : Λ ↪ List Bool} (F : PrimeOrderGroupFamily)
    (setup : ℕ → ProbComp F.Desc) (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ)
    (c : ℕ → Params Gs) (L : ℕ → ℕ) (Φ : SideInfo Fn Λ) (S : ℕ → PrvSimulator Λ)
    (εPrv : ℕ → TwoStageControlBudget → ℝ≥0)
    (εKDF : ℕ → ControlProfile → ℝ≥0)
    (εDDH : ℕ → ControlProfile → ℝ≥0)
    (hproj : Gs.encode = projectiveEncode) (hcorrect : Gs.Correct)
    (hsamp : IsPPTOn encUnary F.encDesc setup)
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hinLen : ComputableInPolyTime Gs.inLen encFn encUnary)
    (hcoins : ComputableInPolyTime (fun p : ℕ × Fn => Gs.coins p.1 p.2)
      (encProd encUnary encFn) encUnary)
    (hgb : ComputableInPolyTime (fun p : ℕ × Fn × List Bool => Gs.gb p.1 p.2.1 p.2.2)
      (encPlainYaoGarbleInput encFn) Scheme.encGarbled)
    (hev : ComputableInPolyTime (fun p : Fn × List Bool => Gs.ev p.1 p.2)
      (encProd encFn encBits) encBits)
    (heval : ComputableInPolyTime (fun p : List Bool × List Bool => Gs.evalGarbled p.1 p.2)
      (encProd encBits encBits) encBits)
    (hdec : ComputableInPolyTime (fun p : List Bool × List Bool => Gs.decode p.1 p.2)
      (encProd encBits encBits) (encSilentOption encBits))
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hL : ComputableInPolyTime L encUnary encUnary)
    (hL_le : ∀ n, (c n).evaluatorLen ≤ 2 ^ L n)
    (hL_poly : PolynomiallyBounded fun n => 2 ^ L n)
    (hS : IsPPTOn (encProd encUnary (encProd encBits encΛ)) encPrvView
      fun p : ℕ × List Bool × Λ => S p.1 p.2.1 p.2.2)
    (hside : ComputableInPolyTime Φ.phi encFn encΛ)
    (hH_len : ∀ n, ∀ d ∈ (setup n).eval.support,
      ∀ r : F.Carrier d, (H (d, F.encode d r)).length = msgLen n)
    (hlabel : ∀ n, Gs.HasTokenLength n (c n).fn (msgLen n))
    (hPrv : ∀ n b (A : ℕ → PrvSimAdversary Fn (KDFDDHProbPrvSimState F)),
      TwoStageControlWithin encUnit (encQuery Fn encFn) (encSilentOption encPrvView) encBool
        (encKDFDDHProbPrvSimState F) n b A →
      prvSimAdvantage Gs Φ n (S n) (A n) ≤ εPrv n b)
    (hPrv_neg : ∀ b, TwoStageControlBudget.IsPolynomial b → Negligible fun n => εPrv n (b n))
    (hKDF : Game.IndistinguishableWithin (F.kdfRealGame (fun n => (setup n).eval) H)
      (F.kdfIdealGame (fun n => (setup n).eval) msgLen) F.WithinKDFControl εKDF)
    (hKDF_neg : ∀ b, PolynomiallyBounded b.profile → Negligible fun n => εKDF n b)
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame (fun n => (setup n).eval))
      (F.ddhRandomGame (fun n => (setup n).eval)) F.WithinDDHControl εDDH)
    (hDDH_neg : ∀ b, PolynomiallyBounded b.profile → Negligible fun n => εDDH n b) :
    (kdfDDHProbFamily Gs F H c).SemiHonestSecure (fun _ _ => noOracleWorld)
      (fun n _ => functionality Gs (c n)) (fun n => (setup n).eval) {1}
      (kdfDDHProbEncoding Gs F H c) := by
  obtain ⟨mapPrv, mapKDF, mapDDH, hPrv_poly, hKDF_poly, hDDH_poly, hwithin⟩ :=
    kdfDDHProbFamily_semiHonestWithin_evaluator F setup H msgLen c L
      hproj hcorrect hsamp hc hinLen hcoins hgb hev heval hdec hH hmsgLen hL hH_len hlabel
  refine (hwithin hside hS hPrv hKDF hDDH).semiHonestSecure_of_schedule
    (fun B => (∀ n, B n = B 0) ∧ PolynomiallyBounded (B 0).choose.profile)
    (fun Z hZ => by
      obtain ⟨B, hpoly, hB⟩ := exists_withinPlainYaoEnvControl_of_isPPT hZ
      exact ⟨fun _ => B, ⟨fun _ => rfl, hpoly⟩, Filter.eventually_atTop.mpr
        ⟨1, fun n hn => ⟨hn, hL_le n, hB n⟩⟩⟩)
    (fun B ⟨hconst, hpoly⟩ => by
      have h1 := hPrv_neg (fun n => mapPrv n (B n)) (hPrv_poly B hconst hpoly)
      have h2 : Negligible fun n => εKDF n (mapKDF (B n)) :=
        (hKDF_neg (mapKDF (B 0)) (hKDF_poly (B 0) (hconst 0 ▸ hpoly))).congr
          fun n => by rw [hconst n]
      have h3 : Negligible fun n => εDDH n (mapDDH (B n)) :=
        (hDDH_neg (mapDDH (B 0)) (hDDH_poly (B 0) (hconst 0 ▸ hpoly))).congr
          fun n => by rw [hconst n]
      have h18 : Negligible fun n => (18 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ n :=
        (negligible_geometric (by norm_num : (2 : ℝ≥0)⁻¹ < 1)).const_mul 18
      have hLp : PolynomiallyBoundedNNReal fun n => (2 : ℝ≥0) ^ L n := by
        simpa using PolynomiallyBoundedNNReal.natCast hL_poly
      negligible)

end EvaluatorSecurity

/-! ### Concrete weak-primitive separations -/

section WeakPrimitiveSeparations

/-- Two-input, one-output, one-gate Boolean AND valid circuit used to witness KDF necessity. -/
@[expose] def andGateCircuit : ValidCircuit :=
  ⟨⟨2, 1, 1, fun _ => 1, fun _ => 2, fun _ => (· && ·)⟩, by decide⟩

/-- Public Yao parameters assigning wire `0` to the garbler and wire `1` to the evaluator for
`andGateCircuit` over `PointPermute.scheme family`. -/
@[expose] def andGateParams (family : List Bool → List Bool → List Bool) :
    Params (PointPermute.scheme family) where
  fn := andGateCircuit
  garblerLen := 1
  garblerLen_le := by simp [PointPermute.scheme, andGateCircuit]

/-- Degenerate constant all-zero key-derivation function emitting `n + 2` `false` bits. -/
@[expose] def zeroKDF (n : ℕ) (F : PrimeOrderGroupFamily) : F.Desc × List Bool → List Bool :=
  fun _ => List.replicate (n + 2) false

private lemma hasTokenLength_andGateCircuit (family : List Bool → List Bool → List Bool)
    (k : ℕ) : (PointPermute.scheme family).HasTokenLength k andGateCircuit (k + 2) := by
  intro g hg
  obtain ⟨coins, -, rfl⟩ :=
    (PointPermute.scheme family).mem_support_eval_garble_iff.mp hg
  exact PointPermute.length_encInfoWord k andGateCircuit.val coins

private lemma kdfMask_zeroKDF (F : PrimeOrderGroupFamily) (d : F.Desc) (n : ℕ)
    (r : F.Carrier d) (m : List Bool) (hm : m.length = n + 2) :
    F.kdfMask (zeroKDF n F) d r m = m := by
  simp only [PrimeOrderGroupFamily.kdfMask, zeroKDF, List.length_replicate]
  apply List.ext_getElem
  · simp [BitString.listXor, hm]
  · intro i h₁ _
    simp only [BitString.listXor, List.length_map, List.length_range] at h₁
    simp only [BitString.listXor, List.getElem_map, List.getElem_range, List.map_cons,
      List.map_nil, List.foldl_cons, List.foldl_nil, List.getElem?_replicate, h₁,
      ↓reduceIte, Option.getD_some, Bool.false_xor, List.getElem?_eq_getElem (hm ▸ h₁)]

private def zeroKDFMsgDec : Decoder encMessage :=
  (Decoder.pair Decoder.bits (Decoder.pair (Decoder.list Decoder.bits) Decoder.bits)).map
    (fun (fn, labels, decInfo) => ⟨fn, labels, decInfo⟩)
    (fun m => (m.fn, m.labels, m.decInfo))
    (fun _ => rfl)
    (fun _ => rfl)

private def zeroKDFOut (family : List Bool → List Bool → List Bool)
    (words : List (List Bool)) : List Bool :=
  let msg := zeroKDFMsgDec.decode (words.headD [])
  let pair := (Decoder.pair Decoder.bits Decoder.bits).decode ((words.drop 3).headD [])
  evaluatorOutput (PointPermute.scheme family) msg (fun (_ : Fin 1) => pair.2)

private lemma mem_support_kernelRun_seqOTSteps_one {spec₂ : MultiOracleSpec}
    {sc₂ : (op : (otSpec (List Bool)).Op) → Schedule 2 spec₂}
    {Coins₂ : (op : (otSpec (List Bool)).Op) → Fin 2 → Type}
    (μ : (op : (otSpec (List Bool)).Op) → (J : Finset (Fin 2)) →
      ((s : Fin 2) → (otSpec (List Bool)).Query op s) →
      PMF (((s : J) → PartyView ((otSpec (List Bool)).Query op) (Coins₂ op) (sc₂ op) s) ×
        ((s : Fin 2) → (otSpec (List Bool)).Answer op s)))
    (I : Finset (Fin 2)) {State Out : Fin 2 → Type}
    (query : Fin 1 → (s : Fin 2) → State s → OTIn (List Bool) s)
    (output : (s : Fin 2) → State s → (Fin 1 → OTOut (List Bool) s) → Out s)
    (st : (i : Fin 2) → State i) {a}
    (ha : a ∈ (kernelRun μ I (seqOTSteps 1 query output) st).support) :
    ∃ r_mot ∈ (μ () (subCoalition (Function.Embedding.refl (Fin 2)) I)
        fun s => query 0 s (st s)).support,
      a = (fun i =>
        ((pushTupleRestrict (Function.Embedding.refl (Fin 2)) I
            (fun s => (r_mot.1 s).coins) i, ()),
          Schedule.Received.append
            (pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) I
              (sc₂ ()) (fun s => (r_mot.1 s).received) i)
            ()),
        fun i => output i (st i) (Fin.cons (r_mot.2 i) Fin.elim0)) := by
  rw [seqOTSteps, kernelRun.eq_def] at ha
  dsimp only at ha
  rw [PMF.mem_support_bind_iff] at ha
  rcases ha with ⟨r_mot, hr_mot, htail⟩
  rw [seqOTSteps, kernelRun.eq_def] at htail
  dsimp only at htail
  rw [PMF.pure_map, PMF.mem_support_pure_iff] at htail
  refine ⟨r_mot, hr_mot, htail.trans (Prod.ext rfl (funext fun i =>
    congrArg (output i (st i)) (funext fun j => Fin.cases rfl (fun j => j.elim0) j)))⟩

private lemma kdfDDHProbViewWords_received {Fn : Type} (Gs : Scheme Fn)
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (c : ℕ → Params Gs)
    (n : ℕ) (d : F.Desc) (i : Fin 2)
    (v : PartyView ((kdfDDHProbFamily Gs F H c).In n d)
      ((kdfDDHProbFamily Gs F H c).Coins n d) ((kdfDDHProbFamily Gs F H c).sc n d) i) :
    (kdfDDHProbViewWords Gs F H c n d i v).received =
      Schedule.receivedWords _ (kdfDDHProbMessageEncodings Gs F H c n d) v.received := rfl

private lemma receivedWords_kdfDDHProb_cons {Fn : Type} (Gs : Scheme Fn)
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (c : ℕ → Params Gs)
    (n : ℕ) (d : F.Desc)
    (rMsg : (Round.message (spec := noOracleSpec) 0 1 Message).Received 1)
    (rRest : Schedule.Received ((Schedule.compose
      (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) (List Bool)))
      (seqBatchOTSchedule (c n).evaluatorLen (List Bool))).map
        (Round.embed (Function.Embedding.refl (Fin 2))) ++
      [Round.message (spec := noOracleSpec) 1 0 (List Bool)]) 1) :
    Schedule.receivedWords (i := (1 : Fin 2)) ((kdfDDHProbFamily Gs F H c).sc n d)
        (kdfDDHProbMessageEncodings Gs F H c n d) (rMsg, rRest) =
      encMessage (rMsg rfl) ::
        Schedule.receivedWords (i := (1 : Fin 2))
          ((Schedule.compose (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
              (maskedOTSchedule (F.Carrier d) (List Bool)))
            (seqBatchOTSchedule (c n).evaluatorLen (List Bool))).map
              (Round.embed (Function.Embedding.refl (Fin 2))) ++
            [Round.message (spec := noOracleSpec) 1 0 (List Bool)])
          (Schedule.MessageEncodings.append _
            (Schedule.MessageEncodings.embed (Function.Embedding.refl (Fin 2)) _
              (seqBatchOTMessageEncodings (otMsgEnc F d) (c n).evaluatorLen))
            (encBits, ()))
          rRest := rfl

private lemma receivedWords_seqBatchOT_one {spec₂ : MultiOracleSpec} {M : Type}
    {sc₂ : Schedule 2 spec₂} (e : sc₂.MessageEncodings)
    (J : Finset (Fin 2)) (h1 : (1 : Fin 2) ∈ J)
    (r_mot : (s : subCoalition (Function.Embedding.refl (Fin 2)) J) → sc₂.Received s.val) :
    Schedule.receivedWords (i := (1 : Fin 2))
        (Schedule.compose (fun _ => sc₂) (seqBatchOTSchedule 1 M))
        (seqBatchOTMessageEncodings e 1)
        (Schedule.Received.append
          (pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) J sc₂
            r_mot ⟨1, h1⟩) ()) =
      Schedule.receivedWords sc₂ e (r_mot ⟨1, mem_subCoalition.2 h1⟩) := by
  dsimp only [seqBatchOTMessageEncodings, Schedule.compose, seqBatchOTSchedule,
    Schedule.OuterMessageEncodings.ofReplicateOracle, List.replicate]
  refine (Schedule.receivedWords_append
    (sc₁ := sc₂.map (Round.embed (Function.Embedding.refl (Fin 2)))) _ _ _ _).trans ?_
  rw [Schedule.receivedWords_pushRestrict (Function.Embedding.refl (Fin 2)) J ⟨1, h1⟩ 1 rfl]
  simp [Schedule.receivedWords]

private lemma receivedWords_seqBatchOT_of_eq {spec₂ : MultiOracleSpec} {M : Type}
    {sc₂ : Schedule 2 spec₂} (e : sc₂.MessageEncodings) {k : ℕ} (hk : k = 1)
    (J : Finset (Fin 2)) (h1 : (1 : Fin 2) ∈ J)
    (r_mot : (s : subCoalition (Function.Embedding.refl (Fin 2)) J) → sc₂.Received s.val)
    (r_seq : Schedule.Received (Schedule.compose (fun _ => sc₂) (seqBatchOTSchedule k M)) 1)
    (hr_seq : r_seq ≍ Schedule.Received.append (sc₂ := ([] : Schedule 2 spec₂))
      (pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) J sc₂ r_mot ⟨1, h1⟩)
      ()) :
    Schedule.receivedWords (i := (1 : Fin 2))
        (Schedule.compose (fun _ => sc₂) (seqBatchOTSchedule k M))
        (seqBatchOTMessageEncodings e k) r_seq =
      Schedule.receivedWords sc₂ e (r_mot ⟨1, mem_subCoalition.2 h1⟩) := by
  subst hk
  rw [eq_of_heq hr_seq]
  exact receivedWords_seqBatchOT_one e J h1 r_mot

private lemma receivedWords_pushRestrict_one (sc : Schedule 2 noOracleSpec)
    (e : sc.MessageEncodings)
    (recv : (s : subCoalition (Function.Embedding.refl (Fin 2)) {1}) → sc.Received s.val) :
    Schedule.receivedWords (i := (1 : Fin 2))
        (sc.map (Round.embed (Function.Embedding.refl (Fin 2))))
        (Schedule.MessageEncodings.embed (Function.Embedding.refl (Fin 2)) sc e)
        (pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) {1} sc recv
          ⟨1, Finset.mem_singleton_self 1⟩) =
      Schedule.receivedWords sc e (recv ⟨1, mem_subCoalition.2 (Finset.mem_singleton_self 1)⟩) :=
  Schedule.receivedWords_pushRestrict (Function.Embedding.refl (Fin 2)) {1}
    ⟨1, Finset.mem_singleton_self 1⟩ 1 rfl sc e recv

private lemma length_ddhOT_receivedWords (F : PrimeOrderGroupFamily) (d : F.Desc)
    (r : (ddhOTSchedule (F.Carrier d)).Received 1) :
    (Schedule.receivedWords (ddhOTSchedule (F.Carrier d)) (ddhOTMessageEncodings F d)
      r).length = 2 := by
  simp [ddhOTMessageEncodings, Schedule.receivedWords]

private lemma receivedWords_kdfDDH_andGate_one {Fn : Type} (Gs : Scheme Fn)
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (c : ℕ → Params Gs)
    (n : ℕ) (d : F.Desc) (hc : (c n).evaluatorLen = 1)
    (rMsg : (Round.message (spec := noOracleSpec) 0 1 Message).Received 1)
    (r_ddh : (s : subCoalition (Function.Embedding.refl (Fin 2))
        (subCoalition (Function.Embedding.refl (Fin 2)) {1})) →
      (ddhOTSchedule (F.Carrier d)).Received s.val)
    (pair : List Bool × List Bool)
    (r_mot : (s : subCoalition (Function.Embedding.refl (Fin 2))
        (subCoalition (Function.Embedding.refl (Fin 2)) {1})) →
      (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) (List Bool))).Received s.val)
    (hmot_recv : r_mot ⟨1, mem_subCoalition.2 (Finset.mem_singleton_self 1)⟩ =
      Schedule.Received.append
        (pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2))
          (subCoalition (Function.Embedding.refl (Fin 2)) {1})
          (ddhOTSchedule (F.Carrier d)) r_ddh
          ⟨1, mem_subCoalition.2 (Finset.mem_singleton_self 1)⟩)
        ((fun _ => pair), ()))
    (rOut : (Round.message (spec := noOracleSpec) 1 0 (List Bool)).Received 1)
    (r_seq : (s : subCoalition (Function.Embedding.refl (Fin 2)) {1}) →
      Schedule.Received
        (Schedule.compose (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
          (maskedOTSchedule (F.Carrier d) (List Bool)))
          (seqBatchOTSchedule (c n).evaluatorLen (List Bool))) s.val)
    (hr_seq : r_seq ⟨1, mem_subCoalition.2 (Finset.mem_singleton_self 1)⟩ ≍
      Schedule.Received.append (sc₂ := ([] : Schedule 2 noOracleSpec))
        (pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2))
          (subCoalition (Function.Embedding.refl (Fin 2)) {1})
          (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
            (maskedOTSchedule (F.Carrier d) (List Bool)))
          r_mot ⟨1, mem_subCoalition.2 (Finset.mem_singleton_self 1)⟩)
        ()) :
    ∃ w₁ w₂, Schedule.receivedWords (i := (1 : Fin 2)) ((kdfDDHProbFamily Gs F H c).sc n d)
        (kdfDDHProbMessageEncodings Gs F H c n d)
        (rMsg, Schedule.Received.append
          (pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) {1} _
            r_seq ⟨1, Finset.mem_singleton_self 1⟩)
          (rOut, ())) =
      [encMessage (rMsg rfl), w₁, w₂, encProd encBits encBits pair] := by
  have h1 : Schedule.receivedWords (i := (1 : Fin 2)) ((kdfDDHProbFamily Gs F H c).sc n d)
      (kdfDDHProbMessageEncodings Gs F H c n d)
      (rMsg, Schedule.Received.append
        (pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) {1} _
          r_seq ⟨1, Finset.mem_singleton_self 1⟩)
        (rOut, ())) =
      encMessage (rMsg rfl) ::
        Schedule.receivedWords (i := (1 : Fin 2))
          (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
            (maskedOTSchedule (F.Carrier d) (List Bool)))
          (otMsgEnc F d)
          (r_mot ⟨1, mem_subCoalition.2 (Finset.mem_singleton_self 1)⟩) := by
    rw [receivedWords_kdfDDHProb_cons]
    rw [Schedule.receivedWords_append
      (sc₁ := (Schedule.compose _ _).map (Round.embed (Function.Embedding.refl (Fin 2))))]
    rw [receivedWords_pushRestrict_one]
    rw [receivedWords_seqBatchOT_of_eq (M := List Bool) (otMsgEnc F d) hc
      (subCoalition (Function.Embedding.refl (Fin 2)) {1})
      (mem_subCoalition.2 (Finset.mem_singleton_self 1)) r_mot _ hr_seq]
    simp [Schedule.receivedWords]
  have h2 : Schedule.receivedWords (i := (1 : Fin 2))
      (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) (List Bool)))
      (otMsgEnc F d)
      (r_mot ⟨1, mem_subCoalition.2 (Finset.mem_singleton_self 1)⟩) =
      Schedule.receivedWords (ddhOTSchedule (F.Carrier d)) (ddhOTMessageEncodings F d)
          (r_ddh ⟨1, mem_subCoalition.2 (Finset.mem_singleton_self 1)⟩) ++
        [encProd encBits encBits pair] := by
    rw [hmot_recv]
    refine (Schedule.receivedWords_append
      (sc₁ := (ddhOTSchedule (F.Carrier d)).map (Round.embed (Function.Embedding.refl (Fin 2))))
      (Schedule.MessageEncodings.embed _ _ _) _ _ _).trans ?_
    refine congrArg (· ++ [encProd encBits encBits pair]) ?_
    exact Schedule.receivedWords_pushRestrict (Function.Embedding.refl (Fin 2))
      (subCoalition (Function.Embedding.refl (Fin 2)) {1})
      ⟨1, mem_subCoalition.2 (Finset.mem_singleton_self 1)⟩ 1 rfl _ _ r_ddh
  have hlen2 := length_ddhOT_receivedWords F d
    (r_ddh ⟨1, mem_subCoalition.2 (Finset.mem_singleton_self 1)⟩)
  generalize Schedule.receivedWords (ddhOTSchedule (F.Carrier d)) (ddhOTMessageEncodings F d)
    (r_ddh ⟨1, mem_subCoalition.2 (Finset.mem_singleton_self 1)⟩) = lddh at hlen2 h2
  rcases lddh with _ | ⟨w₁, _ | ⟨w₂, _ | _⟩⟩
  · simp at hlen2
  · simp at hlen2
  · refine ⟨w₁, w₂, by
      rw [h1, h2]
      rfl⟩
  · simp at hlen2

private lemma zeroKDFOut_kdfDDH_andGate (family' : List Bool → List Bool → List Bool)
    {Fn : Type} (Gs : Scheme Fn) (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool)
    (c : ℕ → Params Gs) (n : ℕ) (d : F.Desc) (hc : (c n).evaluatorLen = 1)
    (rMsg : (Round.message (spec := noOracleSpec) 0 1 Message).Received 1)
    (r_ddh : (s : subCoalition (Function.Embedding.refl (Fin 2))
        (subCoalition (Function.Embedding.refl (Fin 2)) {1})) →
      (ddhOTSchedule (F.Carrier d)).Received s.val)
    (pair : List Bool × List Bool)
    (r_mot : (s : subCoalition (Function.Embedding.refl (Fin 2))
        (subCoalition (Function.Embedding.refl (Fin 2)) {1})) →
      (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) (List Bool))).Received s.val)
    (hmot_recv : r_mot ⟨1, mem_subCoalition.2 (Finset.mem_singleton_self 1)⟩ =
      Schedule.Received.append
        (pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2))
          (subCoalition (Function.Embedding.refl (Fin 2)) {1})
          (ddhOTSchedule (F.Carrier d)) r_ddh
          ⟨1, mem_subCoalition.2 (Finset.mem_singleton_self 1)⟩)
        ((fun _ => pair), ()))
    (rOut : (Round.message (spec := noOracleSpec) 1 0 (List Bool)).Received 1)
    (r_seq : (s : subCoalition (Function.Embedding.refl (Fin 2)) {1}) →
      Schedule.Received
        (Schedule.compose (fun _ => Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
          (maskedOTSchedule (F.Carrier d) (List Bool)))
          (seqBatchOTSchedule (c n).evaluatorLen (List Bool))) s.val)
    (hr_seq : r_seq ⟨1, mem_subCoalition.2 (Finset.mem_singleton_self 1)⟩ ≍
      Schedule.Received.append (sc₂ := ([] : Schedule 2 noOracleSpec))
        (pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2))
          (subCoalition (Function.Embedding.refl (Fin 2)) {1})
          (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
            (maskedOTSchedule (F.Carrier d) (List Bool)))
          r_mot ⟨1, mem_subCoalition.2 (Finset.mem_singleton_self 1)⟩)
        ()) :
    zeroKDFOut family'
      (Schedule.receivedWords (i := (1 : Fin 2)) ((kdfDDHProbFamily Gs F H c).sc n d)
        (kdfDDHProbMessageEncodings Gs F H c n d)
        (rMsg, Schedule.Received.append
          (pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) {1} _
            r_seq ⟨1, Finset.mem_singleton_self 1⟩)
          (rOut, ()))) =
      evaluatorOutput (PointPermute.scheme family') (rMsg rfl) (fun _ : Fin 1 => pair.2) := by
  obtain ⟨w₁, w₂, hw⟩ := receivedWords_kdfDDH_andGate_one Gs F H c n d hc rMsg r_ddh pair r_mot
    hmot_recv rOut r_seq hr_seq
  rw [hw]
  dsimp only [zeroKDFOut]
  simp only [List.headD_cons, List.drop_succ_cons, List.drop_zero,
    zeroKDFMsgDec.decode_enc, Decoder.decode_enc]

private lemma mem_support_realJoint_maskedOT {G M : Type} (mask unmask : G → M → M)
    (pads : ProbComp (G × G)) {sc₂ : Schedule 2 noOracleSpec} {Coins₂ : Fin 2 → Type}
    (Sub : Protocol 2 noOracleSpec sc₂ ((otSpec G).Query ()) Coins₂ ((otSpec G).Answer ()))
    (J : Finset (Fin 2)) (h1 : (1 : Fin 2) ∈ J) (x : (i : Fin 2) → OTIn M i) {r}
    (hr : r ∈ (((maskedOT mask unmask pads).compose fun _ => Sub).realJoint
        noOracleWorld J x).support) :
    ∃ (c_mot : G × G)
      (r_ddh : (s : subCoalition (Function.Embedding.refl (Fin 2)) J) → sc₂.Received s.val),
      (r.1 ⟨1, h1⟩).received =
        Schedule.Received.append
          (pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) J sc₂ r_ddh ⟨1, h1⟩)
          ((fun _ => maskedOTMsg mask (x 0) c_mot), ()) := by
  rw [Protocol.realJoint_compose_eq_kernelRun, PMF.mem_support_bind_iff] at hr
  rcases hr with ⟨c, -, hr⟩
  rw [PMF.mem_support_map_iff] at hr
  rcases hr with ⟨a, ha, rfl⟩
  dsimp only [maskedOT] at ha ⊢
  rw [kernelRun.eq_3] at ha
  dsimp only at ha
  rw [PMF.mem_support_bind_iff] at ha
  rcases ha with ⟨r_ddh, -, ha⟩
  rw [kernelRun.eq_2] at ha
  dsimp only at ha
  rw [PMF.mem_support_map_iff] at ha
  rcases ha with ⟨a', ha', rfl⟩
  rw [kernelRun.eq_1, PMF.pure_map, PMF.mem_support_pure_iff] at ha'
  subst ha'
  refine ⟨c 0, fun s => (r_ddh.1 s).received, rfl⟩

private lemma realGame_support_zeroKDFEnv (F : PrimeOrderGroupFamily)
    (family : List Bool → List Bool → List Bool) {n : ℕ} (hn : 0 < n) (b : Bool) (d : F.Desc)
    {r}
    (hr : r ∈ (((kdfDDHProbFamily (PointPermute.scheme family) F (zeroKDF n F)
        (fun _ => andGateParams family)).protocol n d).realJoint noOracleWorld {1}
        (Fin.cases (motive := fun i => Input (andGateParams family) i)
          (fun _ => b) (fun _ _ => false))).support) :
    zeroKDFOut family (kdfDDHProbViewWords (PointPermute.scheme family) F (zeroKDF n F)
      (fun _ => andGateParams family) n d 1 (r.1 ⟨1, Finset.mem_singleton_self 1⟩)).received =
      [b] := by
  dsimp only [kdfDDHProbFamily] at hr
  rw [Protocol.realJoint_compose_eq_kernelRun] at hr
  simp only [protocol, eval_pi_sampleCoins, kernelRun] at hr
  supp_cases hr with ⟨_, ⟨coins, hcoins, rfl⟩, _, ⟨_, ⟨v_ot, hv_ot, _, rfl, rfl⟩, rfl⟩, rfl⟩
  rw [Protocol.realJoint_compose_eq_kernelRun, seqBatchOT, ProbComp.eval_pi_pure,
    PMF.pure_bind] at hv_ot
  supp_cases hv_ot
  rcases mem_support_kernelRun_seqOTSteps_one _ _ _ _ _ ‹_ ∈ (kernelRun _ _ _ _).support› with
    ⟨r_mot, hr_mot, rfl⟩
  rcases mem_support_realJoint_maskedOT (F.kdfMask (zeroKDF n F) d) (F.kdfMask (zeroKDF n F) d)
    (F.kdfPadsProb n d) (F.ddhOTProbProtocol n d)
    (subCoalition (Function.Embedding.refl (Fin 2)) {1})
    (mem_subCoalition.2 (Finset.mem_singleton_self 1)) _ hr_mot with ⟨c_mot, r_ddh, hmot_recv⟩
  rw [kdfDDHProbViewWords_received]
  refine Eq.trans (zeroKDFOut_kdfDDH_andGate family (PointPermute.scheme family) F
    (zeroKDF n F) (fun _ => andGateParams family) n d rfl _ r_ddh _
    (fun s => (r_mot.1 s).received) hmot_recv _ _ HEq.rfl) ?_
  simp only [Round.deliverMessage_apply, coinTuple, Fin.cases_zero, batchOTQueryAt, transferQuery,
    maskedOTMsg]
  have hcoins_len : coins.length = (PointPermute.scheme family).coins n andGateCircuit :=
    BitString.mem_support_uniformList_iff.mp hcoins
  have hlen : (garblerOffer (PointPermute.scheme family) n (andGateParams family) coins
      ⟨0, Nat.zero_lt_one⟩ true).length = n + 2 := by
    have hmem :=
      (PointPermute.scheme family).mem_support_eval_garble_iff.mpr ⟨coins, hcoins_len, rfl⟩
    exact (BitString.length_listRow _ _ _).trans ((hasTokenLength_andGateCircuit family n _ hmem) ▸
      Nat.mul_div_cancel_left (n + 2) (by simp [PointPermute.scheme, andGateCircuit]))
  have hdec : (fun _ : Fin 1 => F.kdfMask (zeroKDF n F) d c_mot.2
      (garblerOffer (PointPermute.scheme family) n (andGateParams family) coins
        ⟨0, Nat.zero_lt_one⟩ true)) =
      fun j : Fin 1 => garblerOffer (PointPermute.scheme family) n (andGateParams family) coins
        j true := by
    funext j
    have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt)
    rw [hj]
    exact kdfMask_zeroKDF F d n c_mot.2 _ hlen
  have hrun := runOutput_eq (G := PointPermute.scheme family) rfl
    (PointPermute.scheme_isValid family).correct hn (andGateParams family)
    (Fin.cases (motive := fun i => Input (andGateParams family) i)
      (fun _ => b) (fun _ _ => true)) hcoins_len
  have hev : (PointPermute.scheme family).ev (andGateParams family).fn
      (circuitInput (Fin.cases (motive := fun i => Input (andGateParams family) i)
        (fun _ => b) (fun _ _ => true))) = [b] := by
    have hci : circuitInput (Fin.cases (motive := fun i => Input (andGateParams family) i)
        (fun _ => b) (fun _ _ => true)) = [b, true] := by
      simp only [circuitInput, andGateParams, andGateCircuit, PointPermute.scheme,
        Params.evaluatorLen]
      rfl
    rw [hci]
    dsimp only [PointPermute.scheme, andGateParams, andGateCircuit]
    cases b <;> decide
  rw [runOutput, hev] at hrun
  change evaluatorOutput (PointPermute.scheme family)
      (garblerMessage (PointPermute.scheme family) n (andGateParams family) (fun _ => b) coins)
      (fun _ : Fin 1 => F.kdfMask (zeroKDF n F) d c_mot.2
        (garblerOffer (PointPermute.scheme family) n (andGateParams family) coins
          ⟨0, Nat.zero_lt_one⟩ true)) = [b]
  rw [hdec]
  exact hrun

private lemma computableInPolyTime_zeroKDFOut
    {family : List Bool → List Bool → List Bool}
    (hf : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits) :
    ComputableInPolyTime (zeroKDFOut family) (encList encBits) encBits := by
  have heff := PointPermute.scheme_isEfficient hf
  have hhead : ComputableInPolyTime (fun w : List (List Bool) => w.headD [])
      (encList encBits) encBits := by realize_ppt
  have hdrop3 : ComputableInPolyTime (fun w : List (List Bool) => (w.drop 3).headD [])
      (encList encBits) encBits := by realize_ppt
  have hmsg := zeroKDFMsgDec.computableInPolyTime.comp hhead
  have hpair := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime.comp hdrop3
  have hfn := encMessage_fn_polyTime hmsg
  have hlab := encMessage_labels_polyTime hmsg
  have hdecInfo := encMessage_decInfo_polyTime hmsg
  have hflat : ComputableInPolyTime
      (fun p : List (List Bool) × List Bool => (p.1 ++ [p.2]).flatten)
      (encProd (encList encBits) encBits) encBits := by realize_ppt
  have heval := heff.evalGarbled.comp (hfn.prod (hflat.comp (hlab.prod hpair.snd')))
  have hdec := heff.decode.comp (hdecInfo.prod heval)
  have hopt : ComputableInPolyTime (fun o : Option (List Bool) => o.getD [])
      (encSilentOption encBits) encBits := by realize_ppt
  have heq : (fun w : List (List Bool) =>
      ((PointPermute.scheme family).decode (zeroKDFMsgDec.decode (w.headD [])).decInfo
        ((PointPermute.scheme family).evalGarbled (zeroKDFMsgDec.decode (w.headD [])).fn
          ((zeroKDFMsgDec.decode (w.headD [])).labels ++
            [((Decoder.pair Decoder.bits Decoder.bits).decode ((w.drop 3).headD [])).2]).flatten
          )).getD []) =
      zeroKDFOut family := by
    funext w
    dsimp only [zeroKDFOut, evaluatorOutput]
    congr 3
  exact heq ▸ hopt.comp hdec

private lemma plainYao_andChoose_isPPT {Fn : Type} (Gs : Scheme Fn)
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (c₀ : Params Gs)
    (hg : c₀.garblerLen = 1) (he : c₀.evaluatorLen = 1) :
    IsPPTOn (encProd encUnary (kdfDDHProbEncoding Gs F H (fun _ => c₀)).desc)
      (encProd (encDPi (kdfDDHProbEncoding Gs F H (fun _ => c₀)).input.enc) encBits)
      (fun (n, d) =>
        (fun ch : InputChoice (kdfDDHProbFamily Gs F H (fun _ => c₀)) n d =>
          ((fun i => (kdfDDHProbEncoding Gs F H (fun _ => c₀)).input.rep n d i (ch.inputs i)),
            ch.state)) <$>
          ((fun b : Bool =>
            (⟨Fin.cases (motive := fun i => Input c₀ i)
              (fun _ => b) (fun _ _ => false), [b]⟩ :
              InputChoice (kdfDDHProbFamily Gs F H (fun _ => c₀)) n d)) <$>
            ProbComp.uniform Bool)) := by
  have hunif : IsPPTOn (encProd encUnary (kdfDDHProbEncoding Gs F H (fun _ => c₀)).desc) encBool
      (fun _ => ProbComp.uniform Bool) :=
    isPPTOn_uniform_bool _
  have hdet : ComputableInPolyTime
      (fun b : Bool => (fun i : Fin 2 =>
        (Fin.cases (motive := fun i => (kdfDDHProbEncoding Gs F H (fun _ => c₀)).input.Rep i)
          [b] (fun _ => [false]) i), [b]))
      encBool (encProd (encDPi (kdfDDHProbEncoding Gs F H (fun _ => c₀)).input.enc) encBits) :=
    ComputableInPolyTime.of_finite _
  refine (hunif.map hdet).congr fun ⟨k, _⟩ => ?_
  simp only [ProbComp.eval_map, ProbComp.eval_uniform, PMF.map_comp,
    kdfDDHProbEncoding, inputEncoding]
  refine congrArg (PMF.map · (Probability.PMF.uniformOfFintype Bool)) (funext fun b => ?_)
  refine Prod.ext (funext fun i => ?_) rfl
  fin_cases i
  · change [b] = List.ofFn (fun _ : Fin c₀.garblerLen => b)
    rw [List.ofFn_congr hg]
    simp [List.ofFn_succ, List.ofFn_zero]
  · change [false] = List.ofFn (fun _ : Fin c₀.evaluatorLen => false)
    rw [List.ofFn_congr he]
    simp [List.ofFn_succ, List.ofFn_zero]

private lemma plainYao_andGuess_isPPT {Fn : Type} (Gs : Scheme Fn)
    (F : PrimeOrderGroupFamily) (H : F.Desc × List Bool → List Bool) (c : ℕ → Params Gs)
    {I : Finset (Fin 2)} (h1 : (1 : Fin 2) ∈ I)
    {outFn : List (List Bool) → List Bool}
    (hout : ComputableInPolyTime outFn (encList encBits) encBits) :
    IsPPTOn (encGuessInput (I := I) (kdfDDHProbEncoding Gs F H c)) encBool
      (fun y =>
        let words := (kdfDDHProbViewWords Gs F H c y.secParam y.desc 1
          (y.views ⟨1, h1⟩)).received
        pure ((outFn words).headD false == y.state.headD false)) := by
  let E := kdfDDHProbEncoding Gs F H c
  have hv := E.view.encCoalition_apply_polyTime
    (encGuessInput_views_polyTime (I := I) E .id') ⟨1, h1⟩
  have hrecv := encPlainViewWords_received_polyTime hv
  have hheadBool :
      ComputableInPolyTime (fun xs : List Bool => xs.headD false) encBits encBool := by
    realize_ppt
  have houtBit := hheadBool.comp (hout.comp hrecv)
  have hstBit := hheadBool.comp (encGuessInput_state_polyTime (I := I) E .id')
  have hbeq : ComputableInPolyTime (fun p : Bool × Bool => p.1 == p.2)
      (encProd encBool encBool) encBool :=
    ComputableInPolyTime.of_finite _
  exact (hbeq.comp (houtBit.prod hstBit)).isPPTOn

/-- Distinguishing environment against `kdfDDHProbFamily` with degenerate `zeroKDF n F` on
`andGateCircuit`: samples a hidden uniform bit `b` for the garbler (fixing evaluator input
`false`), extracts the unmasked evaluator key-token pair from transfer `0` of the evaluator's
received transcript, evaluates the garbled AND gate on `(b, true)` to recover `b`, and tests
equality with the saved bit. -/
noncomputable def zeroKDFEnv (F : PrimeOrderGroupFamily)
    (family : List Bool → List Bool → List Bool) (n : ℕ) :
    Environment (kdfDDHProbFamily (PointPermute.scheme family) F (zeroKDF n F)
      (fun _ => andGateParams family)) {1} where
  choose _ _ :=
    (fun b : Bool => ⟨Fin.cases (motive := fun i => Input (andGateParams family) i)
      (fun _ => b) (fun _ _ => false), [b]⟩) <$> ProbComp.uniform Bool
  guess k d st r :=
    let words := (kdfDDHProbViewWords (PointPermute.scheme family) F (zeroKDF n F)
      (fun _ => andGateParams family) k d 1 (r.1 ⟨1, Finset.mem_singleton_self 1⟩)).received
    pure ((zeroKDFOut family words).headD false == st.headD false)

/-- `zeroKDFEnv F family n` is uniform strict PPT for `kdfDDHProbEncoding` whenever `family` is
computable in polynomial time. -/
theorem isPPT_zeroKDFEnv (F : PrimeOrderGroupFamily)
    {family : List Bool → List Bool → List Bool}
    (hf : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (n : ℕ) :
    (zeroKDFEnv F family n).IsPPT
      (kdfDDHProbEncoding (PointPermute.scheme family) F (zeroKDF n F)
        (fun _ => andGateParams family)) :=
  ⟨plainYao_andChoose_isPPT (PointPermute.scheme family) F (zeroKDF n F)
      (andGateParams family) rfl rfl,
   plainYao_andGuess_isPPT (PointPermute.scheme family) F (zeroKDF n F)
      (fun _ => andGateParams family) (Finset.mem_singleton_self 1)
      (computableInPolyTime_zeroKDFOut hf)⟩

/-- In the real game of `kdfDDHProbFamily` with `zeroKDF n F` at positive security parameter `n`,
`zeroKDFEnv F family n` always recovers the garbler's hidden bit (`PMF.pure true`). -/
theorem realGame_zeroKDFEnv_eq_pure_true (F : PrimeOrderGroupFamily)
    (family : List Bool → List Bool → List Bool) (setup : ℕ → PMF F.Desc)
    {n : ℕ} (hn : 0 < n) :
    (kdfDDHProbFamily (PointPermute.scheme family) F (zeroKDF n F)
        (fun _ => andGateParams family)).realGame
      (fun _ _ => noOracleWorld) setup {1} (zeroKDFEnv F family n) n = PMF.pure true := by
  simp only [ProtocolFamily.realGame, zeroKDFEnv, ProbComp.eval_pure, ProbComp.eval_uniform,
    pmf_norm]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun d _ => ?_).trans (PMF.bind_const _ _)
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun b _ => ?_).trans (PMF.bind_const _ _)
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_).trans (PMF.bind_const _ _)
  have hs := realGame_support_zeroKDFEnv F family hn b d hr
  refine congrArg PMF.pure ?_
  rw [hs]
  cases b <;> rfl

/-- In the ideal game with any simulator `S`, because `AND(b, false) = false` hides `b` from the
corrupted evaluator, `zeroKDFEnv F family n` succeeds with fair-coin distribution
`PMF.uniformOfFintype Bool`. -/
theorem idealGame_zeroKDFEnv_eq_uniformBool (F : PrimeOrderGroupFamily)
    (family : List Bool → List Bool → List Bool) (setup : ℕ → PMF F.Desc) (n : ℕ)
    (S : SimulatorFamily (kdfDDHProbFamily (PointPermute.scheme family) F (zeroKDF n F)
      (fun _ => andGateParams family)) {1}) :
    (kdfDDHProbFamily (PointPermute.scheme family) F (zeroKDF n F)
        (fun _ => andGateParams family)).idealGame
      (fun _ _ => functionality (PointPermute.scheme family) (andGateParams family))
      setup {1} S (zeroKDFEnv F family n) n =
      Probability.PMF.uniformOfFintype Bool := by
  let q0 : (i : Fin 2) → Input (andGateParams family) i :=
    Fin.cases (motive := fun i => Input (andGateParams family) i)
      (fun _ => false) (fun _ _ => false)
  let a0 : (i : Fin 2) → List Bool := fun _ => [false]
  have hsim : ∀ (d : F.Desc) (b : Bool),
      S n d (({1} : Finset (Fin 2)).restrict
        (Fin.cases (motive := fun i => Input (andGateParams family) i)
          (fun _ => b) (fun _ _ => false)))
        (({1} : Finset (Fin 2)).restrict
          (fun _ => (PointPermute.scheme family).ev (andGateParams family).fn
            (circuitInput (Fin.cases (motive := fun i => Input (andGateParams family) i)
              (fun _ => b) (fun _ _ => false))))) =
      S n d (({1} : Finset (Fin 2)).restrict q0) (({1} : Finset (Fin 2)).restrict a0) := by
    intro d b
    have hq : ({1} : Finset (Fin 2)).restrict
        (Fin.cases (motive := fun i => Input (andGateParams family) i)
          (fun _ => b) (fun _ _ => false)) = ({1} : Finset (Fin 2)).restrict q0 := by
      funext ⟨iv, hiv⟩
      obtain rfl := Finset.mem_singleton.mp hiv
      rfl
    have ha : (fun _ : Fin 2 => (PointPermute.scheme family).ev (andGateParams family).fn
        (circuitInput (Fin.cases (motive := fun i => Input (andGateParams family) i)
          (fun _ => b) (fun _ _ => false)))) = a0 := by
      funext _
      have hci : circuitInput (Fin.cases (motive := fun i => Input (andGateParams family) i)
          (fun _ => b) (fun _ _ => false)) = [b, false] := by
        simp only [circuitInput, andGateParams, andGateCircuit, PointPermute.scheme,
          Params.evaluatorLen]
        rfl
      rw [hci]
      dsimp only [PointPermute.scheme, andGateParams, andGateCircuit, a0]
      cases b <;> decide
    rw [hq, ha]
  simp only [ProtocolFamily.idealGame, eval_idealJoint, functionality,
    Functionality.ofDeterministic, zeroKDFEnv, ProbComp.eval_pure, ProbComp.eval_uniform,
    pmf_norm, List.headD_cons]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun d _ => ?_).trans (PMF.bind_const _ _)
  simp_rw [hsim d]
  have hswap := Game.uniform_bool_bind_map_beq_const
    ((ProbComp.eval (S n d (({1} : Finset (Fin 2)).restrict q0)
      (({1} : Finset (Fin 2)).restrict a0))).map fun views =>
      (zeroKDFOut family (kdfDDHProbViewWords (PointPermute.scheme family) F (zeroKDF n F)
        (fun _ => andGateParams family) n d 1 (views ⟨1, Finset.mem_singleton_self 1⟩)).received
        ).headD false)
  simpa only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def] using hswap

/-- **Concrete KDF-necessity separation for `kdfDDHProbFamily` (arbitrary resource class):**
when the key-derivation function is replaced by `zeroKDF n F` (`n > 0`), no simulator achieves
concrete security bound `ε n r < 2⁻¹` for any admissibility predicate `Within` covering
`zeroKDFEnv F family n`. -/
theorem not_semiHonestWithin_kdfDDHProbFamily_zeroKDF (F : PrimeOrderGroupFamily)
    (family : List Bool → List Bool → List Bool) (setup : ℕ → PMF F.Desc)
    {n : ℕ} (hn : 0 < n) {Resource : Type*}
    {Within : ℕ → Resource → Environment (kdfDDHProbFamily (PointPermute.scheme family) F
      (zeroKDF n F) (fun _ => andGateParams family)) {1} → Prop}
    {ε : ℕ → Resource → NNReal} {r : Resource}
    (hw : Within n r (zeroKDFEnv F family n)) (hlt : ε n r < 2⁻¹) :
    ¬ (kdfDDHProbFamily (PointPermute.scheme family) F (zeroKDF n F)
        (fun _ => andGateParams family)).SemiHonestWithin
      (fun _ _ => noOracleWorld)
      (fun _ _ => functionality (PointPermute.scheme family) (andGateParams family))
      setup {1}
      (kdfDDHProbEncoding (PointPermute.scheme family) F (zeroKDF n F)
        (fun _ => andGateParams family))
      Within ε := by
  rintro ⟨S, _, hind⟩
  have hadv := hind n r (zeroKDFEnv F family n) hw
  rw [realGame_zeroKDFEnv_eq_pure_true F family setup hn,
    idealGame_zeroKDFEnv_eq_uniformBool F family setup n S,
    Game.advantage_pure_true_uniformBool] at hadv
  exact not_lt_of_ge hadv hlt

/-- **Finite-control KDF-necessity separation for `kdfDDHProbFamily`:** whenever `family` is
polynomial-time computable, replacing the KDF by `zeroKDF n F` (`n > 0`) violates
`SemiHonestWithin` under `WithinPlainYaoEnvControl` for every bound satisfying `ε n B < 2⁻¹`
across polynomial stage-1 profiles. -/
theorem not_semiHonestWithin_kdfDDHProbFamily_zeroKDF_control (F : PrimeOrderGroupFamily)
    {family : List Bool → List Bool → List Bool}
    (hf : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (setup : ℕ → PMF F.Desc) {n : ℕ} (hn : 0 < n)
    {ε : ℕ → PlainYaoEnvControlProfile → NNReal}
    (hlt : ∀ B : PlainYaoEnvControlProfile, PolynomiallyBounded B.choose.profile → ε n B < 2⁻¹) :
    ¬ (kdfDDHProbFamily (PointPermute.scheme family) F (zeroKDF n F)
        (fun _ => andGateParams family)).SemiHonestWithin
      (fun _ _ => noOracleWorld)
      (fun _ _ => functionality (PointPermute.scheme family) (andGateParams family))
      setup {1}
      (kdfDDHProbEncoding (PointPermute.scheme family) F (zeroKDF n F)
        (fun _ => andGateParams family))
      (WithinPlainYaoEnvControl F (zeroKDF n F) (fun _ => andGateParams family)) ε := by
  obtain ⟨B, hBpoly, hB⟩ := exists_withinPlainYaoEnvControl_of_isPPT (isPPT_zeroKDFEnv F hf n)
  exact not_semiHonestWithin_kdfDDHProbFamily_zeroKDF F family setup hn (hB n) (hlt B hBpoly)

end WeakPrimitiveSeparations

end Cslib.Crypto.Protocols.MPC.Yao
