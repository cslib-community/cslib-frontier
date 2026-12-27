/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.DynWordRealize
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.SimWord.Growth
import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.SimWord.PPT
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Execution-Capped UC Emulation for Dynamic Multi-Session String OT over Bit OT

`StringOT.DynWordRealize` emulates both the word-state dynamic multi-session fixed-length string-OT
ideal endpoint `composeDynWord (dynStringOTForward SID) (fotFixedLen len).toProtocol` and the
function-state multi-session ideal functionality `((fotFixedLen len).multiSession SID).toProtocol`
by `dynStringOTWordProtocol SID len` directly over nested dynamic-SID 1-out-of-2 bit OT
(`fot Bool`), using the source profile `dynStringOTSource` (`dynComposeSource`). That source profile
couples environment admission to the adversary (via `Computational.AdversaryCap`) and requires
separate polynomial call budgets (`Adversary.PolyBounded` and `Environment.PolyBounded`), and
`DynWordRealize` exposes only existential `EmulatesOn` statements into
`Computational.Profile.execCut` without designated witnesses or closed-execution PPT laws
(`#10521`, `#1212`).

This module introduces the adversary- and simulator-independent source profile
`dynStringOTExecCutSource`, pairs it with the `Computational.Profile.execCut` targets
`dynStringOTExecCutTarget` and `dynStringOTMultiExecCutTarget`, proves premise-minimal
`Computational.ExecCap` and simulator request-cost bounds under `Cslib.PolynomiallyBounded len`
alone, supplies designated dummy and general-adversary `Computational.Witness` and
`Computational.EmulatesOn` theorems for both ideal endpoints, and certifies uniform closed
strict-PPT output laws (`IsPPT encBool`) for the untruncated executions.

## Where the caps come from

* **Ideal `ProtocolCap` (under `Cslib.PolynomiallyBounded len` alone).** Every reachable state of
  `fotFixedLen len` maintains `msgLen = len κ` and `len κ`-bit sender messages, so every routed
  reply of `composeDynWord (dynStringOTForward SID) (fotFixedLen len).toProtocol` fits in
  `len κ + 14` bits and every routed reply of `((fotFixedLen len).multiSession SID).toProtocol`
  fits in `len κ + 12` bits independently of query length, session ID, adversary, simulator, or
  environment. Majorizing `len κ ≤ c * (κ + 1) ^ d` discharges `Computational.ProtocolCap` via
  `RepliesFitOn.of_inv` with no `ComputableInPolyTime len`, `AdversaryRequestCostBounded`, or
  environment cost premise. Conversely, `Cslib.PolynomiallyBounded len` is sharp because a
  constant-cost interactive run delivers a `len κ`-bit string.
* **`AdversaryCap` and `dynStringOTExecCutSource`.** Because strict-PPT certificates bound replies
  only relative to request and state lengths, an environment feeding replies back as queries can
  double reply lengths per round (violating `AdversaryCap`). `dynStringOTExecCutSource` therefore
  requires a polynomial-time computable unary bound on the environment's total
  `WordInterface.requestCost` (strictly a condition on `Z`, with no `Environment.PolyBounded`) and
  retains only `AdversaryRequestCostBounded` on adversaries (neither `SteadyAdversaryAdmissible`
  nor `Adversary.PolyBounded`). `Machine.IsPPTFamily.replyCapOn_of_cost` then discharges
  `AdversaryCap` for every strict-PPT adversary or simulator.
* **Real `ExecCap` and simulator request cost (under `Cslib.PolynomiallyBounded len` alone).**
  `dynStringOTWordProtocol_isReplyBounded` gives global reply bounds on the real protocol, so
  `execCap_dynStringOTWordProtocol_of_cost` requires only `Cslib.PolynomiallyBounded len`,
  `Adversary.IsPPT`, and the environment cost bound (no `ComputableInPolyTime len` or
  `AdversaryRequestCostBounded A`). Likewise
  `adversaryRequestCostBounded_dynHybridSimWord_stringOTSimWord` holds under
  `Cslib.PolynomiallyBounded len` alone.
* **Asymptotic closeness without `PolyBounded`.** `AdversaryCap` yields `Environment.IsPPT` for
  `absorbAdversary C A Z` via `Environment.IsPPT.absorbAdversary_of_reachable`, and
  `Computational.exists_polyRuntimeSchedule` feeds it into `dynStringOTWord_concreteWitness_runtime`
  and `dynStringOTWord_multiSession_concreteWitness_runtime` against `dummyAdversary`.

## Model boundary

Every result is an intermediate step toward `#1212`, neither `Computational.Realizes` nor
`Computational.BoundedEmulation`, in this library's pull-based, fixed-two-party, depth-1
dynamic-SID (nested once over `stringOTWordProtocol`'s inner `ℕ`-indexed `fot Bool` sessions),
static-corruption (`C : Finset (Fin 2)`), uniform strict-PPT word-port UC model with zero
computational hardness assumptions. No equivalence with interactive Turing machine UC
[Canetti2020] is claimed. Remaining restrictions:

* **Inline authenticated `0 → 1` channel (`#1212`) and `Unit` outer network port:** inherited from
  `stringOTHybrid` and `dynStringOTForward`; ciphertext delivery is modeled inline on `StringOTNetQ`
  rather than factored over `fauth`, and the outer network port is `Unit` rather than `Empty`.
* **Adversaries (`#5293`):** `dynStringOTExecCutSource` restricts general adversaries to
  `AdversaryRequestCostBounded` (strictly weaker than `SteadyAdversaryAdmissible` and
  `dynStringOTSource`); `execCap_dynStringOTWordProtocol_of_cost`,
  `isPPT_real_exec_dynStringOTWord_execCut`, and
  `isPPT_multiIdeal_exec_dynStringOTWord_execCut_of_not_corruptReceiver` require only
  `Adversary.IsPPT`.
* **Environments (`#10521`):** `dynStringOTExecCutSource` requires a uniform polynomial-time
  computable unary bound on `Z`'s total `WordInterface.requestCost` over all oracle replies,
  excluding iterative reply-feedback environments.
* **Length schedule `len`:** `adversaryRequestCostBounded_dynHybridSimWord_stringOTSimWord` and
  all three `execCap_*_of_cost` theorems require only `Cslib.PolynomiallyBounded len`. The
  witnesses, `EmulatesOn`, and closed-execution `IsPPT` theorems require
  `ComputableInPolyTime len encUnary encUnary`.
* **Closed ideal execution laws:** `isPPT_ideal_exec_dynStringOTWord_execCut` and
  `isPPT_real_exec_dynStringOTWord_execCut` cover all four static corruption sets
  `C ∈ {∅, {0}, {1}, {0, 1}}`. For the function-state `((fotFixedLen len).multiSession SID)`
  (whose state `SID → Option FixedLenOTState` carries no `WordCodec` for infinite `SID`),
  `isPPT_multiIdeal_exec_dynStringOTWord_execCut_of_not_corruptReceiver` transfers `IsPPT encBool`
  across the exact `0`-error regime `(0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∉ C`.
* **Auxiliary input:** `Computational.Close` quantifies over uniform strict-PPT samplers
  (`IsPPTOn encUnary encBits`) rather than non-uniform advice.

## Main definitions

* `Cslib.Crypto.Protocols.UC.dynStringOTExecCutSource`: adversary- and simulator-independent source
  profile requiring `AdversaryRequestCostBounded` on adversaries and a polynomial-time unary
  `WordInterface.requestCost` bound on environments.
* `Cslib.Crypto.Protocols.UC.dynStringOTExecCutTarget`,
  `Cslib.Crypto.Protocols.UC.dynStringOTMultiExecCutTarget`: `Computational.Profile.execCut`
  targets for the word-state and `IdealFunctionality.multiSession` ideal endpoints.

## Main results

* `Cslib.Crypto.Protocols.UC.dynStringOTExecCutSource_eligible_dummy`: `dummyAdversary` eligibility.
* `Cslib.Crypto.Protocols.UC.adversaryRequestCostBounded_dynHybridSimWord_stringOTSimWord`:
  request-cost bound for `dynHybridSimWord (stringOTSimWord len)` under
  `Cslib.PolynomiallyBounded len`.
* `Cslib.Crypto.Protocols.UC.execCap_dynStringOTIdeal_of_cost`,
  `Cslib.Crypto.Protocols.UC.execCap_dynStringOTMultiIdeal_of_cost`,
  `Cslib.Crypto.Protocols.UC.execCap_dynStringOTWordProtocol_of_cost`: ideal- and real-side
  `Computational.ExecCap` under `Cslib.PolynomiallyBounded len` alone.
* `Cslib.Crypto.Protocols.UC.dynStringOTWord_execCut_dummy_witness`,
  `Cslib.Crypto.Protocols.UC.dynStringOTWord_execCut_admissible_witness`,
  `Cslib.Crypto.Protocols.UC.dynStringOTWord_emulatesOn_execCut_admissible`: `Profile.execCut`
  witnesses and `Computational.EmulatesOn` for the word-state ideal endpoint.
* `Cslib.Crypto.Protocols.UC.dynStringOTWord_multiSession_execCut_dummy_witness`,
  `Cslib.Crypto.Protocols.UC.dynStringOTWord_multiSession_execCut_admissible_witness`,
  `Cslib.Crypto.Protocols.UC.dynStringOTWord_multiSession_emulatesOn_execCut_admissible`:
  `Profile.execCut` witnesses and `Computational.EmulatesOn` for
  `((fotFixedLen len).multiSession SID)`.
* `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_dynStringOTWord_execCut`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_dynStringOTWord_execCut`,
  `Cslib.Crypto.Protocols.UC.isPPT_multiIdeal_exec_dynStringOTWord_execCut_of_not_corruptReceiver`:
  uniform closed strict-PPT output laws for the untruncated executions.

## References

* [G. Brassard, C. Crépeau, J.-M. Robert,
  *All-or-Nothing Disclosure of Secrets*][BrassardCrepeauRobert1987] and
  [C. Crépeau, *Equivalence between Two Flavours of Oblivious Transfers*][Crepeau1988]:
  unconditional reductions from bit OT to string OT.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.1 (Theorem 22):
  UC realization and dynamic multi-session composition context, adapted here to this library's
  pull-based strict-PPT word-port framework.
* [R. Canetti, T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003], Section 3:
  multi-session extension `IdealFunctionality.multiSession`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Cslib.ForMathlib.List (upsertAssoc mem_upsertAssoc_cases)
open scoped NNReal

/-! ### 1. Execution-capped profiles -/

section Profiles

variable {SID : Type} {encSID : SID ↪ List Bool}

/-- Library definition (no cited definition): execution-capped source profile for
`dynStringOTWordProtocol SID len` over control port `control` (`#1212`, `#5293`, `#10521`). Uses
`dynStringOTRoutedNetPort dSID`, restricts adversaries to `AdversaryRequestCostBounded` (requiring
neither `SteadyAdversaryAdmissible.steady` nor `Adversary.PolyBounded`), and restricts environments
to those whose total `WordInterface.requestCost` on
`WordInterface.exec (dynStringOTPartyPort dSID) control` is bounded by a polynomial-time computable
unary function of `(1^κ, z)`, independently of the adversary, simulator, protocol, or corruption
set. -/
@[expose] noncomputable def dynStringOTExecCutSource {AdvQ AdvR : Type}
    (dSID : Decoder encSID) (control : WordPort AdvQ AdvR) :
    Computational.Profile 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (DynStringOTCompNetQ SID) DynStringOTCompNetR AdvQ AdvR where
  network := dynStringOTRoutedNetPort dSID
  adversary A := AdversaryRequestCostBounded (dynStringOTRoutedNetPort dSID) control A
  tester _ _ Z := ∃ B : ℕ × List Bool → ℕ,
    ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (dynStringOTPartyPort dSID) control).requestCost (Z κ z) (B (κ, z))

/-- Library definition (no cited definition): `Computational.Profile.execCut` target for the
strict-PPT word-state ideal endpoint
`composeDynWord (dynStringOTForward SID) (fotFixedLen len).toProtocol` at control port `control`
(`#1212`, `#10521`). -/
@[expose] noncomputable def dynStringOTExecCutTarget [DecidableEq SID] (dSID : Decoder encSID)
    (len : ℕ → ℕ) {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR) :
    Computational.Profile 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (DynNetQ SID Unit (RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor))
      (Unit ⊕ RoutedNetR (OTOutput (List Bool)) OTBackdoorReply) AdvQ AdvR :=
  Computational.Profile.execCut (dynStringOTPartyPort dSID) (dynStringOTIdealNetPort dSID)
    control (composeDynWord (dynStringOTForward SID) (fotFixedLen len).toProtocol)

/-- Library definition (no cited definition): `Computational.Profile.execCut` target for
`((fotFixedLen len).multiSession SID).toProtocol` at control port `control` (`#1212`, `#10521`). -/
@[expose] def dynStringOTMultiExecCutTarget [DecidableEq SID] (dSID : Decoder encSID)
    (len : ℕ → ℕ) {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR) :
    Computational.Profile 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (SubSessionBackdoor SID OTBackdoor) OTBackdoorReply AdvQ AdvR :=
  Computational.Profile.execCut (dynStringOTPartyPort dSID) (dynStringOTBackPort dSID)
    control ((fotFixedLen len).multiSession SID).toProtocol

/-- `dummyAdversary` is unconditionally eligible under `dynStringOTExecCutSource` at control port
`dynStringOTRoutedNetPort dSID`. -/
theorem dynStringOTExecCutSource_eligible_dummy (dSID : Decoder encSID) :
    let outer := dynStringOTRoutedNetPort dSID
    (dynStringOTExecCutSource dSID outer).Eligible outer (dummyAdversary 2 _ _) :=
  ⟨Adversary.isPPT_dummyAdversary 2 _, (steadyAdversaryAdmissible_dummy 2 _).requestCostBounded⟩

end Profiles

/-! ### 2. Simulator request-cost bound under `Cslib.PolynomiallyBounded len` -/

section SimRequestCost

variable {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}

omit [DecidableEq SID] in
private theorem isCostBounded_liftSubIdeal (dSID : Decoder encSID) {α : Type} (sid : SID)
    {prog : ProbOracleComp (netSpec (RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
      (RoutedNetR (OTOutput (List Bool)) OTBackdoorReply)) α} {B : ℕ}
    (h : OracleComp.IsCostBounded (WordInterface.net fotFixedLenIdealNetPort).requestCost prog B) :
    OracleComp.IsCostBounded
      (WordInterface.net (WordPort.sum (dynStringOTPartyPort dSID)
        (dynStringOTIdealNetPort dSID))).requestCost
      (liftDynSubNet (In := SubSessionInput SID (OTInput (List Bool)))
        (Out := OTOutput (List Bool)) (NetQ := Unit) (NetR := Unit) sid prog)
      (B * (2 * (encSID sid).length + 4)) := by
  refine (h.mul_of_le (cost' := Sum.elim (fun _ => 0) fun q =>
    (true :: true :: encProd encSID encBits
      (sid, fotFixedLenIdealNetPort.query q)).length + 1) ?_).interpret ?_
  · rintro (_ | q)
    · exact Nat.zero_le _
    · change (true :: true :: encProd encSID encBits
        (sid, fotFixedLenIdealNetPort.query q)).length + 1 ≤
          ((fotFixedLenIdealNetPort.query q).length + 1) * (2 * (encSID sid).length + 4)
      rw [Nat.succ_mul, Nat.mul_add]
      enc_len
  · rintro (_ | q)
    · exact .query _
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)

/-- `dynHybridSimWord (stringOTSimWord len)` satisfies `AdversaryRequestCostBounded` over
`(WordPort.sum (dynStringOTPartyPort dSID) (dynStringOTIdealNetPort dSID),
dynStringOTRoutedNetPort dSID)` whenever `len` is polynomially bounded (no `ComputableInPolyTime`
assumption on `len` is required). -/
theorem adversaryRequestCostBounded_dynHybridSimWord_stringOTSimWord (dSID : Decoder encSID)
    {len : ℕ → ℕ} (hlen : Cslib.PolynomiallyBounded len) :
    AdversaryRequestCostBounded
      (WordPort.sum (dynStringOTPartyPort dSID) (dynStringOTIdealNetPort dSID))
      (dynStringOTRoutedNetPort dSID)
      (dynHybridSimWord (SID := SID) (In := SubSessionInput SID (OTInput (List Bool)))
        (Out := OTOutput (List Bool)) (NetQ := Unit) (NetR := Unit) (stringOTSimWord len)) := by
  let p₁ := dynStringOTRoutedNetPort dSID
  let p₂ := WordPort.sum (dynStringOTPartyPort dSID) (dynStringOTIdealNetPort dSID)
  let qLen (w : List Bool) : ℕ := (p₁.query (p₁.queryDecoder.decode w)).length
  have hsec : PolyBounded
      (fun x : PPTParam 2 × List Bool => (encProd (encPPTParam 2) encBits x).length)
      (fun x => x.1.secParam) :=
    (ComputableInPolyTime.fst (encPPTParam 2) encBits).polyBounded_length.mono fun _ => by
      enc_len [encPPTParam_apply]
  have hlenP : PolyBounded
      (fun x : PPTParam 2 × List Bool => (encProd (encPPTParam 2) encBits x).length)
      (fun x => len x.1.secParam) := by
    growth_poly [hlen]
  have hqP : PolyBounded
      (fun x : PPTParam 2 × List Bool => (encProd (encPPTParam 2) encBits x).length)
      (fun x => qLen x.2) :=
    p₁.queryDecoder.computableInPolyTime.polyBounded_length.comp (g := Prod.snd)
      (ComputableInPolyTime.snd (encPPTParam 2) encBits).polyBounded_length
  refine ⟨fun p w => (3 * len p.secParam + 32) * (2 * qLen w + 4) + (qLen w + 1),
    by growth_poly, fun p w s => ?_⟩
  dsimp only [qLen]
  generalize p₁.queryDecoder.decode w = q
  rcases q with pq | ⟨⟩ | ⟨sid, sq⟩
  · exact (((OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)).bind
      fun _ => .pure _ 0).mono (Nat.le_add_left _ _)
  · exact (((OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)).bind
      fun _ => .pure _ 0).mono (Nat.le_add_left _ _)
  · have hsid : (encSID sid).length ≤ (p₁.query (.inr (.sub sid sq))).length := by
      change (encSID sid).length ≤
        (true :: true :: encProd encSID encBits (sid, stringOTRoutedNetPort.query sq)).length
      enc_len
    have hrun (st : StringOTSimWordState) :
        OracleComp.IsCostBounded (WordInterface.net p₂).requestCost
          (liftDynSubNet (In := SubSessionInput SID (OTInput (List Bool)))
            (Out := OTOutput (List Bool)) (NetQ := Unit) (NetR := Unit) sid
            (StringOTSimWord.Internal.simHandleWord len p.secParam p.corrupted sq st))
          ((3 * len p.secParam + 32) * (2 * (p₁.query (.inr (.sub sid sq))).length + 4) +
            ((p₁.query (.inr (.sub sid sq))).length + 1)) :=
      (isCostBounded_liftSubIdeal dSID sid
        (StringOTSimWord.Internal.isCostBounded_simHandleWord len p.secParam p.corrupted
          sq st)).mono
        ((Nat.mul_le_mul_left _ (by omega)).trans (Nat.le_add_right _ _))
    dsimp only [dynHybridSimWord, dynHybridSimWordMachine, stringOTSimWord, StateT.run]
    split <;>
      simpa only [ProbOracleComp.sample_pure, pure_bind, liftDynSubNet, OracleComp.interpret_map,
        Functor.map_map] using (OracleComp.isCostBounded_map_iff _ _ _).mpr (hrun _)

end SimRequestCost

/-! ### 3. Premise-minimal ideal and real `Computational.ExecCap` -/

section ExecutionCaps

variable {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}

private def OTLenInv (l : ℕ) (s : FixedLenOTState) : Prop :=
  s.msgLen = l ∧ ∀ m ∈ s.ot.senderMsgs, m.m₀.length = l ∧ m.m₁.length = l

private theorem otLenInv_input {l : ℕ} (i : Fin 2) (x : OTInput (List Bool))
    {s : FixedLenOTState} (hs : OTLenInv l s) :
    OTLenInv l (fotFixedLenInput i x s).2 ∧
      (fotFixedLenPartyPort.reply (fotFixedLenInput i x s).1).length ≤ l + 2 := by
  have hnone : (fotFixedLenPartyPort.reply none).length ≤ l + 2 := by
    rw [length_fotFixedLenPartyPort_reply]
    exact Nat.zero_le _
  dsimp only [fotFixedLenInput]
  by_cases hi : i = 0
  · simp only [hi, ↓reduceIte]
    cases x with
    | send msgs =>
      cases h : s.ot.senderMsgs with
      | none =>
        refine ⟨⟨hs.1, fun m hm => ?_⟩, hnone⟩
        simp only [Option.isNone_none, ↓reduceIte, Option.mem_def, Option.some.injEq] at hm
        subst hm
        simp [hs.1]
      | some _ => exact ⟨hs, hnone⟩
    | choose _ | query => exact ⟨hs, hnone⟩
  · simp only [hi, ↓reduceIte]
    cases x with
    | send _ => exact ⟨hs, hnone⟩
    | choose _ => split_ifs <;> exact ⟨hs, hnone⟩
    | query =>
      refine ⟨hs, ?_⟩
      dsimp only [OTState.receiverOutput]
      split_ifs
      · simp [length_fotFixedLenPartyPort_reply]
      · cases hm : s.ot.senderMsgs with
        | none => exact hnone
        | some msgs =>
          cases s.ot.receiverChoice with
          | none => exact hnone
          | some b =>
            obtain ⟨h0, h1⟩ := hs.2 msgs hm
            rw [length_fotFixedLenPartyPort_reply]
            cases b <;> simp [OTMessages.select, h0, h1]
      · exact hnone

private theorem otLenInv_backdoor {l : ℕ} (q : OTBackdoor) {s : FixedLenOTState}
    (hs : OTLenInv l s) :
    OTLenInv l (fotFixedLenBackdoor q s).2 ∧
      (fotBoolBackPort.reply (fotFixedLenBackdoor q s).1).length ≤ 11 :=
  ⟨by cases q <;> dsimp only [fotFixedLenBackdoor] <;> (try split_ifs) <;> exact hs,
    length_fotBoolBackPort_reply_le _⟩

private theorem otLenInv_fotStep (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    ∀ q st₀ r₁ st₁, OTLenInv (len κ) st₀ →
      (r₁, st₁) ∈ OracleComp.support ((((fotFixedLen len).toProtocol κ C).handle q).run st₀) →
      ((WordInterface.protocol fotFixedLenPartyPort fotBoolBackPort).reply q r₁).length ≤
        len κ + 11 ∧ OTLenInv (len κ) st₁ := by
  rintro (⟨i, x⟩ | bq) st₀ r₁ st₁ h₀ h₁
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure h₁)
    exact ⟨(otLenInv_input i x h₀).2.trans (by omega), (otLenInv_input i x h₀).1⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure h₁)
    exact ⟨(otLenInv_backdoor bq h₀).2.trans (by omega), (otLenInv_backdoor bq h₀).1⟩

omit [DecidableEq SID] in
private theorem corruptRouter_support_step {In Out NQ NR : Type}
    (party : WordPort (Fin 2 × In) (Option Out)) (net : WordPort NQ NR)
    (hnone : (party.reply none).length = 0)
    (M : Machine OracleSpec.empty (protocolSpec 2 In Out NQ NR)) (C : Finset (Fin 2))
    (inv : M.State → Prop) (B : ℕ)
    (hstep : ∀ q s r s', inv s → (r, s') ∈ OracleComp.support ((M.handle q).run s) →
      ((WordInterface.protocol party net).reply q r).length ≤ B ∧ inv s')
    {q s r s'} (hs : inv s)
    (hx : (r, s') ∈ OracleComp.support (((corruptRouter C M).handle q).run s)) :
    ((WordInterface.protocol party (WordPort.sum party net)).reply q r).length ≤ B + 1 ∧
      inv s' := by
  rcases q with ⟨i, req⟩ | ⟨i, req⟩ | nq
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inl_of_mem _ _ hi] at hx
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hx)
      exact ⟨show (party.reply none).length ≤ _ by omega, hs⟩
    · rw [corruptRouter_handle_inl_of_notMem _ _ hi] at hx
      obtain ⟨hr, hs'⟩ := hstep (.inl (i, req)) s r s' hs hx
      exact ⟨hr.trans (Nat.le_succ _), hs'⟩
  · by_cases hi : i ∈ C
    · have hrun : ((corruptRouter C M).handle (.inr (.inl (i, req)))).run s =
          (fun x : Option Out × M.State => (Sum.inl (β := NR) x.1, x.2)) <$>
            (M.handle (.inl (i, req))).run s := by
        rw [corruptRouter_handle_inr_inl_of_mem _ _ hi]
        exact StateT.run_map (Sum.inl (β := NR)) _ s
      obtain ⟨⟨r₀, s₀⟩, hmem, heq⟩ := OracleComp.mem_supportWith_map_iff.mp (hrun ▸ hx)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      obtain ⟨hr, hs'⟩ := hstep (.inl (i, req)) s r₀ s₀ hs hmem
      exact ⟨Nat.succ_le_succ hr, hs'⟩
    · rw [corruptRouter_handle_inr_inl_of_notMem _ _ hi] at hx
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hx)
      exact ⟨Nat.succ_le_succ (show (party.reply none).length ≤ _ by omega), hs⟩
  · have hrun : ((corruptRouter C M).handle (.inr (.inr nq))).run s =
        (fun x : NR × M.State => (Sum.inr (α := Option Out) x.1, x.2)) <$>
          (M.handle (.inr nq)).run s :=
      StateT.run_map (Sum.inr (α := Option Out)) _ s
    obtain ⟨⟨r₀, s₀⟩, hmem, heq⟩ := OracleComp.mem_supportWith_map_iff.mp (hrun ▸ hx)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    obtain ⟨hr, hs'⟩ := hstep (.inr nq) s r₀ s₀ hs hmem
    exact ⟨Nat.succ_le_succ hr, hs'⟩

omit [DecidableEq SID] in
private theorem protocolCap_of_polyInv_support {NQ NR AdvQ AdvR : Type} (dSID : Decoder encSID)
    (net : WordPort NQ NR) {len : ℕ → ℕ} (hlen : Cslib.PolynomiallyBounded len) (slack : ℕ)
    (F : Protocol 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool)) NQ NR)
    (S : ExecAdversary 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      NQ NR AdvQ AdvR) (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool)) AdvQ AdvR)
    (inv : ∀ κ, (F κ C).State → Prop) (hinit : ∀ κ s, s ∈ (F κ C).init.eval.support → inv κ s)
    (hstep : ∀ κ q s r s', inv κ s →
      (r, s') ∈ OracleComp.support (((F κ C).handle q).run s) →
      ((WordInterface.protocol (dynStringOTPartyPort dSID) net).reply q r).length ≤
        len κ + slack ∧ inv κ s') :
    Computational.ProtocolCap (dynStringOTPartyPort dSID) net F S C Z := by
  obtain ⟨c, d, hcd⟩ := Cslib.polynomiallyBounded_iff_le.mp hlen
  refine ⟨fun e => c * (e.secParam + 1) ^ d + slack + 1, by realize_ppt,
    fun e _ oracle sO s0 hs0 =>
      RepliesFitOn.of_inv (corruptRouter C (F e.secParam C)) _ _ e.replyBound
        (c * (e.secParam + 1) ^ d + slack + 1) (inv e.secParam) (fun q s ⟨r, s'⟩ hs hx => ?_)
        oracle _ s0 (hinit e.secParam s0 hs0) sO⟩
  have hle := hcd e.secParam
  exact corruptRouter_support_step (dynStringOTPartyPort dSID) net
    (length_fotFixedLenPartyPort_reply none) (F e.secParam C) C (inv e.secParam)
    (c * (e.secParam + 1) ^ d + slack)
    (fun q' st r' st' hst hm =>
      let ⟨hr, hs'⟩ := hstep e.secParam q' st r' st' hst hm
      ⟨hr.trans (Nat.add_le_add_right hle slack), hs'⟩)
    hs (ProbOracleComp.support_lowerWith_subset _ _ _ hx)

omit [DecidableEq SID] in
private theorem mem_support_runFrom_query {ι : Type} {S : ι → Type} {β : Type}
    (R : Machine OracleSpec.empty S) (qR : ι) (f : S qR → β) (r' : β) (s'' : Unit × R.State)
    (t : R.State) (hm : (r', s'') ∈ OracleComp.support (Equiv.prodAssoc β Unit R.State <$>
      R.runFrom ((f <$> ProbOracleComp.query qR) >>= fun a => pure (a, ())) t)) :
    ∃ a₀ t₀, (a₀, t₀) ∈ OracleComp.support ((R.handle qR).run t) ∧
      r' = f a₀ ∧ s'' = ((), t₀) := by
  rw [bind_map_left, Machine.runFrom_bind, Machine.runFrom_query] at hm
  supp_cases hm [Machine.runFrom_pure, Equiv.prodAssoc_apply]
  exact ⟨_, _, by assumption, rfl, rfl⟩

private theorem protocolCap_dynStringOTIdeal (dSID : Decoder encSID) {len : ℕ → ℕ}
    (hlen : Cslib.PolynomiallyBounded len) {AdvQ AdvR : Type}
    (S : ExecAdversary 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (DynNetQ SID Unit (RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor))
      (Unit ⊕ RoutedNetR (OTOutput (List Bool)) OTBackdoorReply) AdvQ AdvR)
    (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      AdvQ AdvR) :
    Computational.ProtocolCap (dynStringOTPartyPort dSID) (dynStringOTIdealNetPort dSID)
      (composeDynWord (dynStringOTForward SID) (fotFixedLen len).toProtocol) S C Z := by
  refine protocolCap_of_polyInv_support dSID (dynStringOTIdealNetPort dSID) hlen 13 _ S C Z
    (fun κ (s : Unit × List (SID × FixedLenOTState)) => ∀ p ∈ s.2, OTLenInv (len κ) p.2)
    (fun _ s hs => by
      dsimp only [composeDynWord, Machine.comp, dynHybridWrap, dynStringOTForward,
        dynSessionRouterWord, parFinLazyWord] at hs
      rw [pure_bind, pure_bind, ProbComp.eval_pure] at hs
      exact ((PMF.mem_support_pure_iff _ _).mp hs :
        (s : Unit × List (SID × FixedLenOTState)) = ((), [])) ▸ fun _ hp => nomatch hp)
    fun κ q ⟨⟨⟩, (tbl : List (SID × FixedLenOTState))⟩ r s' ht hx => ?_
  let R := dynSessionRouterWord (SID := SID) C ((fotFixedLen len).toProtocol κ C)
  have hstep : ∀ (sid : SID) e a₀ (tbl₀ : List (SID × FixedLenOTState)),
      (a₀, tbl₀) ∈ OracleComp.support ((R.handle (sid, e)).run tbl) →
      ((WordInterface.protocol fotFixedLenPartyPort fotFixedLenIdealNetPort).reply e a₀).length ≤
        len κ + 12 ∧ ∀ p ∈ tbl₀, OTLenInv (len κ) p.2 := fun sid e a₀ tbl₀ hR => by
    dsimp only [R, dynSessionRouterWord, parFinLazyWord, StateT.run] at hR
    have hst : ∃ st, OTLenInv (len κ) st ∧ ∃ a₁ st',
        (a₁, st') ∈ OracleComp.support
          (((corruptRouter C ((fotFixedLen len).toProtocol κ C)).handle e).run st) ∧
        a₀ = a₁ ∧ tbl₀ = upsertAssoc sid st' tbl := by
      split at hR
      · obtain ⟨_, _, htbl, _⟩ := List.lookup_eq_some_iff.mp ‹_›
        supp_cases hR with ⟨⟨a₁, st'⟩, ha, heq'⟩
        exact ⟨_, ht (_, _) (htbl ▸ List.mem_append_right _ List.mem_cons_self), _, _, ha, heq'⟩
      · rw [show (corruptRouter C ((fotFixedLen len).toProtocol κ C)).init =
            pure ({ msgLen := len κ } : FixedLenOTState) from rfl] at hR
        supp_cases hR [ProbOracleComp.sample_pure] with ⟨st, hst, ⟨a₁, st'⟩, ha, heq'⟩
        exact ⟨st, hst ▸ ⟨rfl, by simp⟩, _, _, ha, heq'⟩
    obtain ⟨st, hwf, a₁, st', ha, rfl, rfl⟩ := hst
    have ⟨hr, hs'⟩ := corruptRouter_support_step fotFixedLenPartyPort fotBoolBackPort
      (length_fotFixedLenPartyPort_reply none) ((fotFixedLen len).toProtocol κ C) C
      (OTLenInv (len κ)) (len κ + 11) (otLenInv_fotStep len κ C) hwf ha
    exact ⟨hr, fun p hp => (mem_upsertAssoc_cases hp).elim (fun h => h ▸ hs') (ht p)⟩
  rcases q with ⟨i, req⟩ | ⟨⟩ | ⟨sid, rq⟩
  · have hprog : ((composeDynWord (dynStringOTForward SID) (fotFixedLen len).toProtocol κ C).handle
        (.inl (i, req))).run ((), tbl) = Equiv.prodAssoc _ Unit R.State <$> R.runFrom
        ((id <$> ProbOracleComp.query (req.ssid, .inl (i, req.input))) >>=
          fun a => pure (a, ())) tbl := by
      change Equiv.prodAssoc _ Unit R.State <$> R.runFrom (liftDynParty (ProbOracleComp.query
        (spec := dynPartySpec SID 2 (OTInput (List Bool)) (OTOutput (List Bool)))
        ⟨req.ssid, i, req.input⟩ >>= fun a => pure (a, ()))) tbl = _
      simp only [liftDynParty_bind, liftDynParty_query, liftDynParty_pure, id_map]
      rfl
    obtain ⟨_, tbl₀, hR, rfl, rfl⟩ :=
      mem_support_runFrom_query R (req.ssid, .inl (i, req.input)) id r s' tbl (hprog ▸ hx)
    exact (hstep req.ssid (.inl (i, req.input)) _ tbl₀ hR).imp (fun h => h.trans (Nat.le_succ _)) id
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hx)
    exact ⟨show 1 ≤ len κ + 13 by omega, ht⟩
  · obtain ⟨a, t, hR, rfl, rfl⟩ :=
      mem_support_runFrom_query R (sid, .inr rq) Sum.inr r s' tbl hx
    exact (hstep sid (.inr rq) a t hR).imp Nat.succ_le_succ id

private theorem protocolCap_dynStringOTMultiIdeal (dSID : Decoder encSID) {len : ℕ → ℕ}
    (hlen : Cslib.PolynomiallyBounded len) {AdvQ AdvR : Type}
    (S : ExecAdversary 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (SubSessionBackdoor SID OTBackdoor) OTBackdoorReply AdvQ AdvR)
    (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      AdvQ AdvR) :
    Computational.ProtocolCap (dynStringOTPartyPort dSID) (dynStringOTBackPort dSID)
      ((fotFixedLen len).multiSession SID).toProtocol S C Z := by
  refine protocolCap_of_polyInv_support dSID (dynStringOTBackPort dSID) hlen 11 _ S C Z
    (fun κ s => s.secParam = κ ∧ ∀ sid st, s.sessions sid = some st → OTLenInv (len κ) st)
    (fun κ s hs => by
      have h : s = { secParam := κ, corrupted := C, sessions := fun _ => none } :=
        (PMF.mem_support_pure_iff _ _).mp (by
          simpa only [IdealFunctionality.toProtocol, IdealFunctionality.multiSession,
            ProbComp.eval_pure] using hs)
      exact h ▸ ⟨rfl, by simp⟩) fun κ q s r s' hs hx => ?_
  have hput : ∀ sid st', OTLenInv (len κ) st' →
      ∀ k v, Function.update s.sessions sid (some st') k = some v → OTLenInv (len κ) v :=
    fun sid st' hst k v hv => by
      by_cases hk : k = sid
      · subst hk
        rw [Function.update_self] at hv
        exact Option.some.inj hv ▸ hst
      · rw [Function.update_of_ne hk] at hv
        exact hs.2 k v hv
  rcases q with ⟨i, req⟩ | req
  · cases h : s.sessions req.ssid with
    | none =>
      simp only [IdealFunctionality.toProtocol, IdealFunctionality.multiSession, fotFixedLen,
        lazySessionStep, StateT.run, hs.1, h, ProbOracleComp.sample_pure, pure_bind] at hx
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hx)
      obtain ⟨hwf', hr⟩ :=
        otLenInv_input (l := len κ) i req.input (s := { msgLen := len κ }) ⟨rfl, by simp⟩
      exact ⟨hr.trans (by omega), rfl, hput req.ssid _ hwf'⟩
    | some st =>
      simp only [IdealFunctionality.toProtocol, IdealFunctionality.multiSession, fotFixedLen,
        lazySessionStep, StateT.run, hs.1, h] at hx
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hx)
      obtain ⟨hwf', hr⟩ := otLenInv_input i req.input (hs.2 req.ssid st h)
      exact ⟨hr.trans (by omega), rfl, hput req.ssid _ hwf'⟩
  · cases h : s.sessions req.ssid with
    | none =>
      simp only [IdealFunctionality.toProtocol, IdealFunctionality.multiSession, fotFixedLen,
        lazySessionStep, StateT.run, hs.1, h, ProbOracleComp.sample_pure, pure_bind] at hx
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hx)
      obtain ⟨hwf', hr⟩ :=
        otLenInv_backdoor (l := len κ) req.query (s := { msgLen := len κ }) ⟨rfl, by simp⟩
      exact ⟨hr.trans (by omega), rfl, hput req.ssid _ hwf'⟩
    | some st =>
      simp only [IdealFunctionality.toProtocol, IdealFunctionality.multiSession, fotFixedLen,
        lazySessionStep, StateT.run, hs.1, h] at hx
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hx)
      obtain ⟨hwf', hr⟩ := otLenInv_backdoor req.query (hs.2 req.ssid st h)
      exact ⟨hr.trans (by omega), rfl, hput req.ssid _ hwf'⟩

/-- For an environment of polynomially bounded `WordInterface.requestCost`, every strict-PPT
simulator `S` carries full `Computational.ExecCap` against the word-state ideal endpoint
`composeDynWord (dynStringOTForward SID) (fotFixedLen len).toProtocol` whenever `len` is
polynomially bounded (no `ComputableInPolyTime len` or `AdversaryRequestCostBounded S` assumption
is required, `#10521`). -/
theorem execCap_dynStringOTIdeal_of_cost (dSID : Decoder encSID) {len : ℕ → ℕ}
    (hlen : Cslib.PolynomiallyBounded len) {AdvQ AdvR : Type} {control : WordPort AdvQ AdvR}
    {S : ExecAdversary 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (DynNetQ SID Unit (RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor))
      (Unit ⊕ RoutedNetR (OTOutput (List Bool)) OTBackdoorReply) AdvQ AdvR}
    (hS : S.IsPPT (WordPort.sum (dynStringOTPartyPort dSID) (dynStringOTIdealNetPort dSID)) control)
    (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool)) AdvQ AdvR)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (dynStringOTPartyPort dSID) control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap (dynStringOTPartyPort dSID) (dynStringOTIdealNetPort dSID) control
      (composeDynWord (dynStringOTForward SID) (fotFixedLen len).toProtocol) S C Z :=
  ⟨(hS.liftAdversary (party := dynStringOTPartyPort dSID)).replyCapOn_of_cost C Z hcost,
    protocolCap_dynStringOTIdeal dSID hlen S C Z⟩

/-- For an environment of polynomially bounded `WordInterface.requestCost`, every strict-PPT
simulator `S` carries full `Computational.ExecCap` against
`((fotFixedLen len).multiSession SID).toProtocol` whenever `len` is polynomially bounded (no
`ComputableInPolyTime len` or `AdversaryRequestCostBounded S` assumption is required, `#10521`). -/
theorem execCap_dynStringOTMultiIdeal_of_cost (dSID : Decoder encSID) {len : ℕ → ℕ}
    (hlen : Cslib.PolynomiallyBounded len) {AdvQ AdvR : Type} {control : WordPort AdvQ AdvR}
    {S : ExecAdversary 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (SubSessionBackdoor SID OTBackdoor) OTBackdoorReply AdvQ AdvR}
    (hS : S.IsPPT (dynStringOTMultiIdealNetPort dSID) control)
    (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool)) AdvQ AdvR)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (dynStringOTPartyPort dSID) control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap (dynStringOTPartyPort dSID) (dynStringOTBackPort dSID) control
      ((fotFixedLen len).multiSession SID).toProtocol S C Z :=
  ⟨(hS.liftAdversary (party := dynStringOTPartyPort dSID)).replyCapOn_of_cost C Z hcost,
    protocolCap_dynStringOTMultiIdeal dSID hlen S C Z⟩

/-- For an environment of polynomially bounded `WordInterface.requestCost`, every strict-PPT
adversary `A` carries full `Computational.ExecCap` against the real protocol
`dynStringOTWordProtocol SID len` whenever `len` is polynomially bounded (no
`ComputableInPolyTime len` or `AdversaryRequestCostBounded A` assumption is required, `#10521`). -/
theorem execCap_dynStringOTWordProtocol_of_cost (dSID : Decoder encSID) {len : ℕ → ℕ}
    (hlen : Cslib.PolynomiallyBounded len) {AdvQ AdvR : Type} {control : WordPort AdvQ AdvR}
    {A : ExecAdversary 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (DynStringOTCompNetQ SID) DynStringOTCompNetR AdvQ AdvR}
    (hA : A.IsPPT (dynStringOTRoutedNetPort dSID) control)
    (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool)) AdvQ AdvR)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (dynStringOTPartyPort dSID) control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap (dynStringOTPartyPort dSID) (dynStringOTRealNetPort dSID) control
      (dynStringOTWordProtocol SID len) A C Z :=
  ⟨(hA.liftAdversary (party := dynStringOTPartyPort dSID)).replyCapOn_of_cost C Z hcost,
    Computational.ReplyCap.of_global (absorbAdversary C A Z) C
      (dynStringOTWordProtocol_isReplyBounded dSID hlen).routeCorrupt⟩

end ExecutionCaps

/-! ### 4. Emulation into the execution-capped targets -/

section Emulation

variable {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}

omit [DecidableEq SID] in
private theorem dummy_runtimeAdversary (dSID : Decoder encSID) (len : ℕ → ℕ) :
    let outer := dynStringOTRoutedNetPort dSID
    let cap := dynStringOTReplyCap len
    (dynStringOTRuntimeSource dSID outer (fun _ => 1) cap cap).adversary
      (dummyAdversary 2 _ _) :=
  ⟨Adversary.isPPT_dummyAdversary 2 _,
    (steadyAdversaryAdmissible_dummy 2 _).requestCostBounded,
    fun κ C' => by simpa only [Polynomial.eval_one] using dummyAdversary_polyBounded 2 _ _ κ C',
    Machine.repliesWithin_id _ _⟩

private theorem close_of_runtime_dummy (dSID : Decoder encSID) {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) {NQ NR : Type}
    (F : Protocol 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool)) NQ NR)
    (S : ExecAdversary 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool)) NQ NR
      (RoutedNetQ 2 (SubSessionInput SID (OTInput (List Bool))) (DynStringOTCompNetQ SID))
      (RoutedNetR (OTOutput (List Bool)) DynStringOTCompNetR))
    (hbound : ∀ (κ : ℕ) (b : Computational.RuntimeBudget) (C : Finset (Fin 2))
        (Z' : Environment 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
          (RoutedNetQ 2 (SubSessionInput SID (OTInput (List Bool))) (DynStringOTCompNetQ SID))
          (RoutedNetR (OTOutput (List Bool)) DynStringOTCompNetR))
        (draw : Computational.Sampler),
      (dynStringOTRuntimeSource dSID (dynStringOTRoutedNetPort dSID) (fun _ => 1)
        (dynStringOTReplyCap len) (dynStringOTReplyCap len)).tester κ b
          (dummyAdversary 2 _ _) C Z' draw →
      Game.advantage
        (Computational.sampled (exec (dynStringOTWordProtocol SID len)
          (dummyAdversary 2 _ _) C Z') draw κ)
        (Computational.sampled (exec F (compSim S (dummyAdversary 2 _ _)) C Z') draw κ) ≤
        ((ucAbsorbBound (ucAbsorbBound (2 * b.env.steps) 1) 1 + 1 : ℕ) : ℝ≥0) *
          (2 : ℝ≥0)⁻¹ ^ (κ + 1))
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {A : ExecAdversary 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (DynStringOTCompNetQ SID) DynStringOTCompNetR AdvQ AdvR}
    (hA : A.IsPPT (dynStringOTRoutedNetPort dSID) control)
    (C : Finset (Fin 2))
    {Z : Environment 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (dynStringOTPartyPort dSID) control)
    (hcapA : Computational.AdversaryCap (dynStringOTPartyPort dSID) (dynStringOTRoutedNetPort dSID)
      control A C Z) :
    Computational.Close (exec (dynStringOTWordProtocol SID len) A C Z)
      (exec F (compSim S A) C Z) := by
  intro draw hdraw
  have hZ' := hZ.absorbAdversary_of_reachable hA C hcapA
  obtain ⟨budget, hpoly, hcap, hrun⟩ := Computational.exists_polyRuntimeSchedule hZ' hdraw
    (dynStringOTReplyCap len) (dynStringOTReplyCap_polynomiallyBounded hlen.polynomiallyBounded)
  have _ := hpoly.env_poly.steps_poly
  have hle : ∀ κ, Game.advantage
      (Computational.sampled (exec (dynStringOTWordProtocol SID len) A C Z) draw κ)
      (Computational.sampled (exec F (compSim S A) C Z) draw κ) ≤
      ((ucAbsorbBound (ucAbsorbBound (2 * (budget κ).env.steps) 1) 1 + 1 : ℕ) : ℝ≥0) *
        (2 : ℝ≥0)⁻¹ ^ (κ + 1) := fun κ => by
    have hL : Computational.sampled (exec (dynStringOTWordProtocol SID len) A C Z) draw κ =
        Computational.sampled (exec (dynStringOTWordProtocol SID len) (dummyAdversary 2 _ _) C
          (absorbAdversary C A Z)) draw κ :=
      congrArg (PMF.bind _) (funext fun z => by rw [exec_eq_exec_dummy])
    have hR : Computational.sampled (exec F (compSim S A) C Z) draw κ =
        Computational.sampled (exec F (compSim S (dummyAdversary 2 _ _)) C
          (absorbAdversary C A Z)) draw κ :=
      congrArg (PMF.bind _) (funext fun z => by
        rw [exec_compSim, exec_compSim, absorbAdversary_dummy])
    rw [hL, hR]
    exact hbound κ (budget κ) C (absorbAdversary C A Z) draw ⟨trivial, hcap κ, hrun κ⟩
  negligible [ucAbsorbBound] using hle

omit [DecidableEq SID] in
private theorem close_of_compSim_dummy {In Out NQ₁ NR₁ NQ₂ NR₂ : Type}
    {P : Protocol 2 In Out NQ₁ NR₁} {F : Protocol 2 In Out NQ₂ NR₂}
    {S : Adversary 2 (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁) (RoutedNetQ 2 In NQ₂)
      (RoutedNetR Out NR₂)} {C : Finset (Fin 2)}
    {Z : Environment 2 In Out (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁)}
    (h : Computational.Close (exec P (dummyAdversary 2 _ _) C Z)
      (exec F (compSim S (dummyAdversary 2 _ _)) C Z)) :
    Computational.Close (exec P (dummyAdversary 2 _ _) C Z) (exec F S C Z) :=
  fun draw hdraw => by
    simpa only [Computational.sampled, exec_compSim, absorbAdversary_dummy] using h draw hdraw

/-- Intermediate step of `#1212` (same restrictions as `dynStringOTWord_execCut_dummy_witness`, plus
`AdversaryRequestCostBounded` `#5293` and the environment `requestCost` bound `#10521`):
`compSim (dynHybridSimWord (stringOTSimWord len)) A` simulates every
`dynStringOTExecCutSource`-eligible adversary `A` across all four static corruption sets and
carries full `Computational.ExecCap` into `dynStringOTExecCutTarget`. -/
theorem dynStringOTWord_execCut_admissible_witness (dSID : Decoder encSID) {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR)
    {A : ExecAdversary 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (DynStringOTCompNetQ SID) DynStringOTCompNetR AdvQ AdvR}
    (hA : (dynStringOTExecCutSource dSID control).Eligible control A) :
    Computational.Witness (dynStringOTPartyPort dSID) control
      (dynStringOTExecCutSource dSID control)
      (dynStringOTExecCutTarget dSID len control)
      (dynStringOTWordProtocol SID len)
      (composeDynWord (dynStringOTForward SID) (fotFixedLen len).toProtocol)
      A (compSim (dynHybridSimWord (stringOTSimWord len)) A) where
  eligible := ⟨isPPT_compSim_dynHybridSimWord dSID (dynStringOTPartyPort dSID)
    (WordPort.ofDecoder Decoder.unit Decoder.unit) (stringOTSimWord_isPPT hlen)
    (stringOTSimWord_isReplyBounded hlen.polynomiallyBounded) hA.1 hA.2, trivial⟩
  carry C Z hZ := ⟨hZ.1, execCap_dynStringOTIdeal_of_cost dSID hlen.polynomiallyBounded
    (isPPT_compSim_dynHybridSimWord dSID (dynStringOTPartyPort dSID)
      (WordPort.ofDecoder Decoder.unit Decoder.unit) (stringOTSimWord_isPPT hlen)
      (stringOTSimWord_isReplyBounded hlen.polynomiallyBounded) hA.1 hA.2) C Z hZ.2⟩
  close C Z hZ :=
    have wC := dynStringOTWord_concreteWitness_runtime dSID hlen (dynStringOTRoutedNetPort dSID)
      (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (dummy_runtimeAdversary dSID len)
    close_of_runtime_dummy dSID hlen _ _ wC.bound control hA.1 C hZ.1
      ((hA.1.liftAdversary (party := dynStringOTPartyPort dSID)).replyCapOn_of_cost C Z hZ.2)

/-- Intermediate step of `#1212` (not `Computational.BoundedEmulation`, `Computational.Realizes`, or
ITM UC [Canetti2020]; pull-based depth-1 dynamic-SID word-port model over nested `fot Bool` with
inline authenticated ciphertext channel and `Unit` outer network port):
`dynHybridSimWord (stringOTSimWord len)` simulates `dummyAdversary` against
`dynStringOTWordProtocol SID len` and carries full `Computational.ExecCap` into
`dynStringOTExecCutTarget` (`#10521`). -/
theorem dynStringOTWord_execCut_dummy_witness (dSID : Decoder encSID) {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) :
    let outer := dynStringOTRoutedNetPort dSID
    Computational.Witness (dynStringOTPartyPort dSID) outer
      (dynStringOTExecCutSource dSID outer)
      (dynStringOTExecCutTarget dSID len outer)
      (dynStringOTWordProtocol SID len)
      (composeDynWord (dynStringOTForward SID) (fotFixedLen len).toProtocol)
      (dummyAdversary 2 _ _) (dynHybridSimWord (stringOTSimWord len)) where
  eligible := ⟨(stringOTSimWord_isPPT hlen).dynHybridSimWord dSID (dynStringOTPartyPort dSID)
    (WordPort.ofDecoder Decoder.unit Decoder.unit), trivial⟩
  carry C Z hZ := ⟨hZ.1, execCap_dynStringOTIdeal_of_cost dSID hlen.polynomiallyBounded
    ((stringOTSimWord_isPPT hlen).dynHybridSimWord dSID (dynStringOTPartyPort dSID)
      (WordPort.ofDecoder Decoder.unit Decoder.unit)) C Z hZ.2⟩
  close C Z hZ := close_of_compSim_dummy
    ((dynStringOTWord_execCut_admissible_witness dSID hlen _
      (dynStringOTExecCutSource_eligible_dummy dSID)).close C Z hZ)

/-- Intermediate step of `#1212` (neither `Computational.BoundedEmulation` nor
`Computational.Realizes` nor ITM UC [Canetti2020]; restricted to `AdversaryRequestCostBounded`
`#5293` and environments with polynomial-time unary `requestCost` `#10521`): uniform strict-PPT
emulation of `composeDynWord (dynStringOTForward SID) (fotFixedLen len).toProtocol` by
`dynStringOTWordProtocol SID len` directly over nested dynamic-SID `fot Bool` into
`dynStringOTExecCutTarget`, for every static corruption set `C : Finset (Fin 2)` and every control
port. -/
theorem dynStringOTWord_emulatesOn_execCut_admissible (dSID : Decoder encSID) {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR) :
    Computational.EmulatesOn (dynStringOTPartyPort dSID) control
      (dynStringOTExecCutSource dSID control)
      (dynStringOTExecCutTarget dSID len control)
      (dynStringOTWordProtocol SID len)
      (composeDynWord (dynStringOTForward SID) (fotFixedLen len).toProtocol) :=
  fun _ hA => ⟨_, dynStringOTWord_execCut_admissible_witness dSID hlen control hA⟩

/-- Intermediate step of `#1212` (same restrictions as `dynStringOTWord_execCut_admissible_witness`,
targeting the function-state `IdealFunctionality.multiSession`):
`compSim (dynStringOTWordSim SID len) A` simulates every `dynStringOTExecCutSource`-eligible
adversary `A` across all four static corruption sets and carries full `Computational.ExecCap` into
`dynStringOTMultiExecCutTarget` (`#10521`). -/
theorem dynStringOTWord_multiSession_execCut_admissible_witness (dSID : Decoder encSID)
    {len : ℕ → ℕ} (hlen : ComputableInPolyTime len encUnary encUnary) {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR)
    {A : ExecAdversary 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (DynStringOTCompNetQ SID) DynStringOTCompNetR AdvQ AdvR}
    (hA : (dynStringOTExecCutSource dSID control).Eligible control A) :
    Computational.Witness (dynStringOTPartyPort dSID) control
      (dynStringOTExecCutSource dSID control)
      (dynStringOTMultiExecCutTarget dSID len control)
      (dynStringOTWordProtocol SID len)
      ((fotFixedLen len).multiSession SID).toProtocol
      A (compSim (dynStringOTWordSim SID len) A) where
  eligible := ⟨isPPT_compSim_dynStringOTWordSim dSID hlen hA.1 hA.2, trivial⟩
  carry C Z hZ := ⟨hZ.1, execCap_dynStringOTMultiIdeal_of_cost dSID hlen.polynomiallyBounded
    (isPPT_compSim_dynStringOTWordSim dSID hlen hA.1 hA.2) C Z hZ.2⟩
  close C Z hZ :=
    have wC := dynStringOTWord_multiSession_concreteWitness_runtime dSID hlen
      (dynStringOTRoutedNetPort dSID) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl)
      (dummy_runtimeAdversary dSID len)
    close_of_runtime_dummy dSID hlen _ _ wC.bound control hA.1 C hZ.1
      ((hA.1.liftAdversary (party := dynStringOTPartyPort dSID)).replyCapOn_of_cost C Z hZ.2)

/-- Intermediate step of `#1212` (same restrictions as `dynStringOTWord_execCut_dummy_witness`,
targeting the function-state `IdealFunctionality.multiSession`): `dynStringOTWordSim SID len`
simulates `dummyAdversary` against `dynStringOTWordProtocol SID len` and carries full
`Computational.ExecCap` into `dynStringOTMultiExecCutTarget` (`#10521`). -/
theorem dynStringOTWord_multiSession_execCut_dummy_witness (dSID : Decoder encSID) {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) :
    let outer := dynStringOTRoutedNetPort dSID
    Computational.Witness (dynStringOTPartyPort dSID) outer
      (dynStringOTExecCutSource dSID outer)
      (dynStringOTMultiExecCutTarget dSID len outer)
      (dynStringOTWordProtocol SID len)
      ((fotFixedLen len).multiSession SID).toProtocol
      (dummyAdversary 2 _ _) (dynStringOTWordSim SID len) where
  eligible := ⟨dynStringOTWordSim_isPPT dSID hlen, trivial⟩
  carry C Z hZ := ⟨hZ.1, execCap_dynStringOTMultiIdeal_of_cost dSID hlen.polynomiallyBounded
    (dynStringOTWordSim_isPPT dSID hlen) C Z hZ.2⟩
  close C Z hZ := close_of_compSim_dummy
    ((dynStringOTWord_multiSession_execCut_admissible_witness dSID hlen _
      (dynStringOTExecCutSource_eligible_dummy dSID)).close C Z hZ)

/-- Intermediate step of `#1212` (neither `Computational.BoundedEmulation` nor
`Computational.Realizes` nor ITM UC [Canetti2020]; restricted to `AdversaryRequestCostBounded`
`#5293` and environments with polynomial-time unary `requestCost` `#10521`): uniform strict-PPT
emulation of `((fotFixedLen len).multiSession SID).toProtocol` by `dynStringOTWordProtocol SID len`
into `dynStringOTMultiExecCutTarget`, for every static corruption set `C : Finset (Fin 2)` and every
control port. -/
theorem dynStringOTWord_multiSession_emulatesOn_execCut_admissible (dSID : Decoder encSID)
    {len : ℕ → ℕ} (hlen : ComputableInPolyTime len encUnary encUnary) {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR) :
    Computational.EmulatesOn (dynStringOTPartyPort dSID) control
      (dynStringOTExecCutSource dSID control)
      (dynStringOTMultiExecCutTarget dSID len control)
      (dynStringOTWordProtocol SID len)
      ((fotFixedLen len).multiSession SID).toProtocol :=
  fun _ hA => ⟨_, dynStringOTWord_multiSession_execCut_admissible_witness dSID hlen control hA⟩

end Emulation

/-! ### 5. Strict-PPT output laws of the untruncated executions -/

section ClosedExecPPT

variable {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}

/-- Under `dynStringOTExecCutSource`, one uniform closed strict-PPT machine in `(1^κ, z)` realizes
the output law of the untruncated ideal execution of
`composeDynWord (dynStringOTForward SID) (fotFixedLen len).toProtocol` with
`compSim (dynHybridSimWord (stringOTSimWord len)) A` across all four static corruption sets
(`#1212`, `#5293`, `#10521`). -/
theorem isPPT_ideal_exec_dynStringOTWord_execCut (dSID : Decoder encSID) {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR)
    {A : ExecAdversary 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (DynStringOTCompNetQ SID) DynStringOTCompNetR AdvQ AdvR}
    (hA : (dynStringOTExecCutSource dSID control).Eligible control A) (C : Finset (Fin 2))
    {Z : Environment 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool)) AdvQ AdvR}
    (hZ : (dynStringOTExecCutSource dSID control).Tests (dynStringOTPartyPort dSID) control A C Z) :
    IsPPT encBool (fun κ z =>
      exec (composeDynWord (dynStringOTForward SID) (fotFixedLen len).toProtocol)
        (compSim (dynHybridSimWord (stringOTSimWord len)) A) C Z κ z) :=
  (dynStringOTWord_execCut_admissible_witness dSID hlen control hA).isPPT_ideal_exec rfl
    (fun h => ((Computational.Profile.tests_execCut_iff (dynStringOTPartyPort dSID)
      (dynStringOTIdealNetPort dSID) control _ _ C Z).mp h).2)
    (WordPort.computable_partyIndex (subSessionInputPort dSID fotBitsIn))
    (composeDynWord_fotFixedLen_isPPT dSID hlen) hZ

/-- For any strict-PPT adversary `A` (no `AdversaryRequestCostBounded` premise needed) and any
`dynStringOTExecCutSource`-admitted environment `Z`, one uniform closed strict-PPT machine in
`(1^κ, z)` realizes the output law of the untruncated real execution of
`dynStringOTWordProtocol SID len` with `A` across all four static corruption sets (`#1212`,
`#10521`). -/
theorem isPPT_real_exec_dynStringOTWord_execCut (dSID : Decoder encSID) {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR)
    {A : ExecAdversary 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (DynStringOTCompNetQ SID) DynStringOTCompNetR AdvQ AdvR}
    (hA : A.IsPPT (dynStringOTRoutedNetPort dSID) control) (C : Finset (Fin 2))
    {Z : Environment 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool)) AdvQ AdvR}
    (hZ : (dynStringOTExecCutSource dSID control).Tests (dynStringOTPartyPort dSID) control A C Z) :
    IsPPT encBool (fun κ z => exec (dynStringOTWordProtocol SID len) A C Z κ z) :=
  have hcaps := execCap_dynStringOTWordProtocol_of_cost dSID hlen.polynomiallyBounded hA C Z hZ.2
  isPPT_exec_of_reachable (WordPort.computable_partyIndex (subSessionInputPort dSID fotBitsIn))
    (dynStringOTWordProtocol_isPPT dSID hlen) hA hZ.1 C hcaps.1 hcaps.2

/-- For any strict-PPT adversary `A` (no `AdversaryRequestCostBounded` premise needed) and any
`dynStringOTExecCutSource`-admitted environment `Z`, whenever `(0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∉ C`
(`C = ∅`, `{0}`, or `{0, 1}`), one uniform closed strict-PPT machine in `(1^κ, z)` realizes the
output law of the untruncated ideal execution of `((fotFixedLen len).multiSession SID).toProtocol`
with `compSim (dynStringOTWordSim SID len) A`, transferred from
`isPPT_real_exec_dynStringOTWord_execCut` along exact `0`-error execution equality (`#1212`,
`#10521`). -/
theorem isPPT_multiIdeal_exec_dynStringOTWord_execCut_of_not_corruptReceiver (dSID : Decoder encSID)
    {len : ℕ → ℕ} (hlen : ComputableInPolyTime len encUnary encUnary) {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR)
    {A : ExecAdversary 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (DynStringOTCompNetQ SID) DynStringOTCompNetR AdvQ AdvR}
    (hA : A.IsPPT (dynStringOTRoutedNetPort dSID) control)
    {C : Finset (Fin 2)} (hC : (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∉ C)
    {Z : Environment 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool)) AdvQ AdvR}
    (hZ : (dynStringOTExecCutSource dSID control).Tests (dynStringOTPartyPort dSID) control A C Z) :
    IsPPT encBool (fun κ z =>
      exec ((fotFixedLen len).multiSession SID).toProtocol
        (compSim (dynStringOTWordSim SID len) A) C Z κ z) :=
  (isPPT_real_exec_dynStringOTWord_execCut dSID hlen control hA C hZ).congr fun κ z => by
    rw [exec_eq_exec_dummy (dynStringOTWordProtocol SID len) A, exec_compSim]
    exact eval_exec_dynStringOTWord_multiSession_dummy_eq_of_not_corruptReceiver len hC
      (absorbAdversary C A Z) κ z

end ClosedExecPPT

end Cslib.Crypto.Protocols.UC

end
