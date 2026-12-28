/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/
-- upstream: candidate
module

public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.WordRealize
public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.DynWordRealize
public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete

import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap -- shake: keep
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# `Profile.execCut` target hardening for fixed-length string OT

This module lifts the fixed-length word-state realization of 1-out-of-2 string oblivious transfer
(`fotFixedLen`, [BrassardCrepeauRobert1987; Crepeau1988; Canetti2020]) from the uncapped ideal
target profile `stringOTTarget` (`Computational.Profile.all`) to the execution-capped profile
`Computational.Profile.execCut` (`stringOTWordExecCutTarget`), matching the dynamic multi-session
hardening in `CslibFrontier/Crypto/Protocols/UC/Constructions/StringOT/DynExecCut.lean`.

Under `stringOTWordExecCutSource`, source adversaries are constrained by
`AdversaryRequestCostBounded` rather than `SteadyAdversaryAdmissible`, and environments are
constrained by `HasPolyRequestCost`. Because `stringOTSimWord` is globally reply-bounded under
`Cslib.PolynomiallyBounded` message lengths alone (`stringOTSimWord_isReplyBounded`), composition
with any cost-bounded PPT adversary (`compSim`) stays PPT without any steadiness assumption.

## Model boundary

This file targets the single-session fixed-length protocol (`stringOTWordProtocol` and the
execution-equivalent `stringOTProtocol`) against static corruption `C : Finset (Fin 2)` over unary
security parameters `ℕ` and `List Bool` message encodings (#1212, #5293, #10521). Unlike
`stringOTWord_emulatesOn_admissible` in
`CslibFrontier/Crypto/Protocols/UC/Constructions/StringOT/WordRealize.lean`, which uses the steady
source `stringOTSource` and the uncapped target `stringOTTarget`, all emulation and closed output
laws here hold without `SteadyAdversaryAdmissible`:

- `protocolCap_fotFixedLen` and `protocolCap_stringOTWordProtocol` require only
  `Cslib.PolynomiallyBounded` on the message-length schedule, proving ideal `ProtocolCap` via a
  reachable-state length invariant on `FixedLenOTState` since `(fotFixedLen len).toProtocol` is not
  globally reply-bounded on unreachable sender-message states.
- `execCap_fotFixedLen_of_cost`, `execCap_fotFixedLen_compSim_of_cost`, and
  `execCap_stringOTWordProtocol_of_cost` require only `Cslib.PolynomiallyBounded` on the length
  schedule, `Adversary.IsPPT`, and `HasPolyRequestCost` on the environment.
- `isPPT_ideal_exec_stringOTWord_execCut` closes ideal `Cslib.Probability.IsPPT` execution directly
  via `exec_compSim`, `absorbAdversary_of_reachable`, `hasPolyRequestCost_absorbAdversary`, and
  `isPPT_exec_of_reachable`, while `isPPT_real_exec_stringOTWordProtocol_execCut` and
  `isPPT_real_exec_stringOTProtocol_execCut` close real execution without
  `AdversaryRequestCostBounded` or `SteadyAdversaryAdmissible`.

## Main definitions

- `stringOTWordExecCutSource`: execution-capped admissible source profile requiring
  `AdversaryRequestCostBounded` on the adversary and `HasPolyRequestCost` on the environment.
- `stringOTWordExecCutTarget`: `Computational.Profile.execCut` target profile for `fotFixedLen`.

## Main results

- `tests_stringOTWordExecCutTarget_iff`, `stringOTWordExecCutSource_eligible_dummy`:
  characterization of target tests and eligibility of `dummyAdversary`.
- `isPPT_compSim_stringOTSimWord_of_cost`: `compSim (stringOTSimWord len) A` is PPT for every
  cost-bounded PPT adversary without `SteadyAdversaryAdmissible`.
- `protocolCap_fotFixedLen`, `execCap_fotFixedLen_of_cost`, `execCap_fotFixedLen_compSim_of_cost`,
  `protocolCap_stringOTWordProtocol`, `execCap_stringOTWordProtocol_of_cost`: minimal-hypothesis
  `ProtocolCap` and `ExecCap` bounds under `Cslib.PolynomiallyBounded` message lengths.
- `stringOTWordProtocol_execCut_dummy_witness`, `stringOTProtocol_execCut_dummy_witness`,
  `stringOTWordProtocol_execCut_admissible_witness`, `stringOTProtocol_execCut_admissible_witness`,
  `stringOTWordProtocol_emulatesOn_execCut_admissible`,
  `stringOTProtocol_emulatesOn_execCut_admissible`: UC witnesses and `EmulatesOn` into
  `Computational.Profile.execCut`.
- `isPPT_ideal_exec_fotFixedLen_of_cost`, `isPPT_ideal_exec_stringOTWord_dummy_execCut`,
  `isPPT_ideal_exec_stringOTWord_execCut`, `isPPT_real_exec_stringOTWordProtocol_execCut`,
  `isPPT_real_exec_stringOTProtocol_execCut`: closed ideal and real `Cslib.Probability.IsPPT`
  output laws without `SteadyAdversaryAdmissible`.

## References

- [BrassardCrepeauRobert1987] for all-or-nothing disclosure of secrets / string OT.
- [Crepeau1988] for reducing string OT to bit OT.
- [Canetti2020] for the UC security framework.
-/

namespace Cslib.Crypto.Protocols.UC

open Cslib.Encoding Turing.MultiTapeTM

section

private def FixedLenOTWf (n : ℕ) (s : FixedLenOTState) : Prop :=
  s.msgLen = n ∧
    ∀ msgs, s.ot.senderMsgs = some msgs → msgs.m₀.length = n ∧ msgs.m₁.length = n

private theorem fotFixedLenInput_wf {n : ℕ} {i : Fin 2} {x : OTInput (List Bool)}
    {s : FixedLenOTState} (hs : FixedLenOTWf n s) :
    (fotFixedLenPartyPort.reply (fotFixedLenInput i x s).1).length ≤ n + 2 ∧
      FixedLenOTWf n (fotFixedLenInput i x s).2 := by
  rcases hs with ⟨hlen, hmsgs⟩
  have hnone : (fotFixedLenPartyPort.reply none).length ≤ n + 2 :=
    (length_fotFixedLenPartyPort_reply none).trans_le (Nat.zero_le _)
  cases x with
  | send msgs =>
    dsimp only [fotFixedLenInput]
    split_ifs with h0 hcond
    · simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      refine ⟨hnone, hlen, fun _ hm => ?_⟩
      cases hm
      exact ⟨hcond.1.2.trans hlen, hcond.2.trans hlen⟩
    all_goals exact ⟨hnone, hlen, hmsgs⟩
  | choose _ =>
    dsimp only [fotFixedLenInput]
    split_ifs <;> exact ⟨hnone, hlen, hmsgs⟩
  | query =>
    by_cases hi : i = 0
    · simp only [fotFixedLenInput, hi, ↓reduceIte]
      exact ⟨hnone, hlen, hmsgs⟩
    · simp only [fotFixedLenInput, hi, ↓reduceIte, OTState.receiverOutput]
      refine ⟨?_, hlen, hmsgs⟩
      rcases s with ⟨_, ⟨_ | msgs, _ | b, _ | _, _ | _⟩⟩ <;>
        simp only [Bool.false_eq_true, ↓reduceIte, length_fotFixedLenPartyPort_reply] <;> try omega
      have := hmsgs msgs rfl
      cases b <;> simp only [OTMessages.select, Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem fotFixedLen_corruptRouter_step (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (b : ℕ) (q : Fin 2 × OTInput (List Bool) ⊕ RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
    (s0 : FixedLenOTState)
    (x : execSpec 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
      (RoutedNetR (OTOutput (List Bool)) OTBackdoorReply) q × FixedLenOTState)
    (hs : FixedLenOTWf (len κ) s0)
    (hx : x ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
      (((corruptRouter C ((fotFixedLen len).toProtocol κ C)).handle q).run s0))) :
    ((WordInterface.exec fotFixedLenPartyPort fotFixedLenIdealNetPort).reply q x.1).length ≤
        len κ + 12 ∧ FixedLenOTWf (len κ) x.2 := by
  rcases q with ⟨i, inp⟩ | (⟨i, inp⟩ | bq) <;>
    dsimp only [corruptRouter, IdealFunctionality.toProtocol, fotFixedLen, routeNet,
      WordInterface.exec, WordInterface.net, WordInterface.sum, fotFixedLenIdealNetPort,
      WordPort.sum, encSum, Function.Embedding.coeFn_mk] at hx ⊢
  · split_ifs at hx
    · simp only [StateT.run] at hx
      subst hx
      exact ⟨(length_fotFixedLenPartyPort_reply none).trans_le (Nat.zero_le _), hs⟩
    · simp only [StateT.run, ProbOracleComp.lowerWith_sample, ProbOracleComp.support_sample,
        ProbComp.eval, OracleComp.evalWith_pure, PMF.support_pure] at hx
      subst hx
      have hwf := fotFixedLenInput_wf hs (i := i) (x := inp)
      exact ⟨hwf.1.trans (by omega), hwf.2⟩
  · split_ifs at hx
    · simp only [Functor.map, StateT.map, StateT.run, ProbOracleComp.lowerWith_bind,
        ProbOracleComp.lowerWith_sample] at hx
      rcases hx with ⟨y, rfl, rfl⟩
      have hwf := fotFixedLenInput_wf hs (i := i) (x := inp)
      simp only [Sum.elim_inl, List.length_cons]
      exact ⟨Nat.succ_le_succ (hwf.1.trans (by omega)), hwf.2⟩
    · simp only [StateT.run] at hx
      subst hx
      simp only [Sum.elim_inl, List.length_cons, length_fotFixedLenPartyPort_reply]
      exact ⟨by omega, hs⟩
  · simp only [Functor.map, StateT.map, StateT.run, ProbOracleComp.lowerWith_bind,
      ProbOracleComp.lowerWith_sample] at hx
    rcases hx with ⟨y, rfl, rfl⟩
    simp only [Sum.elim_inr, List.length_cons]
    refine ⟨Nat.succ_le_succ ((length_fotBoolBackPort_reply_le _).trans (by omega)), ?_⟩
    cases bq <;> dsimp only [fotFixedLenBackdoor] <;> (try split_ifs) <;> exact hs

private theorem computable_add_pow (C0 d : ℕ) :
    ComputableInPolyTime (fun e : EnvParam => C0 + e.secParam ^ d + 12) encEnvParam encUnary := by
  have hpow : ComputableInPolyTime (fun n : ℕ => n ^ d) encUnary encUnary := by
    induction d with
    | zero =>
      simp only [pow_zero]
      realize_ppt
    | succ d ih =>
      simp only [pow_succ]
      realize_ppt
  realize_ppt

private theorem close_of_advantage_inv_two_pow {n : ℕ} {In Out NQ₁ NR₁ NQ₂ NR₂ Q R : Type}
    {π : Protocol n In Out NQ₁ NR₁} {φ : Protocol n In Out NQ₂ NR₂}
    {A : ExecAdversary n In Out NQ₁ NR₁ Q R} {S : ExecAdversary n In Out NQ₂ NR₂ Q R}
    {C : Finset (Fin n)} {Z : Environment n In Out Q R}
    (hle : ∀ κ z, advantage π φ A S C Z κ z ≤ (2 : NNReal)⁻¹ ^ (κ + 1)) :
    Computational.Close (exec π A C Z) (exec φ S C Z) := by
  intro draw _
  have hneg : Cslib.Crypto.Negligible fun κ => (2 : NNReal)⁻¹ ^ (κ + 1) := by
    negligible
  exact Cslib.Crypto.negligible_of_le hneg fun κ =>
    Cslib.Crypto.Game.advantage_bind_le_of_support (draw κ).eval
      (fun z => (exec π A C Z κ z).eval) (fun z => (exec φ S C Z κ z).eval)
      fun z _ => hle κ z

end

public section

/-- Execution-capped admissible source profile for single-session fixed-length word-state string
OT, requiring `AdversaryRequestCostBounded` on adversaries and `HasPolyRequestCost` on
environments (with no `SteadyAdversaryAdmissible` restriction). -/
@[expose] noncomputable def stringOTWordExecCutSource {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 (OTInput (List Bool)) (OTOutput (List Bool))
      StringOTCompNetQ StringOTCompNetR Q R where
  network := stringOTRoutedNetPort
  adversary A := AdversaryRequestCostBounded stringOTRoutedNetPort control A
  tester _ _ Z := HasPolyRequestCost fotFixedLenPartyPort control Z

/-- Execution-capped `Computational.Profile.execCut` target profile for the fixed-length string OT
ideal functionality `fotFixedLen`. -/
@[expose] noncomputable def stringOTWordExecCutTarget (len : ℕ → ℕ) {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile 2 (OTInput (List Bool)) (OTOutput (List Bool))
      OTBackdoor OTBackdoorReply Q R :=
  Computational.Profile.execCut fotFixedLenPartyPort fotBoolBackPort control
    (fotFixedLen len).toProtocol

/-- Characterization of tests accepted by `stringOTWordExecCutTarget`. -/
theorem tests_stringOTWordExecCutTarget_iff {len : ℕ → ℕ} {Q R : Type} (control : WordPort Q R)
    (S : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      OTBackdoor OTBackdoorReply Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool)) Q R) :
    (stringOTWordExecCutTarget len control).Tests fotFixedLenPartyPort control S C Z ↔
      Z.IsPPT fotFixedLenPartyPort control ∧
        Computational.ExecCap fotFixedLenPartyPort fotBoolBackPort control
          (fotFixedLen len).toProtocol S C Z :=
  Computational.Profile.tests_execCut_iff _ _ _ _ _ _ _

/-- `dummyAdversary` is eligible for `stringOTWordExecCutSource` at `stringOTRoutedNetPort`. -/
theorem stringOTWordExecCutSource_eligible_dummy :
    (stringOTWordExecCutSource stringOTRoutedNetPort).Eligible stringOTRoutedNetPort
      (dummyAdversary 2
        (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
        (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)) :=
  ⟨Adversary.isPPT_dummyAdversary 2 stringOTRoutedNetPort,
    adversaryRequestCostBounded_dummyAdversary 2 _⟩

/-- Composing `stringOTSimWord` with any cost-bounded PPT adversary preserves `Adversary.IsPPT`
without requiring `SteadyAdversaryAdmissible`. -/
theorem isPPT_compSim_stringOTSimWord_of_cost {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      StringOTCompNetQ StringOTCompNetR Q R}
    (hA : A.IsPPT stringOTRoutedNetPort control)
    (hAcost : AdversaryRequestCostBounded stringOTRoutedNetPort control A) :
    (compSim (stringOTSimWord len) A).IsPPT fotFixedLenIdealNetPort control := by
  obtain ⟨budget, hbudget, hsends⟩ := hAcost
  exact hA.comp_of_replyBounded_cost (stringOTSimWord_isPPT hlen)
    (stringOTSimWord_isReplyBounded hlen.polynomiallyBounded) budget hbudget
    fun p req s => hsends p req.2 s

/-- Unconditional ideal `ProtocolCap` for `fotFixedLen` under `Cslib.PolynomiallyBounded len`
alone, established via the reachable-state length invariant on `FixedLenOTState`. -/
theorem protocolCap_fotFixedLen {len : ℕ → ℕ} (hlen : Cslib.PolynomiallyBounded len)
    {Q R : Type} (S : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      OTBackdoor OTBackdoorReply Q R) (C : Finset (Fin 2))
    (Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool)) Q R) :
    Computational.ProtocolCap fotFixedLenPartyPort fotBoolBackPort (fotFixedLen len).toProtocol
      S C Z := by
  rcases hlen with ⟨d, hd⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hd
  let C0 : ℕ := (Finset.range N).sup len
  refine ⟨fun e => C0 + e.secParam ^ d + 12, computable_add_pow C0 d,
    fun e State oracle sO s0 hs0 => ?_⟩
  have hle : len e.secParam ≤ C0 + e.secParam ^ d := if hlt : e.secParam < N then
    (Finset.le_sup (Finset.mem_range.mpr hlt)).trans (Nat.le_add_right _ _) else
    (hN e.secParam (Nat.le_of_not_lt hlt)).trans (Nat.le_add_left _ _)
  simp only [corruptRouter, IdealFunctionality.toProtocol, fotFixedLen, ProbComp.eval,
    OracleComp.evalWith_pure, PMF.support_pure] at hs0
  subst hs0
  exact RepliesFitOn.of_inv (corruptRouter C ((fotFixedLen len).toProtocol e.secParam C))
    WordInterface.empty (WordInterface.exec fotFixedLenPartyPort fotFixedLenIdealNetPort)
    e.replyBound (C0 + e.secParam ^ d + 12) (FixedLenOTWf (len e.secParam)) (fun q s x hs hx =>
      let h := fotFixedLen_corruptRouter_step len e.secParam C e.replyBound q s x hs hx
      ⟨h.1.trans (Nat.add_le_add_right hle 12), h.2⟩)
    oracle (absorbAdversary C S Z e.secParam e.aux) _ ⟨rfl, fun _ h => by cases h⟩ sO

/-- Ideal `ExecCap` for `fotFixedLen` under `Cslib.PolynomiallyBounded len`, arbitrary PPT ideal
adversary `S`, and `HasPolyRequestCost` on `Z`. -/
theorem execCap_fotFixedLen_of_cost {len : ℕ → ℕ} (hlen : Cslib.PolynomiallyBounded len)
    {Q R : Type} {control : WordPort Q R}
    {S : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      OTBackdoor OTBackdoorReply Q R}
    (hS : S.IsPPT fotFixedLenIdealNetPort control) (C : Finset (Fin 2))
    {Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool)) Q R}
    (hZ : HasPolyRequestCost fotFixedLenPartyPort control Z) :
    Computational.ExecCap fotFixedLenPartyPort fotBoolBackPort control
      (fotFixedLen len).toProtocol S C Z :=
  ⟨hS.liftAdversary.replyCapOn_of_cost C Z hZ, protocolCap_fotFixedLen hlen S C Z⟩

/-- Ideal `ExecCap` for `fotFixedLen` against `compSim (stringOTSimWord len) A`, requiring only
`Cslib.PolynomiallyBounded len`, `Adversary.IsPPT`, and `HasPolyRequestCost` on `Z` (with neither
`SteadyAdversaryAdmissible` nor `AdversaryRequestCostBounded`). -/
theorem execCap_fotFixedLen_compSim_of_cost {len : ℕ → ℕ} (hlen : Cslib.PolynomiallyBounded len)
    {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      StringOTCompNetQ StringOTCompNetR Q R}
    (hA : A.IsPPT stringOTRoutedNetPort control) (C : Finset (Fin 2))
    {Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool)) Q R}
    (hZ : HasPolyRequestCost fotFixedLenPartyPort control Z) :
    Computational.ExecCap fotFixedLenPartyPort fotBoolBackPort control
      (fotFixedLen len).toProtocol (compSim (stringOTSimWord len) A) C Z :=
  ⟨Computational.adversaryCap_compSim (stringOTSimWord_isReplyBounded hlen)
      (hA.liftAdversary.replyCapOn_of_cost C Z hZ),
    protocolCap_fotFixedLen hlen _ C Z⟩

/-- Unconditional real `ProtocolCap` for `stringOTWordProtocol` under `Cslib.PolynomiallyBounded`
message lengths alone. -/
theorem protocolCap_stringOTWordProtocol {len : ℕ → ℕ} (hlen : Cslib.PolynomiallyBounded len)
    {Q R : Type}
    (A : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      StringOTCompNetQ StringOTCompNetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool)) Q R) :
    Computational.ProtocolCap fotFixedLenPartyPort stringOTRealNetPort
      (stringOTWordProtocol len) A C Z :=
  Computational.ReplyCap.of_global _ C (stringOTWordProtocol_isReplyBounded hlen).routeCorrupt

/-- Real `ExecCap` for `stringOTWordProtocol` under `Cslib.PolynomiallyBounded len`,
`Adversary.IsPPT`, and `HasPolyRequestCost` on `Z` (without `AdversaryRequestCostBounded` or
`SteadyAdversaryAdmissible`). -/
theorem execCap_stringOTWordProtocol_of_cost {len : ℕ → ℕ} (hlen : Cslib.PolynomiallyBounded len)
    {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      StringOTCompNetQ StringOTCompNetR Q R}
    (hA : A.IsPPT stringOTRoutedNetPort control) (C : Finset (Fin 2))
    {Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool)) Q R}
    (hZ : HasPolyRequestCost fotFixedLenPartyPort control Z) :
    Computational.ExecCap fotFixedLenPartyPort stringOTRealNetPort control
      (stringOTWordProtocol len) A C Z :=
  ⟨hA.liftAdversary.replyCapOn_of_cost C Z hZ, protocolCap_stringOTWordProtocol hlen A C Z⟩

/-- Designated `dummyAdversary` witness realizing `fotFixedLen` in `stringOTWordExecCutTarget` by
`stringOTWordProtocol` via `stringOTSimWord`. -/
theorem stringOTWordProtocol_execCut_dummy_witness {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) :
    let outer := stringOTRoutedNetPort
    Computational.Witness fotFixedLenPartyPort outer
      (stringOTWordExecCutSource outer) (stringOTWordExecCutTarget len outer)
      (stringOTWordProtocol len) (fotFixedLen len).toProtocol
      (dummyAdversary 2
        (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
        (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR))
      (stringOTSimWord len) where
  eligible := ⟨stringOTSimWord_isPPT hlen, trivial⟩
  carry C Z hZ := (tests_stringOTWordExecCutTarget_iff _ _ C Z).mpr
    ⟨hZ.1, execCap_fotFixedLen_of_cost hlen.polynomiallyBounded (stringOTSimWord_isPPT hlen)
      C hZ.2⟩
  close C Z _ := close_of_advantage_inv_two_pow fun κ z => by
    dsimp only [advantage, stringOTWordProtocol]
    rw [exec_composeDynWord]
    exact advantage_stringOTSimWord_dummy_le len C Z κ z

/-- Designated `dummyAdversary` witness realizing `fotFixedLen` in `stringOTWordExecCutTarget` by
`stringOTProtocol` via `stringOTSimWord`. -/
theorem stringOTProtocol_execCut_dummy_witness {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) :
    let outer := stringOTRoutedNetPort
    Computational.Witness fotFixedLenPartyPort outer
      (stringOTWordExecCutSource outer) (stringOTWordExecCutTarget len outer)
      (stringOTProtocol len) (fotFixedLen len).toProtocol
      (dummyAdversary 2
        (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
        (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR))
      (stringOTSimWord len) where
  eligible := ⟨stringOTSimWord_isPPT hlen, trivial⟩
  carry C Z hZ := (tests_stringOTWordExecCutTarget_iff _ _ C Z).mpr
    ⟨hZ.1, execCap_fotFixedLen_of_cost hlen.polynomiallyBounded (stringOTSimWord_isPPT hlen)
      C hZ.2⟩
  close C Z _ := close_of_advantage_inv_two_pow (advantage_stringOTSimWord_dummy_le len C Z)

/-- General `Profile.execCut` UC witness for `stringOTWordProtocol` against any cost-bounded PPT
adversary, without requiring `SteadyAdversaryAdmissible`. -/
theorem stringOTWordProtocol_execCut_admissible_witness {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      StringOTCompNetQ StringOTCompNetR Q R}
    (hA : (stringOTWordExecCutSource control).Eligible control A) :
    Computational.Witness fotFixedLenPartyPort control
      (stringOTWordExecCutSource control) (stringOTWordExecCutTarget len control)
      (stringOTWordProtocol len) (fotFixedLen len).toProtocol A
      (compSim (stringOTSimWord len) A) where
  eligible := ⟨isPPT_compSim_stringOTSimWord_of_cost hlen hA.1 hA.2, trivial⟩
  carry C Z hZ := (tests_stringOTWordExecCutTarget_iff _ _ C Z).mpr
    ⟨hZ.1, execCap_fotFixedLen_compSim_of_cost hlen.polynomiallyBounded hA.1 C hZ.2⟩
  close C Z _ := close_of_advantage_inv_two_pow fun κ z => by
    dsimp only [advantage, stringOTWordProtocol]
    rw [exec_composeDynWord]
    exact advantage_stringOTSimWord_compSim_le len A C Z κ z

/-- General `Profile.execCut` UC witness for `stringOTProtocol` against any cost-bounded PPT
adversary, without requiring `SteadyAdversaryAdmissible`. -/
theorem stringOTProtocol_execCut_admissible_witness {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      StringOTCompNetQ StringOTCompNetR Q R}
    (hA : (stringOTWordExecCutSource control).Eligible control A) :
    Computational.Witness fotFixedLenPartyPort control
      (stringOTWordExecCutSource control) (stringOTWordExecCutTarget len control)
      (stringOTProtocol len) (fotFixedLen len).toProtocol A
      (compSim (stringOTSimWord len) A) where
  eligible := ⟨isPPT_compSim_stringOTSimWord_of_cost hlen hA.1 hA.2, trivial⟩
  carry C Z hZ := (tests_stringOTWordExecCutTarget_iff _ _ C Z).mpr
    ⟨hZ.1, execCap_fotFixedLen_compSim_of_cost hlen.polynomiallyBounded hA.1 C hZ.2⟩
  close C Z _ := close_of_advantage_inv_two_pow (advantage_stringOTSimWord_compSim_le len A C Z)

/-- Execution-capped UC emulation of `fotFixedLen` by `stringOTWordProtocol` without
`SteadyAdversaryAdmissible`. -/
theorem stringOTWordProtocol_emulatesOn_execCut_admissible {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn fotFixedLenPartyPort control
      (stringOTWordExecCutSource control) (stringOTWordExecCutTarget len control)
      (stringOTWordProtocol len) (fotFixedLen len).toProtocol :=
  fun _ hA => ⟨_, stringOTWordProtocol_execCut_admissible_witness hlen control hA⟩

/-- Execution-capped UC emulation of `fotFixedLen` by `stringOTProtocol` without
`SteadyAdversaryAdmissible`. -/
theorem stringOTProtocol_emulatesOn_execCut_admissible {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn fotFixedLenPartyPort control
      (stringOTWordExecCutSource control) (stringOTWordExecCutTarget len control)
      (stringOTProtocol len) (fotFixedLen len).toProtocol :=
  fun _ hA => ⟨_, stringOTProtocol_execCut_admissible_witness hlen control hA⟩

/-- Closed ideal-world `Cslib.Probability.IsPPT` execution law for `fotFixedLen` with any PPT
simulator and cost-bounded PPT environment. -/
theorem isPPT_ideal_exec_fotFixedLen_of_cost {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {S : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      OTBackdoor OTBackdoorReply Q R}
    (hS : S.IsPPT fotFixedLenIdealNetPort control) (C : Finset (Fin 2))
    {Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool)) Q R}
    (hZ : Z.IsPPT fotFixedLenPartyPort control)
    (hcost : HasPolyRequestCost fotFixedLenPartyPort control Z) :
    Cslib.Probability.IsPPT encBool fun κ z => exec (fotFixedLen len).toProtocol S C Z κ z :=
  isPPT_exec_of_reachable (WordPort.computable_partyIndex fotBitsIn)
    (fotFixedLen_isPPT hlen).toProtocol hS hZ C
    (hS.liftAdversary.replyCapOn_of_cost C Z hcost)
    (protocolCap_fotFixedLen hlen.polynomiallyBounded S C Z)

/-- Closed ideal-world `Cslib.Probability.IsPPT` execution law for `stringOTSimWord` against any
cost-bounded PPT environment. -/
theorem isPPT_ideal_exec_stringOTWord_dummy_execCut {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) (C : Finset (Fin 2))
    {Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)}
    (hZ : Z.IsPPT fotFixedLenPartyPort stringOTRoutedNetPort)
    (hcost : HasPolyRequestCost fotFixedLenPartyPort stringOTRoutedNetPort Z) :
    Cslib.Probability.IsPPT encBool fun κ z =>
      exec (fotFixedLen len).toProtocol (stringOTSimWord len) C Z κ z :=
  isPPT_ideal_exec_fotFixedLen_of_cost hlen stringOTRoutedNetPort (stringOTSimWord_isPPT hlen) C
    hZ hcost

/-- Closed ideal-world `Cslib.Probability.IsPPT` execution law for `compSim (stringOTSimWord len)`
without `SteadyAdversaryAdmissible`, proved via `exec_compSim`, `absorbAdversary_of_reachable`,
`hasPolyRequestCost_absorbAdversary`, and `isPPT_exec_of_reachable`. -/
theorem isPPT_ideal_exec_stringOTWord_execCut {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      StringOTCompNetQ StringOTCompNetR Q R}
    (hA : (stringOTWordExecCutSource control).Eligible control A)
    (C : Finset (Fin 2))
    {Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool)) Q R}
    (hZ : (stringOTWordExecCutSource control).Tests fotFixedLenPartyPort control A C Z) :
    Cslib.Probability.IsPPT encBool fun κ z =>
      exec (fotFixedLen len).toProtocol (compSim (stringOTSimWord len) A) C Z κ z := by
  have hcapA := hA.1.liftAdversary.replyCapOn_of_cost C Z hZ.2
  have habsPPT := hZ.1.absorbAdversary_of_reachable hA.1 C hcapA
  have habsCost := hasPolyRequestCost_absorbAdversary fotFixedLenPartyPort
    stringOTRoutedNetPort control hA.2 C Z hZ.2
  have hsim := isPPT_exec_of_reachable (WordPort.computable_partyIndex fotBitsIn)
    (fotFixedLen_isPPT hlen).toProtocol (stringOTSimWord_isPPT hlen) habsPPT C
    ((stringOTSimWord_isPPT hlen).liftAdversary.replyCapOn_of_cost C (absorbAdversary C A Z)
      habsCost)
    (protocolCap_fotFixedLen hlen.polynomiallyBounded _ C _)
  exact hsim.congr fun κ z => by rw [exec_compSim]

/-- Closed real-world `Cslib.Probability.IsPPT` execution law for `stringOTWordProtocol`,
requiring only `Adversary.IsPPT` and `Computational.Profile.Tests` (neither
`SteadyAdversaryAdmissible` nor `AdversaryRequestCostBounded`). -/
theorem isPPT_real_exec_stringOTWordProtocol_execCut {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      StringOTCompNetQ StringOTCompNetR Q R}
    (hA : A.IsPPT stringOTRoutedNetPort control) (C : Finset (Fin 2))
    {Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool)) Q R}
    (hZ : (stringOTWordExecCutSource control).Tests fotFixedLenPartyPort control A C Z) :
    Cslib.Probability.IsPPT encBool fun κ z => exec (stringOTWordProtocol len) A C Z κ z :=
  isPPT_exec_of_reachable (WordPort.computable_partyIndex fotBitsIn)
    (stringOTWordProtocol_isPPT hlen) hA hZ.1 C
    (hA.liftAdversary.replyCapOn_of_cost C Z hZ.2)
    (protocolCap_stringOTWordProtocol hlen.polynomiallyBounded A C Z)

/-- Closed real-world `Cslib.Probability.IsPPT` execution law for `stringOTProtocol`, requiring
only `Adversary.IsPPT` and `Computational.Profile.Tests` (neither `SteadyAdversaryAdmissible`
nor `AdversaryRequestCostBounded`). -/
theorem isPPT_real_exec_stringOTProtocol_execCut {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      StringOTCompNetQ StringOTCompNetR Q R}
    (hA : A.IsPPT stringOTRoutedNetPort control) (C : Finset (Fin 2))
    {Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool)) Q R}
    (hZ : (stringOTWordExecCutSource control).Tests fotFixedLenPartyPort control A C Z) :
    Cslib.Probability.IsPPT encBool fun κ z => exec (stringOTProtocol len) A C Z κ z :=
  (isPPT_real_exec_stringOTWordProtocol_execCut hlen control hA C hZ).congr fun κ z => by
    dsimp only [stringOTWordProtocol, stringOTProtocol]
    rw [exec_composeDynWord]

end

end Cslib.Crypto.Protocols.UC
