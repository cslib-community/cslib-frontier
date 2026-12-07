/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.AuthenticatedKeyExchange.Concrete
import CslibFrontier.Tactic.PPT

/-!
# Concrete authenticated key exchange tests

End-to-end checks exercising `Cslib.Crypto.AKE` concrete bounds and separations on private
protocol fixtures built via `mkTrivialProtocol`:

* degenerate self-partnered (`out.partner = input.user`) session-finishing `freshSelfProtocol`
  under `StaticallySecureWithin` and `StaticallySecure`;
* `Protocol.TooLong` guard isolation comparing `tooLongLeakProtocol` (`keyLength := 1`) to a
  diverging `TooLong` twin (`unguardedAbortTwin`, `keyLength := 2`), showing invariance despite
  differing `keyLength` and differing unguarded outputs;
* sharp `q ≤ 2` zero-advantage threshold vs `3`-query `singleDeliverAdv` breaks;
* singleton key-space (`keyLength n = 0`) zero-advantage invariance under self-partner steps;
* `= 1` unregistered-partner breaks on `unregEchoProtocol`, exact `0` / `1 / 2` / `3 / 4`
  predictable-key advantages on `zeroKeyProtocol` (the concrete counterpart to
  `AuthenticatedKeyExchange.constKeyProtocol`), and the `1` vs `0` separation for
  `Idealization.exposed`.

Notice that time-based concrete instantiations using `Game.WithinTimeAndQueries` inherit
`ComputesOracleInTime`'s unbounded control-state, work-tape, and encoded description-size caveat
(#5285) and empty-auxiliary `aux = []` check (#11287).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteAuthenticatedKeyExchange

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.AKE Turing.MultiTapeTM
open scoped NNReal

/-- Build a `Protocol` with trivial TTP state from `keyLength`, `sizeBound`, `step`, and their
PPT and bounded-state proofs. -/
private def mkTrivialProtocol (kl sb : ℕ → ℕ) (step : StepInput → ProbComp StepOutput)
    (hkl : ComputableInPolyTime kl encUnary encUnary)
    (hsb : ComputableInPolyTime sb encUnary encUnary)
    (hs : IsPPTOn encStepInput encStepOutput step)
    (hk : ∀ input, ∀ out ∈ (ProbComp.eval (step input)).support,
      out.phase = .finished → out.key.length = kl input.parameter)
    (hst : ∀ input, ∀ out ∈ (ProbComp.eval (step input)).support,
      out.state.length ≤ sb input.parameter) : Protocol where
  keyLength := kl
  ttpInit := fun _ => pure []
  registerHonest := fun input => pure ⟨input.ttp, []⟩
  registerCorrupt := fun input => pure ⟨input.ttp, []⟩
  ttpStep := fun input => pure ⟨input.ttp, []⟩
  step := step
  keyLength_polyTime := hkl
  ttpInit_ppt := by ppt
  registerHonest_ppt := by ppt
  registerCorrupt_ppt := by ppt
  ttpStep_ppt := by ppt
  step_ppt := hs
  key_length := hk
  sizeBound := sb
  sizeBound_polyTime := hsb
  registerHonest_ttp_length := fun _ _ hout => by simp_all
  registerHonest_output_length := fun _ _ hout => by simp_all
  registerCorrupt_ttp_length := fun _ _ hout => by simp_all
  ttpStep_ttp_length := fun _ _ hout => by simp_all
  step_state_length := hst

/-- Degenerate self-partnered witness protocol (`out.partner = input.user`) deriving uniform
`n`-bit session keys. -/
private noncomputable def freshSelfProtocol : Protocol :=
  mkTrivialProtocol id (fun _ => 1)
    (fun input => do
      let key ← BitString.sampleList input.parameter
      pure ⟨[], [], .finished, input.user, key⟩)
    (by ppt) (by ppt) (by ppt)
    (fun input out hout _ => by
      simp only [ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hout
      obtain ⟨k, hk, rfl⟩ := hout
      exact BitString.length_of_mem_support_uniformList hk)
    (fun _ out hout => by
      simp only [ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hout
      obtain ⟨_, _, rfl⟩ := hout
      simp)

private theorem freshSelf_outputsFreshUserKey (n : ℕ) :
    freshSelfProtocol.OutputsFreshUserKey n := by
  intro input hadm
  right
  refine ⟨[], [], ?_⟩
  simp [freshSelfProtocol, mkTrivialProtocol, hadm.1, BitString.eval_sampleList]

private theorem freshSelf_concrete_and_asymptotic :
    freshSelfProtocol.StaticallySecureWithin (fun _ _ => .fresh)
        (Game.WithinTimeAndQueries encBool) (fun _ _ => 0) ∧
      freshSelfProtocol.StaticallySecure := by
  refine ⟨staticallySecureWithin_zero_of_freshUserKey freshSelfProtocol
      freshSelf_outputsFreshUserKey (Game.WithinTimeAndQueries encBool), ?_⟩
  exact freshSelfProtocol.staticallySecure_of_queryBounded (fun _ _ => .fresh)
    (ComputableInPolyTime.const _)
    (staticallySecureWithin_zero_of_freshUserKey freshSelfProtocol
      freshSelf_outputsFreshUserKey Game.WithinQueries)
    (fun _ _ => negligible_zero)

private def tooLongLeakProtocol : Protocol :=
  mkTrivialProtocol (fun _ => 1) (fun _ => 0)
    (fun input =>
      if 0 < input.message.length then pure ⟨[], [], .finished, input.user, [false]⟩
      else pure ⟨[], [], .aborted, [], []⟩)
    (by ppt) (by ppt) (by ppt)
    (fun _ out hout hfin => by
      split_ifs at hout
      · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
        subst hout; rfl
      · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
        subst hout; cases hfin)
    (fun _ out hout => by split_ifs at hout <;> simp_all)

private def unguardedAbortTwin : Protocol :=
  mkTrivialProtocol (fun _ => 2) (fun _ => 0)
    (fun input =>
      if 0 < input.message.length then pure ⟨[], [], .finished, [false], [true, true]⟩
      else pure ⟨[], [], .aborted, [], []⟩)
    (by ppt) (by ppt) (by ppt)
    (fun _ out hout hfin => by
      split_ifs at hout
      · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
        subst hout; rfl
      · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
        subst hout; cases hfin)
    (fun _ out hout => by split_ifs at hout <;> simp_all)

private theorem tooLongLeak_eq_twin_run_and_secure (ideal : Option Idealization) (n : ℕ)
    (adv : Adversary) (idl : ℕ → Idealization) :
    ProbComp.eval (tooLongLeakProtocol.run ideal adv n) =
        ProbComp.eval (unguardedAbortTwin.run ideal adv n) ∧
      tooLongLeakProtocol.IdealSecureWithin idl (Game.WithinTimeAndQueries encBool)
        (fun _ _ => 0) ∧
      ProbComp.eval (tooLongLeakProtocol.step ⟨0, [], [], .left, [], [false]⟩) ≠
        ProbComp.eval (unguardedAbortTwin.step ⟨0, [], [], .left, [], [false]⟩) := by
  refine ⟨?_, ?_, ?_⟩
  · refine eval_run_eq_of_step_eq_admissible tooLongLeakProtocol unguardedAbortTwin ideal n rfl rfl
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun input hadm => ?_) adv
    have hlen : ¬ (0 < input.message.length) := by
      simpa [tooLongLeakProtocol, mkTrivialProtocol, Protocol.TooLong] using hadm.2.2.2.2
    simp [tooLongLeakProtocol, unguardedAbortTwin, mkTrivialProtocol, hlen]
  · refine idealSecureWithin_zero_of_no_finished_admissible tooLongLeakProtocol idl ?_ _
    intro k input hadm out hout
    have hlen : ¬ (0 < input.message.length) := by
      simpa [tooLongLeakProtocol, mkTrivialProtocol, Protocol.TooLong] using hadm.2.2.2.2
    simp only [tooLongLeakProtocol, mkTrivialProtocol, hlen, ↓reduceIte, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hout
    subst hout; decide
  · intro heq
    have hmem : (⟨[], [], .finished, [], [false]⟩ : StepOutput) ∈
        (ProbComp.eval (tooLongLeakProtocol.step ⟨0, [], [], .left, [], [false]⟩)).support := by
      simp [tooLongLeakProtocol, mkTrivialProtocol]
    rw [heq] at hmem
    simp [unguardedAbortTwin, mkTrivialProtocol] at hmem

private def singletonZeroProtocol : Protocol :=
  mkTrivialProtocol (fun _ => 0) (fun _ => 1)
    (fun input => pure ⟨[], [], .finished, input.user, []⟩)
    (by ppt) (by ppt) (by ppt)
    (fun _ out hout _ => by
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
      subst hout; rfl)
    (fun _ out hout => by simp_all)

private theorem singletonZero_staticAdvantage_eq_zero (adv : Adversary) (n : ℕ) :
    singletonZeroProtocol.staticAdvantage (fun _ _ => .fresh) adv n = 0 := by
  refine staticAdvantage_fresh_eq_zero_of_keyLength_zero singletonZeroProtocol n rfl ?_ adv
  intro input _ out hout _
  simp only [singletonZeroProtocol, mkTrivialProtocol, ProbComp.eval_pure,
    PMF.mem_support_pure_iff] at hout
  subst hout; rfl

private def unregEchoProtocol : Protocol :=
  mkTrivialProtocol (fun _ => 1) (fun _ => 1)
    (fun _ => pure ⟨[], [], .finished, [true], [false]⟩)
    (by ppt) (by ppt) (by ppt)
    (fun _ out hout _ => by
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
      subst hout; rfl)
    (fun _ out hout => by simp_all)

private theorem unregEcho_step_char (n : ℕ) :
    ∀ ttp ∈ (ProbComp.eval (unregEchoProtocol.ttpInit n)).support,
      ∀ rh ∈ (ProbComp.eval (unregEchoProtocol.registerHonest ⟨n, ttp, [], []⟩)).support,
      ∀ out ∈ (ProbComp.eval (unregEchoProtocol.step ⟨n, [], rh.output, .left, [], []⟩)).support,
        out.phase = .finished ∧ out.message = [] ∧ out.partner = [true] := by
  intro ttp _ rh _ out hout
  simp only [unregEchoProtocol, mkTrivialProtocol, ProbComp.eval_pure,
    PMF.mem_support_pure_iff] at hout
  subst hout
  exact ⟨rfl, rfl, rfl⟩

private theorem unregEcho_breaks_concrete_and_asymptotic (pf : PartnerFunction) :
    (¬ unregEchoProtocol.StaticallySecureWithin pf Game.WithinQueries (fun _ _ => 1 / 2)) ∧
      (¬ unregEchoProtocol.StaticallySecureWithin pf (Game.WithinTimeAndQueries encBool)
        (fun _ _ => 1 / 2)) ∧
      ¬ unregEchoProtocol.StaticallySecure := by
  have hwithinQ :
      ¬ unregEchoProtocol.StaticallySecureWithin pf Game.WithinQueries (fun _ _ => 1 / 2) := by
    refine not_staticallySecureWithin_of_unregisteredPartner unregEchoProtocol pf [] [true] [] []
      ⟨0, 3, by simp [unregEchoProtocol, mkTrivialProtocol, Protocol.TooLong],
        by simp [unregEchoProtocol, mkTrivialProtocol, Protocol.TooLong],
        by decide, unregEcho_step_char 0, withinQueries_singleDeliverAdv _ _ _ _ _, by norm_num⟩
  have hwithinTQ :
      ¬ unregEchoProtocol.StaticallySecureWithin pf (Game.WithinTimeAndQueries encBool)
        (fun _ _ => 1 / 2) := by
    let errPrefix := encDeliverReply ⟨[], .finished, [true], none⟩
    let adv := singleDeliverAdv [] [] (fun _ => errPrefix.length + 1) (fun _ r => r != errPrefix)
    have hppt : IsOraclePPT encBool adv :=
      isOraclePPT_singleDeliverAdv [] [] _ _ (ComputableInPolyTime.const _) (by ppt)
    rw [isOraclePPT_iff_exists_polyBounded_computesOracleInTimeAndQueries] at hppt
    obtain ⟨T₀, _, _, _, hc, _⟩ := hppt
    refine not_staticallySecureWithin_of_unregisteredPartner unregEchoProtocol pf [] [true] [] []
      ⟨0, (T₀ 0 0, 3), by simp [unregEchoProtocol, mkTrivialProtocol, Protocol.TooLong],
        by simp [unregEchoProtocol, mkTrivialProtocol, Protocol.TooLong],
        by decide, unregEcho_step_char 0,
        ⟨Game.withinOracleTime_iff.mpr ⟨T₀, le_rfl, hc⟩, withinQueries_singleDeliverAdv _ _ _ _ _⟩,
        by norm_num⟩
  have hasym : ¬ unregEchoProtocol.StaticallySecure := by
    refine not_staticallySecure_of_unregisteredPartner unregEchoProtocol [] [true] [] [] (by decide)
      (Filter.Frequently.of_forall fun n =>
        ⟨by simp [unregEchoProtocol, mkTrivialProtocol, Protocol.TooLong],
          by simp [unregEchoProtocol, mkTrivialProtocol, Protocol.TooLong],
          unregEcho_step_char n⟩)
  exact ⟨hwithinQ, hwithinTQ, hasym⟩

private def zeroKeyProtocol : Protocol :=
  mkTrivialProtocol id (fun _ => 1)
    (fun input => pure ⟨[], [], .finished, input.user, List.replicate input.parameter false⟩)
    (by ppt) (by ppt) (by ppt)
    (fun _ out hout _ => by
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
      subst hout; simp)
    (fun _ out hout => by simp_all)

private theorem zeroKey_step_char (n : ℕ) :
    ∀ ttp ∈ (ProbComp.eval (zeroKeyProtocol.ttpInit n)).support,
      ∀ rh ∈ (ProbComp.eval (zeroKeyProtocol.registerHonest ⟨n, ttp, [], []⟩)).support,
      ∀ out ∈ (ProbComp.eval (zeroKeyProtocol.step ⟨n, [], rh.output, .left, [], []⟩)).support,
        out.phase = .finished ∧ out.message = [] ∧ out.partner = [] ∧
          out.key = List.replicate n false := by
  intro ttp _ rh _ out hout
  simp only [zeroKeyProtocol, mkTrivialProtocol, ProbComp.eval_pure,
    PMF.mem_support_pure_iff] at hout
  subst hout
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem zeroKey_two_queries_vs_three (idl : ℕ → Idealization) :
    zeroKeyProtocol.IdealSecureWithin idl (fun n (_ : Unit) adv => Game.WithinQueries n 2 adv)
        (fun _ _ => 0) ∧
      (let expected := encDeliverReply ⟨[], .finished, [], some [false]⟩
       let adv := singleDeliverAdv [] [] (fun _ => expected.length + 1) (fun _ r => r == expected)
       Game.WithinQueries 1 3 adv ∧
         zeroKeyProtocol.staticAdvantage (fun _ _ => .fresh) adv 1 = 1 / 2) := by
  refine ⟨idealSecureWithin_two_queries zeroKeyProtocol idl,
    withinQueries_singleDeliverAdv _ _ _ _ 1, ?_⟩
  have h := staticAdvantage_singleDeliver_predictableKey_fresh_eq zeroKeyProtocol 1
    (fun _ _ => .fresh) [] [] [] [false]
    (by simp [zeroKeyProtocol, mkTrivialProtocol, Protocol.TooLong])
    (by simp [zeroKeyProtocol, mkTrivialProtocol, Protocol.TooLong])
    (zeroKey_step_char 1) rfl
  rw [h]
  simp only [zeroKeyProtocol, mkTrivialProtocol, id_eq]
  exact NNReal.eq (by rw [NNReal.coe_sub (inv_le_one_of_one_le₀ (by norm_num))]; norm_num)

private theorem zeroKey_adv_zero_and_two :
    (let expected0 := encDeliverReply ⟨[], .finished, [], some []⟩
     let adv0 := singleDeliverAdv [] [] (fun _ => expected0.length + 1) (fun _ r => r == expected0)
     zeroKeyProtocol.staticAdvantage (fun _ _ => .fresh) adv0 0 = 0) ∧
    (let expected2 := encDeliverReply ⟨[], .finished, [], some [false, false]⟩
     let adv2 := singleDeliverAdv [] [] (fun _ => expected2.length + 1) (fun _ r => r == expected2)
     zeroKeyProtocol.staticAdvantage (fun _ _ => .fresh) adv2 2 = 3 / 4) := by
  refine ⟨?_, ?_⟩
  · have h := staticAdvantage_singleDeliver_predictableKey_fresh_eq zeroKeyProtocol 0
      (fun _ _ => .fresh) [] [] [] []
      (by simp [zeroKeyProtocol, mkTrivialProtocol, Protocol.TooLong])
      (by simp [zeroKeyProtocol, mkTrivialProtocol, Protocol.TooLong])
      (zeroKey_step_char 0) rfl
    simpa [zeroKeyProtocol, mkTrivialProtocol] using h
  · intro expected2 adv2
    have h := staticAdvantage_singleDeliver_predictableKey_fresh_eq zeroKeyProtocol 2
      (fun _ _ => .fresh) [] [] [] [false, false]
      (by simp [zeroKeyProtocol, mkTrivialProtocol, Protocol.TooLong])
      (by simp [zeroKeyProtocol, mkTrivialProtocol, Protocol.TooLong])
      (zeroKey_step_char 2) rfl
    change zeroKeyProtocol.staticAdvantage (fun _ _ => .fresh) adv2 2 = _ at h
    rw [h]
    simp only [zeroKeyProtocol, mkTrivialProtocol, id_eq]
    exact NNReal.eq (by rw [NNReal.coe_sub (inv_le_one_of_one_le₀ (by norm_num))]; norm_num)

private theorem zeroKey_breaks_and_exposed (pf : PartnerFunction) :
    (¬ zeroKeyProtocol.StaticallySecureWithin pf Game.WithinQueries (fun _ _ => 1 / 4)) ∧
      (¬ zeroKeyProtocol.StaticallySecure) ∧
      (zeroKeyProtocol.IdealSecureWithin
        (fun _ => { partner := fun _ => .vulnerable, exposed := fun _ _ => true })
        (Game.WithinTimeAndQueries encBool) (fun _ _ => 0)) ∧
      (let errPrefix := encDeliverReply ⟨[], .finished, [], none⟩
       let adv := singleDeliverAdv [] [] (fun _ => errPrefix.length + 1) (fun _ r => r != errPrefix)
       zeroKeyProtocol.idealAdvantage
         (fun _ => { partner := fun _ => .vulnerable, exposed := fun _ _ => false })
         adv 1 = 1) := by
  refine ⟨?_, ?_, idealSecureWithin_vulnerable_exposed zeroKeyProtocol _, ?_⟩
  · refine not_staticallySecureWithin_of_predictableKey zeroKeyProtocol pf [] [] [] []
      (fun m => List.replicate m false)
      ⟨1, 3, by simp [zeroKeyProtocol, mkTrivialProtocol, Protocol.TooLong],
        by simp [zeroKeyProtocol, mkTrivialProtocol, Protocol.TooLong], zeroKey_step_char 1,
        withinQueries_singleDeliverAdv _ _ _ _ _, ?_⟩
    have hlt : (1 / 4 : ℝ≥0) < 1 - (2 ^ 1 : ℝ≥0)⁻¹ := by
      rw [← NNReal.coe_lt_coe, NNReal.coe_sub (by norm_num)]
      norm_num
    simpa [zeroKeyProtocol, mkTrivialProtocol] using hlt
  · refine not_staticallySecure_of_predictableKey zeroKeyProtocol [] [] [] []
      (fun m => List.replicate m false) (by ppt)
      ((Filter.eventually_atTop.mpr ⟨1, fun n hn => ⟨hn,
        by simp [zeroKeyProtocol, mkTrivialProtocol, Protocol.TooLong],
        by simp [zeroKeyProtocol, mkTrivialProtocol, Protocol.TooLong],
        zeroKey_step_char n⟩⟩).frequently)
  · refine idealAdvantage_vulnerable_unexposed_eq_one zeroKeyProtocol 1 [] [] [] []
      (by simp [zeroKeyProtocol, mkTrivialProtocol, Protocol.TooLong])
      (by simp [zeroKeyProtocol, mkTrivialProtocol, Protocol.TooLong]) ?_
    intro ttp htt rh hrh out hout
    have h := zeroKey_step_char 1 ttp htt rh hrh out hout
    exact ⟨h.1, h.2.1, h.2.2.1⟩

end CslibFrontierTests.Crypto.ConcreteAuthenticatedKeyExchange
