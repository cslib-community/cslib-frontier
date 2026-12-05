/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Computational.AuthenticatedKeyExchange.Concrete
import CslibFrontier.Tactic.PPT

/-!
# Concrete authenticated key exchange tests

End-to-end checks exercising `Cslib.Crypto.AKE` concrete bounds and separations:
* session-finishing `freshSelfProtocol` under `StaticallySecureWithin` and `StaticallySecure`;
* `Protocol.TooLong` guard isolation comparing `tooLongLeakProtocol` to an arbitrary `TooLong` twin;
* sharp `q ≤ 2` zero-advantage threshold vs `3`-query `singleDeliverAdv` breaks;
* singleton key-space (`keyLength n = 0`) zero-advantage invariance;
* `= 1` unregistered-partner breaks, exact `0` / `1 / 2` / `3 / 4` predictable-key advantages, and
  the `1` vs `0` separation for `Idealization.exposed`.
-/

public section

namespace Cslib.Crypto.AKE.Tests

open Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open scoped NNReal

theorem freshSelf_withinQueries_zero :
    freshSelfProtocol.StaticallySecureWithin (fun _ _ => .fresh) Game.WithinQueries
      (fun _ _ => 0) :=
  freshSelfProtocol_staticallySecureWithin Game.WithinQueries

theorem freshSelf_withinTimeAndQueries_zero :
    freshSelfProtocol.StaticallySecureWithin (fun _ _ => .fresh)
      (Game.WithinTimeAndQueries encBool) (fun _ _ => 0) :=
  freshSelfProtocol_staticallySecureWithin (Game.WithinTimeAndQueries encBool)

theorem freshSelf_idealAdvantage_fresh_zero (adv : Adversary) (n : ℕ) :
    freshSelfProtocol.idealAdvantage (fun _ => { partner := fun _ => .fresh }) adv n = 0 := by
  rw [Protocol.idealAdvantage_partner_eq_staticAdvantage]
  exact idealAdvantage_fresh_eq_zero_of_freshUserKey freshSelfProtocol n
    (outputsFreshUserKey_freshSelfProtocol n) adv

theorem freshSelf_asymptotic_secure : freshSelfProtocol.StaticallySecure :=
  freshSelfProtocol_staticallySecure

private def unguardedAbortTwin : Protocol where
  keyLength := fun _ => 1
  ttpInit := fun _ => pure []
  registerHonest := fun input => pure ⟨input.ttp, []⟩
  registerCorrupt := fun input => pure ⟨input.ttp, []⟩
  ttpStep := fun input => pure ⟨input.ttp, []⟩
  step := fun input =>
    if 0 < input.message.length then pure ⟨[], [], .finished, [false], [true]⟩
    else pure ⟨[], [], .aborted, [], []⟩
  keyLength_polyTime := by ppt
  ttpInit_ppt := by ppt
  registerHonest_ppt := by ppt
  registerCorrupt_ppt := by ppt
  ttpStep_ppt := by ppt
  step_ppt := by ppt
  key_length := fun _ out hout hfin => by
    split_ifs at hout with hlen
    · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
      subst hout; rfl
    · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
      subst hout; cases hfin
  sizeBound := fun _ => 0
  sizeBound_polyTime := by ppt
  registerHonest_ttp_length := fun _ _ hout => by simp_all
  registerHonest_output_length := fun _ _ hout => by simp_all
  registerCorrupt_ttp_length := fun _ _ hout => by simp_all
  ttpStep_ttp_length := fun _ _ hout => by simp_all
  step_state_length := fun _ out hout => by
    split_ifs at hout <;> simp_all

private theorem tooLongLeak_eq_twin_run (ideal : Option Idealization) (n : ℕ)
    (adv : Adversary) :
    ProbComp.eval (tooLongLeakProtocol.run ideal adv n) =
      ProbComp.eval (unguardedAbortTwin.run ideal adv n) := by
  refine eval_run_eq_of_step_eq_admissible tooLongLeakProtocol unguardedAbortTwin ideal n rfl rfl
    rfl (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun input hadm => ?_) adv
  have hlen : ¬ (0 < input.message.length) := by
    simpa [tooLongLeakProtocol, Protocol.TooLong] using hadm.2.2.2.2
  simp [tooLongLeakProtocol, unguardedAbortTwin, hlen]

theorem tooLongLeak_withinTimeAndQueries_zero (idl : ℕ → Idealization) :
    tooLongLeakProtocol.IdealSecureWithin idl (Game.WithinTimeAndQueries encBool)
      (fun _ _ => 0) :=
  tooLongLeakProtocol_idealSecureWithin idl (Game.WithinTimeAndQueries encBool)

theorem two_queries_zero_all (P : Protocol) (idl : ℕ → Idealization) :
    P.IdealSecureWithin idl (fun n (_ : Unit) adv => Game.WithinQueries n 2 adv)
      (fun _ _ => 0) :=
  idealSecureWithin_two_queries P idl

theorem singleDeliverAdv_three_queries (user msg : List Bool) (prefixLen : ℕ → ℕ)
    (pred : ℕ → List Bool → Bool) (n : ℕ) :
    Game.WithinQueries n 3 (singleDeliverAdv user msg prefixLen pred) :=
  withinQueries_singleDeliverAdv user msg prefixLen pred n

private def singletonZeroProtocol : Protocol where
  keyLength := fun _ => 0
  ttpInit := fun _ => pure []
  registerHonest := fun input => pure ⟨input.ttp, []⟩
  registerCorrupt := fun input => pure ⟨input.ttp, []⟩
  ttpStep := fun input => pure ⟨input.ttp, []⟩
  step := fun input => pure ⟨[], [], .finished, input.user, []⟩
  keyLength_polyTime := by ppt
  ttpInit_ppt := by ppt
  registerHonest_ppt := by ppt
  registerCorrupt_ppt := by ppt
  ttpStep_ppt := by ppt
  step_ppt := by ppt
  key_length := fun _ out hout _ => by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
    subst hout; rfl
  sizeBound := fun _ => 1
  sizeBound_polyTime := by ppt
  registerHonest_ttp_length := fun _ _ hout => by simp_all
  registerHonest_output_length := fun _ _ hout => by simp_all
  registerCorrupt_ttp_length := fun _ _ hout => by simp_all
  ttpStep_ttp_length := fun _ _ hout => by simp_all
  step_state_length := fun _ out hout => by simp_all

private theorem singletonZero_staticAdvantage_eq_zero (adv : Adversary) (n : ℕ) :
    singletonZeroProtocol.staticAdvantage (fun _ _ => .fresh) adv n = 0 := by
  refine staticAdvantage_fresh_eq_zero_of_keyLength_zero singletonZeroProtocol n rfl ?_ adv
  intro input _ out hout _
  simp only [singletonZeroProtocol, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
  subst hout; rfl

private def unregEchoProtocol : Protocol where
  keyLength := fun _ => 1
  ttpInit := fun _ => pure []
  registerHonest := fun input => pure ⟨input.ttp, []⟩
  registerCorrupt := fun input => pure ⟨input.ttp, []⟩
  ttpStep := fun input => pure ⟨input.ttp, []⟩
  step := fun _ => pure ⟨[], [], .finished, [true], [false]⟩
  keyLength_polyTime := by ppt
  ttpInit_ppt := by ppt
  registerHonest_ppt := by ppt
  registerCorrupt_ppt := by ppt
  ttpStep_ppt := by ppt
  step_ppt := by ppt
  key_length := fun _ out hout _ => by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
    subst hout; rfl
  sizeBound := fun _ => 1
  sizeBound_polyTime := by ppt
  registerHonest_ttp_length := fun _ _ hout => by simp_all
  registerHonest_output_length := fun _ _ hout => by simp_all
  registerCorrupt_ttp_length := fun _ _ hout => by simp_all
  ttpStep_ttp_length := fun _ _ hout => by simp_all
  step_state_length := fun _ out hout => by simp_all

private theorem unregEcho_singleDeliver_eq_one (pf : PartnerFunction) (n : ℕ) :
    let errPrefix := encDeliverReply ⟨[], .finished, [true], none⟩
    let adv := singleDeliverAdv [] [] (fun _ => errPrefix.length + 1) (fun _ r => r != errPrefix)
    unregEchoProtocol.staticAdvantage pf adv n = 1 := by
  refine staticAdvantage_singleDeliver_unregistered_eq_one unregEchoProtocol n pf [] [true] [] []
    (fun h => by simp [unregEchoProtocol, Protocol.TooLong] at h)
    (fun h => by simp [unregEchoProtocol, Protocol.TooLong] at h) (by decide) ?_
  intro ttp _ rh _ out hout
  simp only [unregEchoProtocol, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
  subst hout
  exact ⟨rfl, rfl, rfl⟩

private theorem unregEcho_breaks_withinQueries (pf : PartnerFunction) :
    ¬ unregEchoProtocol.StaticallySecureWithin pf Game.WithinQueries (fun _ _ => 1 / 2) := by
  refine not_staticallySecureWithin_of_unregisteredPartner unregEchoProtocol pf [] [true] [] []
    ⟨0, 3, by decide, by decide, by decide, ?_, withinQueries_singleDeliverAdv _ _ _ _ _,
      by norm_num⟩
  intro ttp _ rh _ out hout
  simp only [unregEchoProtocol, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
  subst hout
  exact ⟨rfl, rfl, rfl⟩

private theorem unregEcho_breaks_withinTimeAndQueries (pf : PartnerFunction) :
    ¬ unregEchoProtocol.StaticallySecureWithin pf (Game.WithinTimeAndQueries encBool)
      (fun _ _ => 1 / 2) := by
  let errPrefix := encDeliverReply ⟨[], .finished, [true], none⟩
  let adv := singleDeliverAdv [] [] (fun _ => errPrefix.length + 1) (fun _ r => r != errPrefix)
  have hppt : IsOraclePPT encBool adv :=
    isOraclePPT_singleDeliverAdv [] [] _ _ (ComputableInPolyTime.const _) (by ppt)
  have hcomp := hppt
  rw [isOraclePPT_iff_exists_polyBounded_computesOracleInTimeAndQueries] at hcomp
  obtain ⟨T₀, _, _, _, hc, _⟩ := hcomp
  refine not_staticallySecureWithin_of_unregisteredPartner unregEchoProtocol pf []
    [true] [] [] ⟨0, (T₀ 0 0, 3), by decide, by decide, by decide, ?_, ?_, by norm_num⟩
  · intro ttp _ rh _ out hout
    simp only [unregEchoProtocol, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
    subst hout
    exact ⟨rfl, rfl, rfl⟩
  · refine ⟨Game.withinOracleTime_iff.mpr ⟨T₀, le_rfl, hc⟩,
      withinQueries_singleDeliverAdv _ _ _ _ _⟩

private theorem unregEcho_not_staticallySecure : ¬ unregEchoProtocol.StaticallySecure := by
  refine not_staticallySecure_of_unregisteredPartner unregEchoProtocol [] [true] [] [] (by decide)
    fun n => ⟨fun h => by simp [unregEchoProtocol, Protocol.TooLong] at h,
      fun h => by simp [unregEchoProtocol, Protocol.TooLong] at h, ?_⟩
  intro ttp _ rh _ out hout
  simp only [unregEchoProtocol, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
  subst hout
  exact ⟨rfl, rfl, rfl⟩

private def zeroKeyProtocol : Protocol where
  keyLength := id
  ttpInit := fun _ => pure []
  registerHonest := fun input => pure ⟨input.ttp, []⟩
  registerCorrupt := fun input => pure ⟨input.ttp, []⟩
  ttpStep := fun input => pure ⟨input.ttp, []⟩
  step := fun input => pure ⟨[], [], .finished, input.user, List.replicate input.parameter false⟩
  keyLength_polyTime := by ppt
  ttpInit_ppt := by ppt
  registerHonest_ppt := by ppt
  registerCorrupt_ppt := by ppt
  ttpStep_ppt := by ppt
  step_ppt := by ppt
  key_length := fun input out hout _ => by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
    subst hout; simp
  sizeBound := fun _ => 1
  sizeBound_polyTime := by ppt
  registerHonest_ttp_length := fun _ _ hout => by simp_all
  registerHonest_output_length := fun _ _ hout => by simp_all
  registerCorrupt_ttp_length := fun _ _ hout => by simp_all
  ttpStep_ttp_length := fun _ _ hout => by simp_all
  step_state_length := fun _ out hout => by simp_all

private theorem zeroKey_step_char (n : ℕ) :
    ∀ ttp ∈ (ProbComp.eval (zeroKeyProtocol.ttpInit n)).support,
      ∀ rh ∈ (ProbComp.eval (zeroKeyProtocol.registerHonest ⟨n, ttp, [], []⟩)).support,
      ∀ out ∈ (ProbComp.eval (zeroKeyProtocol.step ⟨n, [], rh.output, .left, [], []⟩)).support,
        out.phase = .finished ∧ out.message = [] ∧ out.partner = [] ∧
          out.key = List.replicate n false := by
  intro ttp _ rh _ out hout
  simp only [zeroKeyProtocol, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
  subst hout
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem zeroKey_fresh_adv_zero :
    let expected := encDeliverReply ⟨[], .finished, [], some []⟩
    let adv := singleDeliverAdv [] [] (fun _ => expected.length + 1) (fun _ r => r == expected)
    zeroKeyProtocol.staticAdvantage (fun _ _ => .fresh) adv 0 = 0 := by
  have h := staticAdvantage_singleDeliver_predictableKey_fresh_eq zeroKeyProtocol 0
    (fun _ _ => .fresh) [] [] [] [] (by decide) (by decide) (zeroKey_step_char 0) rfl
  simpa [zeroKeyProtocol] using h

private theorem zeroKey_fresh_adv_one :
    let expected := encDeliverReply ⟨[], .finished, [], some [false]⟩
    let adv := singleDeliverAdv [] [] (fun _ => expected.length + 1) (fun _ r => r == expected)
    zeroKeyProtocol.staticAdvantage (fun _ _ => .fresh) adv 1 = 1 / 2 := by
  intro expected adv
  have h := staticAdvantage_singleDeliver_predictableKey_fresh_eq zeroKeyProtocol 1
    (fun _ _ => .fresh) [] [] [] [false] (by decide) (by decide) (zeroKey_step_char 1) rfl
  change zeroKeyProtocol.staticAdvantage (fun _ _ => .fresh) adv 1 = _ at h
  rw [h]
  simp only [zeroKeyProtocol, id_eq]
  exact NNReal.eq (by rw [NNReal.coe_sub (inv_le_one_of_one_le₀ (by norm_num))]; norm_num)

private theorem zeroKey_fresh_adv_two :
    let expected := encDeliverReply ⟨[], .finished, [], some [false, false]⟩
    let adv := singleDeliverAdv [] [] (fun _ => expected.length + 1) (fun _ r => r == expected)
    zeroKeyProtocol.staticAdvantage (fun _ _ => .fresh) adv 2 = 3 / 4 := by
  intro expected adv
  have h := staticAdvantage_singleDeliver_predictableKey_fresh_eq zeroKeyProtocol 2
    (fun _ _ => .fresh) [] [] [] [false, false] (by decide) (by decide) (zeroKey_step_char 2) rfl
  change zeroKeyProtocol.staticAdvantage (fun _ _ => .fresh) adv 2 = _ at h
  rw [h]
  simp only [zeroKeyProtocol, id_eq]
  exact NNReal.eq (by rw [NNReal.coe_sub (inv_le_one_of_one_le₀ (by norm_num))]; norm_num)

private theorem zeroKey_breaks_withinQueries (pf : PartnerFunction) :
    ¬ zeroKeyProtocol.StaticallySecureWithin pf Game.WithinQueries (fun _ _ => 1 / 4) := by
  refine not_staticallySecureWithin_of_predictableKey zeroKeyProtocol pf [] [] [] []
    (fun m => List.replicate m false)
    ⟨1, 3, by decide, by decide, zeroKey_step_char 1, withinQueries_singleDeliverAdv _ _ _ _ _, ?_⟩
  have hlt : (1 / 4 : ℝ≥0) < 1 - (2 ^ 1 : ℝ≥0)⁻¹ := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_sub (by norm_num)]
    norm_num
  simpa [zeroKeyProtocol] using hlt

private theorem zeroKey_not_staticallySecure : ¬ zeroKeyProtocol.StaticallySecure := by
  refine not_staticallySecure_of_predictableKey zeroKeyProtocol [] [] [] []
    (fun m => List.replicate m false) (by ppt) ?_ (Filter.eventually_atTop.mpr ⟨1, fun _ h => h⟩)
  intro n _
  exact ⟨fun h => by simp [zeroKeyProtocol, Protocol.TooLong] at h,
    fun h => by simp [zeroKeyProtocol, Protocol.TooLong] at h, zeroKey_step_char n⟩

private theorem zeroKey_exposed_secure :
    zeroKeyProtocol.IdealSecureWithin
      (fun _ => { partner := fun _ => .vulnerable, exposed := fun _ _ => true })
      (Game.WithinTimeAndQueries encBool) (fun _ _ => 0) :=
  idealSecureWithin_vulnerable_exposed zeroKeyProtocol (Game.WithinTimeAndQueries encBool)

private theorem zeroKey_unexposed_eq_one :
    let errPrefix := encDeliverReply ⟨[], .finished, [], none⟩
    let adv := singleDeliverAdv [] [] (fun _ => errPrefix.length + 1) (fun _ r => r != errPrefix)
    zeroKeyProtocol.idealAdvantage
      (fun _ => { partner := fun _ => .vulnerable, exposed := fun _ _ => false }) adv 1 = 1 := by
  refine idealAdvantage_vulnerable_unexposed_eq_one zeroKeyProtocol 1 [] [] [] []
    (by decide) (by decide) ?_
  intro ttp htt rh hrh out hout
  have h := zeroKey_step_char 1 ttp htt rh hrh out hout
  exact ⟨h.1, h.2.1, h.2.2.1⟩

end Cslib.Crypto.AKE.Tests
