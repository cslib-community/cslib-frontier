/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Concrete
import CslibFrontierTests.Crypto.UCDHKeyExchange

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUcDhke

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC CslibFrontierTests.Crypto.UCDHKeyExchange
open scoped NNReal ENNReal

private def testGen23 : ℕ → ProbComp schnorrDecodableGroups.Desc := fun _ => pure d23

private noncomputable def testGen47 : ℕ → ProbComp twoSchnorrGroups.Desc := fun _ => pure td47

private def corruptZeroAdv :
    ExecAdversary 2 KeGroupInput (twoSchnorrGroups.Desc ⊕ List Bool)
      DhNetQ (DhNetR twoSchnorrGroups) PUnit PUnit :=
  fun _ _ =>
    { State := PUnit
      init := pure PUnit.unit
      handle := fun _ s => pure (PUnit.unit, s) }

private def corruptZeroMultiAdv :
    ExecAdversary 2 (SubSessionInput Bool KeGroupInput) (twoSchnorrGroups.Desc ⊕ List Bool)
      (DhMultiNetQ Bool) (DhNetR twoSchnorrGroups) PUnit PUnit :=
  fun _ _ =>
    { State := PUnit
      init := pure PUnit.unit
      handle := fun _ s => pure (PUnit.unit, s) }

private def corruptZeroEnv :
    Environment 2 KeGroupInput (twoSchnorrGroups.Desc ⊕ List Bool) PUnit PUnit :=
  fun _ _ => pure false

private def corruptZeroMultiEnv :
    Environment 2 (SubSessionInput Bool KeGroupInput) (twoSchnorrGroups.Desc ⊕ List Bool)
      PUnit PUnit :=
  fun _ _ => pure false

private theorem dh_corrupt_c0_advantage_eq_zero (κ : ℕ) :
    Game.advantage
      (ucGame (dhReal twoSchnorrGroups testGen47) corruptZeroAdv
        ⟨{0}, corruptZeroEnv, []⟩ κ)
      (ucGame (fkeGroup twoSchnorrGroups testGen47).toProtocol
        (compSim (dhSim twoSchnorrGroups) corruptZeroAdv)
        ⟨{0}, corruptZeroEnv, []⟩ κ) = 0 := by
  have hbound :=
    (dh_corrupt_indistinguishableWithin twoSchnorrGroups testGen47 corruptZeroAdv ucWithinCalls)
      κ 0 ⟨{0}, corruptZeroEnv, []⟩
      ⟨⟨0, by simp⟩, OracleComp.IsCostBounded.pure false 0⟩
  exact le_antisymm hbound bot_le

private theorem dhMulti_corrupt_c0_advantage_eq_zero (κ : ℕ) :
    Game.advantage
      (ucGame (dhMultiReal twoSchnorrGroups testGen47 Bool) corruptZeroMultiAdv
        ⟨{0}, corruptZeroMultiEnv, []⟩ κ)
      (ucGame (fkeGroupMulti twoSchnorrGroups testGen47 Bool).toProtocol
        (compSim (dhMultiSim twoSchnorrGroups Bool) corruptZeroMultiAdv)
        ⟨{0}, corruptZeroMultiEnv, []⟩ κ) = 0 := by
  have hbound :=
    (dhMulti_corrupt_indistinguishableWithin twoSchnorrGroups testGen47 Bool corruptZeroMultiAdv
      ucWithinCalls) κ 0 ⟨{0}, corruptZeroMultiEnv, []⟩
      ⟨⟨0, by simp⟩, OracleComp.IsCostBounded.pure false 0⟩
  exact le_antisymm hbound bot_le

private theorem twoSchnorrGroups_order_bits_le :
    ∀ d : twoSchnorrGroups.Desc, (Encoding.encNat (twoSchnorrGroups.order d)).length ≤ 5 := by
  rintro ⟨d, rfl | rfl⟩
  · change (Encoding.encNat 11).length ≤ 5; decide
  · change (Encoding.encNat 23).length ≤ 5; decide

private theorem twoSchnorrGroups_dhSim_budget_test (κ : ℕ) (C : Finset (Fin 2)) :
    (dhSim twoSchnorrGroups κ C).IsBounded (2 * (κ + 5) + 3) :=
  dhSim_isBounded twoSchnorrGroups twoSchnorrGroups_order_bits_le κ C

private theorem twoSchnorrGroups_dhSim_budget_k8 (C : Finset (Fin 2)) :
    (dhSim twoSchnorrGroups 8 C).IsBounded 29 := by
  simpa using twoSchnorrGroups_dhSim_budget_test 8 C

private theorem twoSchnorrGroups_dhMultiSim_budget_test (κ : ℕ) (C : Finset (Fin 2)) :
    (dhMultiSim twoSchnorrGroups Bool κ C).IsBounded (2 * (κ + 5) + 3) :=
  dhMultiSim_isBounded twoSchnorrGroups twoSchnorrGroups_order_bits_le Bool κ C

private theorem twoSchnorrGroups_dhMultiSim_budget_k8 (C : Finset (Fin 2)) :
    (dhMultiSim twoSchnorrGroups Bool 8 C).IsBounded 29 := by
  simpa using twoSchnorrGroups_dhMultiSim_budget_test 8 C

private theorem twoSchnorrGroups_flushBackdoor_len_le
    (C : Finset (Fin 2)) (d : twoSchnorrGroups.Desc) (e : DhExps) (auth : DuplexState) :
    (dhFlushBackdoor twoSchnorrGroups C d e auth).length ≤ 2 :=
  dhFlushBackdoor_length_le twoSchnorrGroups C d e auth

private theorem expectedInvOrder_testGen47_le (κ : ℕ) :
    (∑' d, (testGen47 κ).eval d * (twoSchnorrGroups.order d : ℝ≥0∞)⁻¹).toNNReal ≤
      (23 : ℝ≥0)⁻¹ := by
  refine expectedInvOrder_le_inv_of_order_ge twoSchnorrGroups testGen47 (by decide) ?_
  intro d hd
  dsimp only [testGen47] at hd
  erw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hd
  subst hd
  rfl

private theorem eq_pure_of_isQueryBounded_zero {ι : Type*} {spec : OracleSpec ι} {α : Type*}
    {p : OracleComp spec α} (h : OracleComp.IsQueryBounded p 0) : ∃ a, p = pure a := by
  generalize hn : (0 : ℕ) = n at h
  cases h with
  | pure a _ => exact ⟨a, rfl⟩
  | liftBind _ _ m _ => exact False.elim (by omega)

private noncomputable def approxConstantDDHWithin (F : DecodablePrimeOrderGroupFamily) :
    ℕ → Unit → F.toPrimeOrderGroupFamily.DDHDistinguisher → Prop :=
  fun κ _ D => ∃ b : Bool, ∀ d u v w,
    Game.advantage (ProbComp.eval (D κ d u v w)) (PMF.pure b) ≤ (3 : ℝ≥0) / 2 ^ κ

private theorem zeroQuery_dhMultiDistinguisher_constant (κ : ℕ) (_ : Unit)
    (test : UCTest 2 (SubSessionInput Bool KeGroupInput) (twoSchnorrGroups.Desc ⊕ List Bool)
      (DhMultiRealQ Bool) (DhMultiRealR twoSchnorrGroups))
    (hZ : ucWithinCalls κ 0 test) (_ : test.corrupted = ∅) :
    approxConstantDDHWithin twoSchnorrGroups κ ()
      (dhMultiDistinguisherOfQueryBounded twoSchnorrGroups Bool (fun _ => 0)
        (dummyAdversary 2 (DhMultiRealQ Bool) (DhMultiRealR twoSchnorrGroups))
        test.env test.aux) := by
  obtain ⟨b, hb⟩ := eq_pure_of_isQueryBounded_zero hZ
  refine ⟨b, fun d u v w => ?_⟩
  have hmulti : ∀ blocks,
      ProbComp.eval (dhMultiMultiDDHDistinguisher twoSchnorrGroups Bool (fun _ => 0)
        (dummyAdversary 2 (DhMultiRealQ Bool) (DhMultiRealR twoSchnorrGroups))
        test.env test.aux κ d blocks) = PMF.pure b := by
    intro blocks
    have hlink :
        (dhMultiChallenge twoSchnorrGroups Bool (fun _ => 0) κ ∅).link
            (absorbAdversary ∅
              (dummyAdversary 2 (DhMultiRealQ Bool) (DhMultiRealR twoSchnorrGroups))
              test.env κ test.aux) =
          ProbOracleComp.sample
            (dhMultiChallenge twoSchnorrGroups Bool (fun _ => 0) κ ∅).init >>=
              fun _ => pure b := by
      rw [absorbAdversary_dummy, hb, Machine.link]
      simp only [Machine.runFrom_pure, map_pure]
    dsimp only [dhMultiMultiDDHDistinguisher, dhMultiMultiDDHDistinguisherProg]
    rw [hlink]
    simp only [OracleComp.interpret_bind, OracleComp.interpret_pure,
      ProbOracleComp.interpret_sample, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]
  have hiid :
      (do
        let blocks ← Probability.PMF.iid
          (twoSchnorrGroups.toPrimeOrderGroupFamily.ddhShiftAndRerandomizeLaw d 1 u v w) 1
        ProbComp.eval (dhMultiMultiDDHDistinguisher twoSchnorrGroups Bool (fun _ => 0)
          (dummyAdversary 2 (DhMultiRealQ Bool) (DhMultiRealR twoSchnorrGroups))
          test.env test.aux κ d (List.ofFn blocks))) = PMF.pure b := by
    simp only [Probability.PMF.monad_bind_eq_bind, hmulti, PMF.bind_const]
  have hle :=
    PrimeOrderGroupFamily.advantage_ddhShiftAndRerandomizeLaw_multiDDHToDDHDistinguisher_le
      (F := twoSchnorrGroups.toPrimeOrderGroupFamily) (fun _ => 0 + 1) (fun _ => 1)
      (dhMultiMultiDDHDistinguisher twoSchnorrGroups Bool (fun _ => 0)
        (dummyAdversary 2 (DhMultiRealQ Bool) (DhMultiRealR twoSchnorrGroups))
        test.env test.aux) κ d u v w
  rw [hiid, Game.advantage_comm] at hle
  dsimp only [dhMultiDistinguisherOfQueryBounded]
  refine hle.trans_eq ?_
  congr 1; norm_num

private theorem approxConstantDDHWithin_indistinguishable
    (gen : ℕ → ProbComp twoSchnorrGroups.Desc) :
    Game.IndistinguishableWithin
      (twoSchnorrGroups.toPrimeOrderGroupFamily.ddhRealGame fun n => (gen n).eval)
      (twoSchnorrGroups.toPrimeOrderGroupFamily.ddhRandomGame fun n => (gen n).eval)
      (approxConstantDDHWithin twoSchnorrGroups) (fun κ _ => (6 : ℝ≥0) / 2 ^ κ) := by
  intro κ _ D ⟨b, hb⟩
  have hreal : Game.advantage
      (twoSchnorrGroups.toPrimeOrderGroupFamily.ddhRealGame (fun n => (gen n).eval) D κ)
      (PMF.pure b) ≤ (3 : ℝ≥0) / 2 ^ κ := by
    dsimp only [PrimeOrderGroupFamily.ddhRealGame, Game.withSetup]
    simp only [eval_ddhRealExperiment]
    rw [← PMF.bind_const ((gen κ).eval) (PMF.pure b)]
    refine Game.advantage_bind_le_nnreal (gen κ).eval _ _ fun d => ?_
    rw [← PMF.bind_const
      (Probability.PMF.uniformOfFintype (ZMod (twoSchnorrGroups.order d))) (PMF.pure b)]
    refine Game.advantage_bind_le_nnreal _ _ _ fun a => ?_
    rw [← PMF.bind_const
      (Probability.PMF.uniformOfFintype (ZMod (twoSchnorrGroups.order d))) (PMF.pure b)]
    exact Game.advantage_bind_le_nnreal _ _ _ fun b' => hb d _ _ _
  have hrand : Game.advantage (PMF.pure b)
      (twoSchnorrGroups.toPrimeOrderGroupFamily.ddhRandomGame (fun n => (gen n).eval) D κ) ≤
      (3 : ℝ≥0) / 2 ^ κ := by
    rw [Game.advantage_comm]
    dsimp only [PrimeOrderGroupFamily.ddhRandomGame, Game.withSetup]
    simp only [eval_ddhRandomExperiment]
    rw [← PMF.bind_const ((gen κ).eval) (PMF.pure b)]
    refine Game.advantage_bind_le_nnreal (gen κ).eval _ _ fun d => ?_
    rw [← PMF.bind_const
      (Probability.PMF.uniformOfFintype (ZMod (twoSchnorrGroups.order d))) (PMF.pure b)]
    refine Game.advantage_bind_le_nnreal _ _ _ fun a => ?_
    rw [← PMF.bind_const
      (Probability.PMF.uniformOfFintype (ZMod (twoSchnorrGroups.order d))) (PMF.pure b)]
    refine Game.advantage_bind_le_nnreal _ _ _ fun b' => ?_
    rw [← PMF.bind_const
      (Probability.PMF.uniformOfFintype (ZMod (twoSchnorrGroups.order d))) (PMF.pure b)]
    exact Game.advantage_bind_le_nnreal _ _ _ fun c => hb d _ _ _
  exact (Game.advantage_triangle _ (PMF.pure b) _).trans
    ((add_le_add hreal hrand).trans_eq (by ring))

private theorem dhMulti_zeroQuery_concrete_regime_lt_one :
    Game.IndistinguishableWithin
      (ucDummyGame (dhMultiReal twoSchnorrGroups testGen47 Bool))
      (ucGame (fkeGroupMulti twoSchnorrGroups testGen47 Bool).toProtocol
        (dhMultiSim twoSchnorrGroups Bool))
      (fun κ (_ : Unit) test => ucWithinCalls κ 0 test)
      (fun κ _ =>
        (6 : ℝ≥0) / 2 ^ κ +
          (∑' d, (testGen47 κ).eval d * (twoSchnorrGroups.order d : ℝ≥0∞)⁻¹).toNNReal +
          (10 * ((0 : ℕ) + 1) : ℝ≥0) / 2 ^ κ) ∧
    ((6 : ℝ≥0) / 2 ^ 8 +
      (∑' d, (testGen47 8).eval d * (twoSchnorrGroups.order d : ℝ≥0∞)⁻¹).toNNReal +
      (10 * ((0 : ℕ) + 1) : ℝ≥0) / 2 ^ 8 ≤ (23 : ℝ≥0)⁻¹ + 16 / 256) ∧
    ((23 : ℝ≥0)⁻¹ + 16 / 256 < (1 : ℝ≥0)) := by
  have hmulti :=
    dhMulti_dummy_indistinguishableWithin_of_ddh_of_reduction_within twoSchnorrGroups testGen47 Bool
      (WithinUC := fun κ (_ : Unit) test => ucWithinCalls κ 0 test)
      (WithinDDH := approxConstantDDHWithin twoSchnorrGroups)
      (εDDH := fun κ _ => (6 : ℝ≥0) / 2 ^ κ)
      (fun _ _ => 0) (fun _ _ => ())
      (fun _ _ _ hW _ => hW)
      (approxConstantDDHWithin_indistinguishable testGen47)
      zeroQuery_dhMultiDistinguisher_constant
  refine ⟨hmulti, ?_, by norm_num⟩
  have hinv := expectedInvOrder_testGen47_le 8
  calc (6 : ℝ≥0) / 2 ^ 8 +
        (∑' d, (testGen47 8).eval d * (twoSchnorrGroups.order d : ℝ≥0∞)⁻¹).toNNReal +
        (10 * ((0 : ℕ) + 1) : ℝ≥0) / 2 ^ 8
      = (∑' d, (testGen47 8).eval d * (twoSchnorrGroups.order d : ℝ≥0∞)⁻¹).toNNReal +
        16 / 256 := by rw [add_right_comm, add_comm]; congr 1; norm_num
    _ ≤ (23 : ℝ≥0)⁻¹ + 16 / 256 := add_le_add hinv le_rfl

private def pow23Bits (a : ℕ) : List Bool := ((2 ^ a) % 23).bits

private def findExp23 (u : List Bool) : Option ℕ :=
  (List.range 11).find? fun a => pow23Bits a == u

private def d23Check (_ : schnorrDecodableGroups.Desc) (u v w : List Bool) : Bool :=
  match findExp23 u, findExp23 v with
  | some a, some b => w == pow23Bits ((a * b) % 11)
  | _, _ => false

example : d23Check d23 (pow23Bits 3) (pow23Bits 4) (pow23Bits 1) = true := by decide

example : d23Check d23 (pow23Bits 3) (pow23Bits 4) (pow23Bits 2) = false := by decide

example : d23Check d23 (pow23Bits 3) (pow23Bits 4) [true, false, true] = false := by decide

private theorem encode_pow23 (a : ZMod (schnorrDecodableGroups.order d23)) :
    schnorrDecodableGroups.encode d23 (a • schnorrDecodableGroups.generator d23) =
      pow23Bits a.val := by
  have hlhs : a • schnorrDecodableGroups.generator d23 =
      (a.val : ZMod (schnorrDecodableGroups.order d23)) • schnorrDecodableGroups.generator d23 := by
    rw [ZMod.natCast_zmod_val a]
  rw [hlhs, ← schnorrDecodableGroups.smul_encode d23 a.val]
  have hgen :
      schnorrDecodableGroups.encode d23 (schnorrDecodableGroups.generator d23) = (2 : ℕ).bits := by
    decide
  rw [hgen]
  simp [schnorrDecodableGroups, schnorrGroups, SchnorrGroup.smul, d23,
    Turing.MultiTapeTM.ofBits, pow23Bits]

private theorem findExp23_pow23 {a : ℕ} (ha : a < 11) :
    findExp23 (pow23Bits a) = some a := by
  interval_cases a <;> decide

private theorem d23Check_real (κ : ℕ) :
    ∀ d ∈ (testGen23 κ).eval.support,
      ∀ a b : ZMod (schnorrDecodableGroups.order d),
        d23Check d
          (schnorrDecodableGroups.encode d (a • schnorrDecodableGroups.generator d))
          (schnorrDecodableGroups.encode d (b • schnorrDecodableGroups.generator d))
          (schnorrDecodableGroups.encode d ((a * b) • schnorrDecodableGroups.generator d)) =
            true := by
  intro d hd a b
  simp only [testGen23, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hd
  subst hd
  rw [encode_pow23 a, encode_pow23 b, encode_pow23 (a * b)]
  have ha : a.val < 11 := by
    change a.val < schnorrDecodableGroups.order d23
    exact a.val_lt
  have hb : b.val < 11 := by
    change b.val < schnorrDecodableGroups.order d23
    exact b.val_lt
  have hm : (a * b).val = (a.val * b.val) % 11 := by
    change (a * b).val = (a.val * b.val) % schnorrDecodableGroups.order d23
    exact ZMod.val_mul a b
  dsimp only [d23Check]
  rw [findExp23_pow23 ha, findExp23_pow23 hb, hm]
  simp

private theorem d23Check_uniq (κ : ℕ) :
    ∀ d ∈ (testGen23 κ).eval.support,
      ∀ u v w₁ w₂ : List Bool,
        d23Check d u v w₁ = true → d23Check d u v w₂ = true → w₁ = w₂ := by
  intro d _ u v w₁ w₂ h1 h2
  dsimp only [d23Check] at h1 h2
  cases hu : findExp23 u <;> cases hv : findExp23 v <;> simp_all

private theorem expectedInvOrder_testGen23_eq (κ : ℕ) :
    (∑' d, (testGen23 κ).eval d * (schnorrDecodableGroups.order d : ℝ≥0∞)⁻¹).toNNReal =
      (11 : ℝ≥0)⁻¹ := by
  have hsum :
      (∑' d : schnorrDecodableGroups.Desc,
          (testGen23 κ).eval d * (schnorrDecodableGroups.order d : ℝ≥0∞)⁻¹) =
        (11 : ℝ≥0∞)⁻¹ := by
    simp [testGen23, tsum_eq_single d23, show schnorrDecodableGroups.order d23 = 11 by rfl]
  rw [hsum]
  simp only [ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]

private theorem dhKeyCheckEnv_withinCalls_q7 (aux : List Bool) (κ : ℕ) :
    ucWithinCalls κ 7
      { corrupted := ∅
        env := dhKeyCheckEnv schnorrDecodableGroups d23Check
        aux := aux } :=
  dhKeyCheckEnv_withinCalls schnorrDecodableGroups d23Check ∅ aux (le_refl 7)

private theorem not_dh_indistinguishable_half
    (S : ExecAdversary 2 KeGroupInput (schnorrDecodableGroups.Desc ⊕ List Bool) KeBackdoor
      (KeGroupStatus schnorrDecodableGroups) DhRealQ (DhRealR schnorrDecodableGroups)) :
    ¬ Game.IndistinguishableWithin
      (ucDummyGame (dhReal schnorrDecodableGroups testGen23))
      (ucGame (fkeGroup schnorrDecodableGroups testGen23).toProtocol S)
      ucWithinCalls (fun _ _ => (1 : ℝ≥0) / 2) := by
  refine not_dh_indistinguishableWithin_ucWithinCalls_of_check
    schnorrDecodableGroups testGen23 S d23Check [] (κ := 0) (qZ := 7) (le_refl 7)
    (d23Check_real 0) (d23Check_uniq 0) ?_
  rw [expectedInvOrder_testGen23_eq 0]
  norm_num

private theorem not_dh_indistinguishable_lt_ten_elevenths
    (S : ExecAdversary 2 KeGroupInput (schnorrDecodableGroups.Desc ⊕ List Bool) KeBackdoor
      (KeGroupStatus schnorrDecodableGroups) DhRealQ (DhRealR schnorrDecodableGroups))
    {ε : ℕ → ℕ → ℝ≥0} {κ qZ : ℕ} (hq : 7 ≤ qZ) (hε : ε κ qZ < 10 / 11) :
    ¬ Game.IndistinguishableWithin
      (ucDummyGame (dhReal schnorrDecodableGroups testGen23))
      (ucGame (fkeGroup schnorrDecodableGroups testGen23).toProtocol S)
      ucWithinCalls ε := by
  refine not_dh_indistinguishableWithin_ucWithinCalls_of_check
    schnorrDecodableGroups testGen23 S d23Check [] hq
    (d23Check_real κ) (d23Check_uniq κ) ?_
  rw [expectedInvOrder_testGen23_eq κ]
  calc ε κ qZ + (11 : ℝ≥0)⁻¹ < 10 / 11 + 11⁻¹ := add_lt_add_of_lt_of_le hε le_rfl
    _ = 1 := by norm_num

end CslibFrontierTests.Crypto.ConcreteUcDhke
