/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Functionality.VSSConcrete

/-!
# Concrete UC tests for verifiable secret sharing (`fvss`)

Non-vacuous cross-`module` tests exercising `fvssAudit`, call-budget bounds, strict faithfulness,
`0`-error safety games, `= 1` safety breaks, deal-phase `Game.IndistinguishableWithin`,
leakage-lattice `UC.EmulatesWithin`, and exact `= 1` deal-leakage / honest-open separations.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUcVssFunctionality

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Game
open scoped NNReal

private def mod2Leak : ℕ → ℕ := fun x => x % 2

private def mod4Leak : ℕ → ℕ := fun x => x % 4

private def unitMap : ℕ → Unit := fun _ => ()

private theorem test_audit_polyBounded :
    (fvssAudit .strict 3 (0 : Fin 3) mod2Leak).toProtocol.PolyBounded 0 ∧
      (fvssAudit .equivocating 3 (0 : Fin 3) mod2Leak).toProtocol.PolyBounded 0 ∧
      (fvssAudit .forgeValid 3 (0 : Fin 3) mod2Leak).toProtocol.PolyBounded 0 :=
  ⟨fvssAudit_polyBounded .strict 3 0 mod2Leak,
   fvssAudit_polyBounded .equivocating 3 0 mod2Leak,
   fvssAudit_polyBounded .forgeValid 3 0 mod2Leak⟩

private theorem test_state_transitions :
    (VSSAuditState.onInput (n := 3) (S := ℕ) 0 0 (.deal 42) { vss := { corrupt := ∅ } }).1 =
        none ∧
      (VSSAuditState.onBackdoor (n := 3) (S := ℕ) (L := ℕ) 0 mod2Leak .strict .poll
        { vss := { corrupt := ∅ } }).1 = .status (VSSState.status mod2Leak { corrupt := ∅ }) := by
  decide

private theorem test_exec_budgets :
    (execMachine (fvss 2 0 ℕ ℕ mod2Leak).toProtocol (dummyAdversary 2 _ _) 0 {0}).IsBounded 2 ∧
      (exec (fvss 2 0 Bool Unit (fun _ => ())).toProtocol (dummyAdversary 2 _ _) {0}
        vssConsistAttack 0 []).IsQueryBounded (ucAbsorbBound 5 1) := by
  have hA1 := dummyAdversary_polyBounded 2
    (RoutedNetQ 2 (VSSInput ℕ) (VSSBackQ 2 ℕ))
    (RoutedNetR (VSSOutput ℕ) (VSSBackR 2 ℕ ℕ)) 0 ({0} : Finset (Fin 2))
  simp only [Polynomial.eval_one] at hA1
  have hA2 := dummyAdversary_polyBounded 2
    (RoutedNetQ 2 (VSSInput Bool) (VSSBackQ 2 Bool))
    (RoutedNetR (VSSOutput Bool) (VSSBackR 2 Bool Unit)) 0 ({0} : Finset (Fin 2))
  simp only [Polynomial.eval_one] at hA2
  exact ⟨execMachine_fvss_isBounded 0 mod2Leak (dummyAdversary 2 _ _) hA1,
    fvss_exec_isQueryBounded 0 (fun _ => ()) (dummyAdversary 2 _ _)
      (test := ⟨{0}, vssConsistAttack, []⟩) hA2 (vssConsistAttack_isQueryBounded 0 [])⟩

private theorem test_strict_faithfulness :
    exec (fvssAudit .strict 2 0 mod2Leak).toProtocol (dummyAdversary 2 _ _) ({1} : Finset (Fin 2))
        (vssDealEnv 0 (fun _ => 2) (vssDealLeakBody (fun _ => 0))) 0 [] =
      exec (fvss 2 0 ℕ ℕ mod2Leak).toProtocol (dummyAdversary 2 _ _) ({1} : Finset (Fin 2))
        (vssDealEnv 0 (fun _ => 2) (vssDealLeakBody (fun _ => 0))) 0 [] ∧
      Game.succProbability
        ((execVSSAuditState .strict (0 : Fin 2) (fun (_ : Bool) => ()) (dummyAdversary 2 _ _)
          ⟨{0}, vssConsistAttack, []⟩ 0).eval.map VSSAuditState.consistencyBroken) = 0 := by
  refine ⟨exec_fvssAudit_strict_eq_fvss 0 mod2Leak (dummyAdversary 2 _ _) _ {1} 0 [], ?_⟩
  have hle := fvss_consistency_succWithin (0 : Fin 2) (fun (_ : Bool) => ())
    (dummyAdversary 2 _ _) (fun κ (_ : Unit) => ucWithinCalls κ 5)
    0 () ⟨{0}, vssConsistAttack, []⟩ (vssConsistAttack_isQueryBounded 0 [])
  exact le_antisymm hle zero_le

private theorem test_strict_safety_succWithin :
    SuccWithin (vssConsistencyGame .strict (0 : Fin 2) (fun (_ : Bool) => ())
          (dummyAdversary 2 _ _))
        (fun κ (_ : Unit) => ucWithinCalls κ 5) (fun _ _ => 0) ∧
      SuccWithin (vssAgreementGame .strict (0 : Fin 2) (fun (_ : Bool) => ())
          (dummyAdversary 2 _ _))
        (fun κ (_ : Unit) => ucWithinCalls κ 7) (fun _ _ => 0) ∧
      SuccWithin (vssValidityGame .strict (0 : Fin 2) (fun (_ : Bool) => ())
          (dummyAdversary 2 _ _))
        (fun κ (_ : Unit) => ucWithinCalls κ 4) (fun _ _ => 0) :=
  ⟨fvss_consistency_succWithin 0 (fun (_ : Bool) => ()) (dummyAdversary 2 _ _)
      (fun κ (_ : Unit) => ucWithinCalls κ 5),
   fvss_agreement_succWithin 0 (fun (_ : Bool) => ()) (dummyAdversary 2 _ _)
      (fun κ (_ : Unit) => ucWithinCalls κ 7),
   fvss_validity_succWithin 0 (fun (_ : Bool) => ()) (dummyAdversary 2 _ _)
      (fun κ (_ : Unit) => ucWithinCalls κ 4)⟩

private theorem test_safety_breaks_not_succWithin :
    ¬ SuccWithin (vssConsistencyGame .equivocating (0 : Fin 2) (fun (_ : Bool) => ())
          (dummyAdversary 2 _ _))
        (fun κ (_ : Unit) => ucWithinCalls κ 5) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ SuccWithin (vssAgreementGame .equivocating (0 : Fin 2) (fun (_ : Bool) => ())
          (dummyAdversary 2 _ _))
        (fun κ (_ : Unit) => ucWithinCalls κ 7) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ SuccWithin (vssValidityGame .forgeValid (0 : Fin 2) (fun (_ : Bool) => ())
          (dummyAdversary 2 _ _))
        (fun κ (_ : Unit) => ucWithinCalls κ 4) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact SuccWithin.not_of_lt 0 () ⟨{0}, vssConsistAttack, []⟩
      (vssConsistAttack_isQueryBounded 0 []) <| by
        rw [succProbability_vssConsistencyGame_equivocating_eq_one 0 []]
        norm_num
  · exact SuccWithin.not_of_lt 0 () ⟨{0}, vssAgreeAttack, []⟩
      (vssAgreeAttack_isQueryBounded 0 []) <| by
        rw [succProbability_vssAgreementGame_equivocating_eq_one 0 []]
        norm_num
  · exact SuccWithin.not_of_lt 0 () ⟨∅, vssValidAttack, []⟩
      (vssValidAttack_isQueryBounded 0 []) <| by
        rw [succProbability_vssValidityGame_forgeValid_eq_one 0 []]
        norm_num

private theorem test_dealPrivacy_and_execEq :
    exec (fvss 3 0 ℕ ℕ mod2Leak).toProtocol (dummyAdversary 3 _ _) ({1} : Finset (Fin 3))
        (vssDealEnv 0 (fun _ => 2) (vssDealLeakBody (fun _ => 0))) 0 [] =
      exec (fvss 3 0 ℕ ℕ mod2Leak).toProtocol (dummyAdversary 3 _ _) ({1} : Finset (Fin 3))
        (vssDealEnv 0 (fun _ => 4) (vssDealLeakBody (fun _ => 0))) 0 [] ∧
      IndistinguishableWithin
        (vssDealGame (fvss 3 0 ℕ ℕ mod2Leak) 0 (dummyAdversary 3 _ _) ({1} : Finset (Fin 3))
          (fun _ => 2) · [])
        (vssDealGame (fvss 3 0 ℕ ℕ mod2Leak) 0 (dummyAdversary 3 _ _) ({1} : Finset (Fin 3))
          (fun _ => 4) · [])
        (fun _ (_ : Unit) body => EnvNoHonestOpenReq ({1} : Finset (Fin 3)) body)
        (fun _ _ => 0) := by
  have h1 : (0 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by decide
  have hspec := (vssDealLeakAttack_spec (n := 3) (S := ℕ) 0 (fun _ => 2)
    (fun _ => 0) ({1} : Finset (Fin 3)) 0 []).2
  have heq :
      exec (fvss 3 0 ℕ ℕ mod2Leak).toProtocol (dummyAdversary 3 _ _) ({1} : Finset (Fin 3))
          (vssDealEnv 0 (fun _ => 2) (vssDealLeakBody (fun _ => 0))) 0 [] =
        exec (fvss 3 0 ℕ ℕ mod2Leak).toProtocol (dummyAdversary 3 _ _) ({1} : Finset (Fin 3))
          (vssDealEnv 0 (fun _ => 4) (vssDealLeakBody (fun _ => 0))) 0 [] :=
    exec_fvss_dealEnv_eq 0 mod2Leak (dummyAdversary 3 _ _) h1 (vssDealLeakBody (fun _ => 0))
      hspec 0 [] (by decide)
  have hind :
      IndistinguishableWithin
        (vssDealGame (fvss 3 0 ℕ ℕ mod2Leak) 0 (dummyAdversary 3 _ _) ({1} : Finset (Fin 3))
          (fun _ => 2) · [])
        (vssDealGame (fvss 3 0 ℕ ℕ mod2Leak) 0 (dummyAdversary 3 _ _) ({1} : Finset (Fin 3))
          (fun _ => 4) · [])
        (fun _ (_ : Unit) body => EnvNoHonestOpenReq ({1} : Finset (Fin 3)) body)
        (fun _ _ => 0) :=
    fvss_dealPrivacy_indistinguishableWithin 0 mod2Leak (dummyAdversary 3 _ _) h1
      (s₀ := fun _ => 2) (s₁ := fun _ => 4) (fun _ => by decide)
      (fun _ (_ : Unit) body => EnvNoHonestOpenReq ({1} : Finset (Fin 3)) body)
      (fun _ _ _ h => h) []
  exact ⟨heq, hind⟩

private theorem test_mapLeak_emulatesWithin :
    (vssMapLeakSim (n := 3) (S := ℕ) mod2Leak).PolyBounded 1 ∧
      EmulatesWithin
        (fvss 3 0 ℕ ℕ (fun s => mod2Leak (mod4Leak s))).toProtocol
        (fvss 3 0 ℕ ℕ mod4Leak).toProtocol
        (2 * Polynomial.X + 1) (fun _ _ _ => 0) ∧
      EmulatesWithin
        (fvssHiding 3 0 ℕ).toProtocol
        (fvss 3 0 ℕ ℕ mod2Leak).toProtocol
        (2 * Polynomial.X + 1) (fun _ _ _ => 0) :=
  ⟨vssMapLeakSim_polyBounded mod2Leak,
   fvss_mapLeak_emulatesWithin 0 mod4Leak mod2Leak,
   fvss_mapLeak_emulatesWithin 0 mod2Leak unitMap⟩

private theorem test_dealLeak_and_open_separations :
    ¬ IndistinguishableWithin
        (vssDealGame (fvss 2 0 ℕ ℕ mod2Leak) 0 (dummyAdversary 2 _ _) ∅ (fun _ => 0) · [])
        (vssDealGame (fvss 2 0 ℕ ℕ mod2Leak) 0 (dummyAdversary 2 _ _) ∅ (fun _ => 1) · [])
        (fun κ (_ : Unit) body =>
          OracleComp.IsQueryBounded (vssDealEnv 0 (fun _ => 0) body κ []) 2 ∧
            EnvNoHonestOpenReq ∅ body)
        (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ IndistinguishableWithin
        (vssDealGame (fvssHiding 2 0 Bool) 0 (dummyAdversary 2 _ _) ∅ (fun _ => false) · [])
        (vssDealGame (fvssHiding 2 0 Bool) 0 (dummyAdversary 2 _ _) ∅ (fun _ => true) · [])
        (fun κ (_ : Unit) body =>
          OracleComp.IsQueryBounded (vssDealEnv 0 (fun _ => false) body κ []) 5)
        (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine ⟨?_, ?_⟩
  · refine IndistinguishableWithin.not_of_lt 0 () (vssDealLeakBody (fun _ => 0))
      (vssDealLeakAttack_spec 0 (fun _ => 0) (fun _ => 0) ∅ 0 []) ?_
    have hadv := advantage_fvss_dealLeakBody_eq_one (0 : Fin 2) mod2Leak
      (Finset.notMem_empty (0 : Fin 2)) (fun _ => 0) (fun _ => 1) [] 0 (by decide)
    have hmod : (fun (_ : ℕ) => mod2Leak 0) = fun _ => 0 := by ext; decide
    rw [hmod] at hadv
    rw [hadv]
    norm_num
  · refine IndistinguishableWithin.not_of_lt 0 () (vssOpenBody (L := Unit) (fun _ => false))
      (vssOpenBody_isQueryBounded (fun _ => false) (fun _ => false) 0 []) ?_
    rw [advantage_fvss_openBody_eq_one (fun _ => ()) (fun _ => false) (fun _ => true) [] 0
      (by decide)]
    norm_num

private theorem test_not_fvss_emulates_fvssHiding :
    ¬ EmulatesWithin
        (fvss 2 0 ℕ ℕ mod2Leak).toProtocol
        (fvssHiding 2 0 ℕ).toProtocol
        (2 * Polynomial.X + 1)
        (fun _ _ _ => (1 / 3 : ℝ≥0)) := by
  intro hEm
  obtain ⟨S_sim, _, _, _, hAdv⟩ :=
    hEm _ _ (dummyAdversary 2 _ _) 1 (dummyAdversary_polyBounded 2 _ _)
  have hZ0 : Environment.PolyBounded
      (vssDealEnv (0 : Fin 2) (fun _ => 0) (vssDealLeakBody (fun _ => mod2Leak 0)))
      (2 : Polynomial ℕ) :=
    fun κ z => by
      simpa using (vssDealLeakAttack_spec (0 : Fin 2) (fun _ => 0)
        (fun _ => mod2Leak 0) (∅ : Finset (Fin 2)) κ z).1
  have hZ1 : Environment.PolyBounded
      (vssDealEnv (0 : Fin 2) (fun _ => 1) (vssDealLeakBody (fun _ => mod2Leak 0)))
      (2 : Polynomial ℕ) :=
    fun κ z => by
      simpa using (vssDealLeakAttack_spec (0 : Fin 2) (fun _ => 1)
        (fun _ => mod2Leak 0) (∅ : Finset (Fin 2)) κ z).1
  have h0 := hAdv ∅ (vssDealEnv 0 (fun _ => 0) (vssDealLeakBody (fun _ => mod2Leak 0)))
    2 hZ0 0 []
  have h1 := hAdv ∅ (vssDealEnv 0 (fun _ => 1) (vssDealLeakBody (fun _ => mod2Leak 0)))
    2 hZ1 0 []
  have hsum := one_le_sum_advantage_fvss_vs_fvssHiding 0 mod2Leak (Finset.notMem_empty 0)
    (fun _ => 0) (fun _ => 1) S_sim [] 0 (by decide)
  have hle : (1 : ℝ≥0) ≤ 1 / 3 + 1 / 3 := hsum.trans (add_le_add h0 h1)
  exact absurd (NNReal.coe_le_coe.2 hle) (by norm_num)

end CslibFrontierTests.Crypto.ConcreteUcVssFunctionality
