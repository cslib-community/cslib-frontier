/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Computational.Encryption.IdentityBased.Concrete

/-!
# Concrete tests for IdentityBased

Finite-parameter instantiations checking `IBE.decryptionErrorGame`, query-budget transfers,
`cleartextWordIBE` / `idTagWordIBE` / `maskedPadWordIBE` concrete and certified strict-PPT attacks
in `CslibFrontier.Crypto.Computational.Encryption.IdentityBased.Concrete` without `False` or
refutable premises.
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteIdentityBased

open Cslib Cslib.Crypto Cslib.Crypto.Encryption Cslib.Probability
open Turing.MultiTapeTM
open scoped NNReal

/-- Admissibility predicate accepting all IBE challenge queries. -/
@[expose] def allValid (_ : ℕ) (_ : List Bool) (_ _ : List Bool × Bool) : Bool := true

theorem ibe_correctness_zero_error :
    Game.SuccWithin (fun A _ => (cleartextWordIBE 0).decryptionErrorGame A)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
    Game.SuccWithin (fun A _ => (maskedPadWordIBE 0).decryptionErrorGame A)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  ⟨IBE.succWithin_decryptionErrorGame_of_correct (ibeCorrect_cleartextWordIBE 0) _,
   IBE.succWithin_decryptionErrorGame_of_correct (ibeCorrect_maskedPadWordIBE 0) _⟩

theorem cleartextWordIBE_breaks_semantic_and_selective :
    ¬ Game.IndistinguishableWithin
        (fun A n => ProbComp.eval (privateIBEGameOn allValid cleartextWordIBE A.toPrivate false n))
        (fun A n => ProbComp.eval (privateIBEGameOn allValid cleartextWordIBE A.toPrivate true n))
        (IBEWithinQueries Bool) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ IBESemanticOn allValid encBool cleartextWordIBE ∧
      ¬ IBESelectiveOn allValid encBool cleartextWordIBE := by
  refine ⟨?_, ?_, ?_⟩
  · refine not_ibeSemantic_indistinguishableWithin_plaintextReveal [false] false true
      (fun ct => ct.headD false) 0 (0, 0) ?_ (by norm_num) ?_ ?_ ?_
    · exact ibeWithinQueries_plaintextRevealSemanticAdv [false] false true _ 0
    · intro _ _; rfl
    · intro keys hkeys ct hct
      simp only [cleartextWordIBE, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
      subst hct; rfl
    · intro keys hkeys ct hct
      simp only [cleartextWordIBE, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
      subst hct; rfl
  · refine not_ibeSemanticOn_plaintextReveal [false] false true (fun ct => ct.headD false)
      (by fun_prop) ?_ ?_ ?_
    · intro _ _ _; rfl
    · intro _ keys _ ct hct
      simp only [cleartextWordIBE, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
      subst hct; rfl
    · intro _ keys _ ct hct
      simp only [cleartextWordIBE, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
      subst hct; rfl
  · refine not_ibeSelectiveOn_plaintextReveal [false] false true (fun ct => ct.headD false)
      (by fun_prop) ?_ ?_ ?_
    · intro _ _ _; rfl
    · intro _ keys _ ct hct
      simp only [cleartextWordIBE, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
      subst hct; rfl
    · intro _ keys _ ct hct
      simp only [cleartextWordIBE, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
      subst hct; rfl

theorem idTagWordIBE_separates_semantic_from_private :
    Game.IndistinguishableWithin
        (fun A n => ProbComp.eval (privateIBEGameOn allValid idTagWordIBE A.toPrivate false n))
        (fun A n => ProbComp.eval (privateIBEGameOn allValid idTagWordIBE A.toPrivate true n))
        (IBEWithinQueries Bool) (fun _ _ => 0) ∧
      IBESemanticOn allValid encBool idTagWordIBE ∧
      ¬ Game.IndistinguishableWithin
          (fun A n => ProbComp.eval (privateIBEGameOn allValid idTagWordIBE A false n))
          (fun A n => ProbComp.eval (privateIBEGameOn allValid idTagWordIBE A true n))
          (PrivateIBEWithinQueries Bool) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ IBEPrivateOn allValid encBool idTagWordIBE := by
  refine ⟨ibeSemantic_indistinguishableWithin_idTagWordIBE allValid _, ?_, ?_, ?_⟩
  · exact ibeSemanticOn_of_indistinguishableWithin
      (Within := fun _ (_ : Unit) _ => True) (ε := fun _ _ => (0 : ℝ≥0))
      (ibeSemantic_indistinguishableWithin_idTagWordIBE allValid _)
      (fun _ => True) (fun _ _ => ⟨fun _ => (), trivial, fun _ => trivial⟩)
      (fun _ _ => negligible_zero)
  · refine not_ibePrivate_indistinguishableWithin_idTagWordIBE allValid 0 (0, 0) ?_
      (by norm_num) rfl
    exact privateIBEWithinQueries_idRevealPrivateAdv [false] [true] false false
      (fun ct => ct.headD false) 0
  · refine not_ibePrivateOn_idReveal [false] [true] false false (fun ct => ct.headD false)
      (by fun_prop) ?_ ?_ ?_
    · intro _ _ _; rfl
    · intro _ _ _ ct hct
      simp only [idTagWordIBE, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
      subst hct; rfl
    · intro _ _ _ ct hct
      simp only [idTagWordIBE, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
      subst hct; rfl

theorem maskedPadWordIBE_keyOracle_guarded_vs_unguarded_and_alias :
    IBEWithinQueries Bool 0 (1, 0)
        (keyQuerySemanticAdv [false] [true] false true (fun _ => 1)
          (fun sk ct => xor (sk.headD false) (ct.headD false))) ∧
      (keyQuerySemanticAdv [false] [true] false true (fun _ => 1)
        (fun sk ct => xor (sk.headD false) (ct.headD false))).IsPPT encBool ∧
      Game.advantage
        (ProbComp.eval (privateIBEGameOn allValid maskedPadWordIBE
          (keyQuerySemanticAdv [false] [false] false true (fun _ => 1)
            (fun sk ct => xor (sk.headD false) (ct.headD false))).toPrivate false 0))
        (ProbComp.eval (privateIBEGameOn allValid maskedPadWordIBE
          (keyQuerySemanticAdv [false] [false] false true (fun _ => 1)
            (fun sk ct => xor (sk.headD false) (ct.headD false))).toPrivate true 0)) = 0 ∧
      Game.advantage
        (ProbComp.eval (unguardedPrivateIBEGameOn allValid maskedPadWordIBE
          (keyQuerySemanticAdv [false] [false] false true (fun _ => 1)
            (fun sk ct => xor (sk.headD false) (ct.headD false))).toPrivate false 0))
        (ProbComp.eval (unguardedPrivateIBEGameOn allValid maskedPadWordIBE
          (keyQuerySemanticAdv [false] [false] false true (fun _ => 1)
            (fun sk ct => xor (sk.headD false) (ct.headD false))).toPrivate true 0)) = 1 ∧
      Game.advantage
        (ProbComp.eval (privateIBEGameOn allValid maskedPadWordIBE
          (keyQuerySemanticAdv [false] [true] false true (fun _ => 1)
            (fun sk ct => xor (sk.headD false) (ct.headD false))).toPrivate false 0))
        (ProbComp.eval (privateIBEGameOn allValid maskedPadWordIBE
          (keyQuerySemanticAdv [false] [true] false true (fun _ => 1)
            (fun sk ct => xor (sk.headD false) (ct.headD false))).toPrivate true 0)) = 1 ∧
      ¬ IBESemanticOn allValid encBool maskedPadWordIBE := by
  refine ⟨ibeWithinQueries_keyQuerySemanticAdv _ _ _ _ _ _ 0, ?_, ?_, ?_, ?_, ?_⟩
  · exact isPPT_keyQuerySemanticAdv encBool [false] [true] false true (by fun_prop) (by fun_prop)
  · exact advantage_privateIBEGameOn_challengeKeyQuery_zero allValid maskedPadWordIBE [false]
      false true (fun _ => 1) (fun sk ct => xor (sk.headD false) (ct.headD false)) 0
  · exact advantage_unguarded_maskedPadWordIBE_eq_one allValid [false] 0 rfl
  · exact advantage_alias_maskedPadWordIBE_eq_one allValid [false] [true]
      (by decide) 0 rfl
  · refine not_ibeSemanticOn_aliasKey [false] [true] (by decide) false true (fun _ => 1)
      (fun sk ct => xor (sk.headD false) (ct.headD false)) (by fun_prop) (by fun_prop) ?_ ?_ ?_
    · intro _ _ _; rfl
    · intro _ keys hkeys sk hsk ct hct
      simp only [maskedPadWordIBE, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys hsk hct
      subst hkeys hsk hct; rfl
    · intro _ keys hkeys sk hsk ct hct
      simp only [maskedPadWordIBE, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys hsk hct
      subst hkeys hsk hct; rfl

theorem ibe_query_and_selective_transfers {Msg : Type}
    {valid : ℕ → List Bool → List Bool × Msg → List Bool × Msg → Bool} {E : WordIBE Msg}
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hpriv : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (privateIBEGameOn valid E A false n))
      (fun A n => ProbComp.eval (privateIBEGameOn valid E A true n))
      (PrivateIBEWithinQueries Msg) ε) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (privateIBEGameOn valid E A.toPrivate false n))
      (fun A n => ProbComp.eval (privateIBEGameOn valid E A.toPrivate true n))
      (IBEWithinQueries Msg) ε ∧
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (privateIBEGameOn valid E A.toAdaptive.toPrivate false n))
      (fun A n => ProbComp.eval (privateIBEGameOn valid E A.toAdaptive.toPrivate true n))
      (SelectiveIBEWithinQueries Msg) ε :=
  ⟨ibeSemantic_queries_of_private hpriv, ibeSelective_queries_of_private hpriv⟩

end CslibFrontierTests.Crypto.ConcreteIdentityBased
