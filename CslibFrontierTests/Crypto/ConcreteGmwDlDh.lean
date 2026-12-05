/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.DiscreteLog.GroupHashConcrete
public import CslibFrontier.Crypto.Computational.DiffieHellman.SelfReduction.Concrete
public import CslibFrontierTests.Crypto.PrimeFieldGroups
public import CslibFrontierTests.Crypto.PrimeOrderGroupFixture
import Mathlib.Data.ZMod.Basic

/-!
# Checked concrete security tests for `groupHash` and DL/CDH/DDH self-reductions

Exercises all positive concrete transfers, `(1 / 2) ^ n` retry amplification, and boundary
refutations across:

1. `Cslib.Crypto.PrimeOrderGroupFamily` (`groupHash`): conditional zero-loss `SuccWithin` reduction
   on `primeFields` (`order = 7, blockLen = 2`) and deterministic collision probability `1`
   refutation on `ZMod 5` (`order = 5 < 2 ^ 3 = 8`).
2. `Cslib.Crypto.PrimeOrderGroupFamily` / `Cslib.Crypto.FiniteGroup` (`SelfReduction`, `Finite`):
   DL and CDH worst-case / average-case `SuccWithin` transfers (`1 / 2 ^ n` and `2 / 2 ^ n`),
   `(1 / 2) ^ n` retry amplification on `ZMod 5` (`n = 4`, `guessZero`), finite `ZMod 7`
   `DL ≤ CDH ≤ DDH + 1 / 7` transfer, and `ZMod 5` (`g = 0`) `cdhAdvantage = 1` break.
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteGmwDlDh

open Cslib Cslib.Crypto Cslib.Probability
  Cslib.Crypto.PrimeOrderGroupFamily CslibFrontierTests.Crypto.PrimeFieldGroups
  CslibFrontierTests.Crypto.PrimeOrderGroupFixture Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. `groupHash` concrete reduction and `ZMod 5` small-order collision attack -/

/-- Prime parameter `5` in `primeFields`. -/
@[expose] def primeFive : PrimeDesc := ⟨5, by decide⟩

/-- Prime parameter `7` in `primeFields`. -/
@[expose] def primeSeven : PrimeDesc := ⟨7, by decide⟩

/-- Conditional `groupHash` collision-to-DL transfer on `ZMod 7` with `blockLen = 2` (`4 ≤ 7`). -/
theorem zmod7_groupHash_collision_transfer {DLResource CollResource : Type*}
    (DLWithin : ℕ → DLResource → (ℕ → PrimeDesc × List Bool → ProbComp (List Bool)) → Prop)
    (CollWithin : ℕ → CollResource → CollisionFinderFor (PrimeDesc × List Bool) → Prop)
    (ε : ℕ → DLResource → ℝ≥0)
    (hDL : Game.SuccWithin (primeFields.discreteLogGame (fun _ => PMF.pure primeSeven)) DLWithin ε)
    (mapRes : ℕ → CollResource → DLResource)
    (hwithin : ∀ n r adv, CollWithin n r adv →
      DLWithin n (mapRes n r) (primeFields.groupHashToDLAdversary (fun _ => 2) adv)) :
    Game.SuccWithin (groupHashCollisionGame primeFields (fun _ => PMF.pure primeSeven)
        (fun _ => 2))
      CollWithin (fun n r => ε n (mapRes n r)) :=
  groupHash_collision_succWithin_of_discreteLog primeFields (fun _ => PMF.pure primeSeven)
    (fun _ => 2) (fun _ d hd => by
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
      subst hd
      decide)
    DLWithin CollWithin ε hDL mapRes hwithin

/-- Small-order collision attack on `ZMod 5` with `blockLen = 3` (`5 < 2 ^ 3 = 8`):
`smallOrderCollider` collides deterministically (`ε = 1 / 2 < 1` refuted). -/
theorem zmod5_groupHash_smallOrder_refutation :
    ¬ Game.SuccWithin
      (groupHashCollisionGame primeFields (fun _ => PMF.pure primeFive) (fun _ => 3))
      (fun (_ : ℕ) (_ : ℕ) _ => True) (fun _ _ => 1 / 2) :=
  not_groupHash_collision_succWithin_of_smallOrder primeFields (fun _ => PMF.pure primeFive)
    (fun _ => 3) 0 0 (fun d hd => by
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
      subst hd
      decide)
    trivial (by norm_num)

/-! ### 2. DL/CDH concrete self-reduction, retry amplification, and `FiniteGroup` chain -/

/-- Conditional average-case-to-worst-case DL `Game.SuccWithin` transfer check on `ZMod 5`. -/
theorem zmod5_dl_selfReduction_transfer {WCResource DLResource : Type*}
    (α : ∀ d : PrimeDesc, ZMod (primeFields.order d))
    (WCWithin : ℕ → WCResource → (ℕ → PrimeDesc × List Bool → ProbComp (List Bool)) → Prop)
    (DLWithin : ℕ → DLResource → (ℕ → PrimeDesc × List Bool → ProbComp (List Bool)) → Prop)
    (ε : ℕ → WCResource → ℝ≥0)
    (hWC : Game.SuccWithin (primeFields.dlWorstCaseGame (fun _ => PMF.pure primeFive) α)
      WCWithin ε)
    (mapRes : ℕ → DLResource → WCResource)
    (hwithin : ∀ n r adv, DLWithin n r adv →
      WCWithin n (mapRes n r) (primeFields.dlSelfReduceAdversary adv)) :
    Game.SuccWithin (primeFields.discreteLogGame (fun _ => PMF.pure primeFive)) DLWithin
      (fun n r => ε n (mapRes n r) + 1 / 2 ^ n) :=
  discreteLog_succWithin_of_dlWorstCase primeFields (fun _ => PMF.pure primeFive) α WCWithin
    DLWithin ε hWC mapRes hwithin

/-- Conditional worst-case-to-average-case DL `Game.SuccWithin` transfer check on `ZMod 5`. -/
theorem zmod5_dlWorstCase_selfReduction_transfer {DLResource TargetResource : Type*}
    (α : ∀ d : PrimeDesc, ZMod (primeFields.order d))
    (DLWithin : ℕ → DLResource → (ℕ → PrimeDesc × List Bool → ProbComp (List Bool)) → Prop)
    (TargetWithin : ℕ → TargetResource → (ℕ → PrimeDesc × List Bool → ProbComp (List Bool)) → Prop)
    (ε : ℕ → DLResource → ℝ≥0)
    (hDL : Game.SuccWithin (primeFields.discreteLogGame (fun _ => PMF.pure primeFive)) DLWithin ε)
    (mapRes : ℕ → TargetResource → DLResource)
    (hwithin : ∀ n r adv, TargetWithin n r adv → DLWithin n (mapRes n r) adv) :
    Game.SuccWithin
      (fun adv n =>
        primeFields.dlWorstCaseGame (fun _ => PMF.pure primeFive) α
          (primeFields.dlSelfReduceAdversary adv) n)
      TargetWithin (fun n r => ε n (mapRes n r) + 1 / 2 ^ n) :=
  dlWorstCase_succWithin_of_discreteLog primeFields (fun _ => PMF.pure primeFive) α DLWithin
    TargetWithin ε hDL mapRes hwithin

/-- Concrete worst-case DL amplification check on `ZMod 5`: for `n ≥ 4` (`2 * 5 = 10 ≤ 2 ^ n`),
running `dlSelfReduceRetryAdversary (guessZero primeFields)` for `n * (2 * 5)` checked attempts on
`α n • 1` errs with probability at most `(1 / 2 : ℝ≥0) ^ n`. -/
theorem zmod5_dl_retry_amplification (α : ℕ → ZMod 5) (n : ℕ) (hn : 4 ≤ n) :
    Game.succProbability
      (dlSelfReduceRetryErrorGame primeFields (fun _ => primeFive) α (fun _ => 5)
        (guessZero primeFields) n) ≤ (1 / 2 : ℝ≥0) ^ n := by
  let Within : ℕ → Unit → (ℕ → PrimeDesc × List Bool → ProbComp (List Bool)) → Prop :=
    fun k _ adv =>
      4 ≤ k ∧ 1 / (5 : ℝ) ≤
        Game.succProbability (primeFields.discreteLogGame (fun _ => PMF.pure primeFive) adv k)
  have hwithin : Game.SuccWithin
      (dlSelfReduceRetryErrorGame primeFields (fun _ => primeFive) α (fun _ => 5))
      Within (fun k _ => (1 / 2 : ℝ≥0) ^ k) :=
    dlSelfReduceRetry_error_succWithin primeFields (fun _ => primeFive) α (fun _ => 5) Within
      (fun _ _ _ h => h.2)
      (fun k _ _ h => by
        refine one_div_le_one_div_of_le (by norm_num) ?_
        have hpow : (16 : ℕ) ≤ 2 ^ k := by
          calc
            (16 : ℕ) = 2 ^ 4 := by norm_num
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h.1
        have hreal : (16 : ℝ) ≤ (2 ^ k : ℝ) := by exact_mod_cast hpow
        push_cast
        linarith)
  refine hwithin n () (guessZero primeFields) ⟨hn, ?_⟩
  rw [succProbability_discreteLogGame_guessZero]
  dsimp [primeFields, primeFive]
  norm_num

/-- Conditional average-case-to-worst-case CDH `Game.SuccWithin` transfer check on `ZMod 5`. -/
theorem zmod5_cdh_selfReduction_transfer {WCResource CDHResource : Type*}
    (α β : ∀ d : PrimeDesc, ZMod (primeFields.order d))
    (WCWithin : ℕ → WCResource → primeFields.CDHAdversary → Prop)
    (CDHWithin : ℕ → CDHResource → primeFields.CDHAdversary → Prop)
    (ε : ℕ → WCResource → ℝ≥0)
    (hWC : Game.SuccWithin (primeFields.cdhWorstCaseGame (fun _ => PMF.pure primeFive) α β)
      WCWithin ε)
    (mapRes : ℕ → CDHResource → WCResource)
    (hwithin : ∀ n r adv, CDHWithin n r adv →
      WCWithin n (mapRes n r) (primeFields.cdhSelfReduceAdversary adv)) :
    Game.SuccWithin (primeFields.cdhGame (fun _ => PMF.pure primeFive)) CDHWithin
      (fun n r => ε n (mapRes n r) + 2 / 2 ^ n) :=
  cdh_succWithin_of_cdhWorstCase primeFields (fun _ => PMF.pure primeFive) α β WCWithin
    CDHWithin ε hWC mapRes hwithin

/-- Conditional worst-case-to-average-case CDH `Game.SuccWithin` transfer check on `ZMod 5`. -/
theorem zmod5_cdhWorstCase_selfReduction_transfer {CDHResource TargetResource : Type*}
    (α β : ∀ d : PrimeDesc, ZMod (primeFields.order d))
    (CDHWithin : ℕ → CDHResource → primeFields.CDHAdversary → Prop)
    (TargetWithin : ℕ → TargetResource → primeFields.CDHAdversary → Prop)
    (ε : ℕ → CDHResource → ℝ≥0)
    (hCDH : Game.SuccWithin (primeFields.cdhGame (fun _ => PMF.pure primeFive)) CDHWithin ε)
    (mapRes : ℕ → TargetResource → CDHResource)
    (hwithin : ∀ n r adv, TargetWithin n r adv → CDHWithin n (mapRes n r) adv) :
    Game.SuccWithin
      (fun adv n =>
        primeFields.cdhWorstCaseGame (fun _ => PMF.pure primeFive) α β
          (primeFields.cdhSelfReduceAdversary adv) n)
      TargetWithin (fun n r => ε n (mapRes n r) + 2 / 2 ^ n) :=
  cdhWorstCase_succWithin_of_cdh primeFields (fun _ => PMF.pure primeFive) α β CDHWithin
    TargetWithin ε hCDH mapRes hwithin

/-- Concrete `FiniteGroup` `DL ≤ CDH ≤ DDH + 1 / 7` transfer over `ZMod 7` with generator `1`. -/
theorem zmod7_dl_le_ddh_add {DDHResource DLResource : Type*}
    (DDHWithin : ℕ → DDHResource → (∀ _ : ℕ, ZMod 7 → ZMod 7 → ZMod 7 → ProbComp Bool) → Prop)
    (DLWithin : ℕ → DLResource → (∀ _ : ℕ, ZMod 7 → ProbComp (ZMod 7)) → Prop)
    (ε : ℕ → DDHResource → ℝ≥0)
    (hDDH : Game.IndistinguishableWithin
      (FiniteGroup.ddhRealGameFam (fun _ => 7) (fun _ => (1 : ZMod 7)))
      (FiniteGroup.ddhRandomGameFam (fun _ => 7) (fun _ => (1 : ZMod 7)))
      DDHWithin ε)
    (mapRes : ℕ → DLResource → DDHResource)
    (hwithin : ∀ n r A, DLWithin n r A →
      DDHWithin n (mapRes n r) (fun k => cdhToDDH (dlToCDH (A k)))) :
    Game.SuccWithin (FiniteGroup.dlGameFam (fun _ => 7) (fun _ => (1 : ZMod 7))) DLWithin
      (fun n r => ε n (mapRes n r) + 1 / (7 : ℝ≥0)) := by
  let CDHWithin : ℕ → DDHResource → (∀ _ : ℕ, ZMod 7 → ZMod 7 → ProbComp (ZMod 7)) → Prop :=
    fun n r B => DDHWithin n r (fun k => cdhToDDH (B k))
  have hCDH : Game.SuccWithin
      (FiniteGroup.cdhGameFam (fun _ => 7) (fun _ => (1 : ZMod 7)))
      CDHWithin (fun n r => ε n r + 1 / (7 : ℝ≥0)) := by
    refine FiniteGroup.cdh_succWithin_of_ddh_add (fun _ => 7) (fun _ => (1 : ZMod 7))
      (fun _ a b hab => by simpa using hab) DDHWithin CDHWithin ε hDDH (fun _ r => r)
      (fun _ _ _ h => h)
  exact FiniteGroup.dl_succWithin_of_cdh (fun _ => 7) (fun _ => (1 : ZMod 7)) CDHWithin DLWithin
    (fun n r => ε n r + 1 / (7 : ℝ≥0)) hCDH mapRes hwithin

/-- Constant-`0` CDH adversary returning `0 : G n` on every query. -/
@[expose] def cdhConstZeroAdv {G : ℕ → Type} [∀ n, Zero (G n)] :
    ∀ n, G n → G n → ProbComp (G n) :=
  fun _ _ _ => pure 0

/-- Degenerate-parameter boundary check for `Function.Injective (· • g)` in
`FiniteGroup.cdh_succWithin_of_ddh_add`: whenever `g n₀ = 0`, `cdhConstZeroAdv` achieves
`cdhGameFam` success probability `1`, refuting `cdhGameFam ≤ ε` for any `ε n₀ r₀ < 1`. -/
theorem not_cdh_succWithin_of_zero_gen {G : ℕ → Type} {Resource : Type*}
    [∀ n, AddCommGroup (G n)] [∀ n, DecidableEq (G n)]
    (q : ℕ → ℕ) [∀ n, NeZero (q n)] [∀ n, Module (ZMod (q n)) (G n)] (g : ∀ n, G n)
    {Within : ℕ → Resource → (∀ n, G n → G n → ProbComp (G n)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n₀ : ℕ) (r₀ : Resource) (hg : g n₀ = 0)
    (hW : Within n₀ r₀ (cdhConstZeroAdv (G := G))) (hε : ε n₀ r₀ < 1) :
    ¬ Game.SuccWithin (FiniteGroup.cdhGameFam q g) Within ε := by
  have hcdh : FiniteGroup.cdhGameFam q g cdhConstZeroAdv n₀ = PMF.pure true := by
    simp only [FiniteGroup.cdhGameFam, cdhExperiment, cdhConstZeroAdv, hg, smul_zero,
      decide_true, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_const]
  intro hsec
  have hle := hsec n₀ r₀ cdhConstZeroAdv hW
  rw [hcdh, Game.succProbability, PMF.pure_apply] at hle
  simp only [↓reduceIte, ENNReal.toNNReal_one] at hle
  exact not_lt_of_ge hle hε

/-- Non-vacuity refutation of `Function.Injective (· • g)` in `cdh_succWithin_of_ddh_add`:
over `ZMod 5` with `g = 0`, `cdhConstZeroAdv` achieves `cdhAdvantage = 1`, refuting `1 / 5`. -/
theorem zmod5_zeroGen_cdh_refutation :
    ¬ Game.SuccWithin (FiniteGroup.cdhGameFam (fun _ => 5) (fun _ => (0 : ZMod 5)))
      (fun (_ : ℕ) (_ : ℕ) _ => True) (fun _ _ => 1 / (5 : ℝ≥0)) :=
  not_cdh_succWithin_of_zero_gen (fun _ => 5) (fun _ => (0 : ZMod 5))
    0 0 rfl trivial (by norm_num)

end CslibFrontierTests.Crypto.ConcreteGmwDlDh
