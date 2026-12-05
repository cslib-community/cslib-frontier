/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.IndexedSignature.Concrete
import CslibFrontier.Crypto.Computational.MerkleSignature.Concrete
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# Concrete quantitative security tests for indexed and Merkle signatures

Constructive behavioral tests on finite schemes for:
1. `CslibFrontier.Crypto.Computational.IndexedSignature.Concrete` (`Game.WithinAllQueries`,
   `counterForger_isQueryBounded`, `counterForger_isQueryBounded_capacity`, zero-capacity boundary,
   and zero-query `1` lower bound on `counterEufCmaGame`);
2. `CslibFrontier.Crypto.Computational.MerkleSignature.Concrete` (`oneTimeForger` and
   `oneTimeForgerAt` query budgets, `1`-query collision break `1`, and a finite `1`-bit-key
   plug-and-pray separation of `1` vs `≤ 3 / 4 < 1`).
-/

-- This regression module checks ordinary imports and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteHashTreeSigs

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Finite indexed and OTS schemes -/

private noncomputable def zeroCapIndexed : IndexedSignatureScheme where
  capacity _ := 0
  keyGen _ := pure ([], [])
  sign _ _ _ := pure []
  verify _ _ _ _ := true
  capacity_polyTime := ComputableInPolyTime.const 0
  keyGen_ppt := by ppt
  sign_ppt := by ppt
  verify_polyTime := by polytime
  verify_sign _ _ _ _ _ _ _ _ := rfl

private noncomputable def nonemptySigIndexed : IndexedSignatureScheme where
  capacity _ := 2
  keyGen _ := pure ([true], [false])
  sign _ u _ := pure (encUnary u ++ [true])
  verify _ _ _ sig := !sig.isEmpty
  capacity_polyTime := ComputableInPolyTime.const 2
  keyGen_ppt := by ppt
  sign_ppt := by ppt
  verify_polyTime := by polytime
  verify_sign _ _ _ u _ _ sig hsig := by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsig
    subst hsig
    simp

private noncomputable def vkTagSig : SignatureScheme where
  keyGen _ := do
    let b ← BitString.sampleList 1
    return (b, b)
  sign sk msg := pure (msg ++ sk)
  verify pk msg sig := sig == msg ++ pk
  keyGen_ppt := by ppt
  sign_ppt := by ppt
  verify_polyTime := by polytime
  verify_sign _ keys hkeys msg _ sig hsig := by
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkeys hsig
    obtain ⟨b, _, rfl⟩ := hkeys
    subst hsig
    simp

private def firstHash (k _ : List Bool) : List Bool := k

private theorem computableInPolyTime_firstHash :
    ComputableInPolyTime (fun p : List Bool × List Bool => firstHash p.1 p.2)
      (encProd encBits encBits) encBits := by
  unfold firstHash
  polytime

/-! ### `IndexedSignature.Concrete` behavioral checks -/

-- Zero-capacity and positive-capacity query-budget checks for `counterForger`.
example (A : Forger) (n q : ℕ) (hq : Game.WithinAllQueries n q A) :
    Game.WithinAllQueries n 0 (zeroCapIndexed.counterForger (fun _ _ => 0) A) := by
  simpa only [zeroCapIndexed, Nat.min_zero] using
    zeroCapIndexed.withinAllQueries_counterForger (fun _ _ => 0) A hq

example (A : Forger) (n : ℕ) (pk : List Bool) (hq : (A n pk).IsQueryBounded 1) :
    (nonemptySigIndexed.counterForger (fun _ _ => 4) A n pk).IsQueryBounded 1 := by
  simpa only [nonemptySigIndexed, Nat.min_eq_left (by decide : 1 ≤ 2)] using
    nonemptySigIndexed.counterForger_isQueryBounded (fun _ _ => 4) A hq

example (A : Forger) (n : ℕ) (pk : List Bool) (hq : (A n pk).IsQueryBounded 5) :
    (nonemptySigIndexed.counterForger (fun _ _ => 4) A n pk).IsQueryBounded 2 := by
  simpa only [nonemptySigIndexed, Nat.min_eq_right (by decide : 2 ≤ 5)] using
    nonemptySigIndexed.counterForger_isQueryBounded (fun _ _ => 4) A hq

example (A : Forger) (n : ℕ) (pk : List Bool) :
    (nonemptySigIndexed.counterForger (fun _ _ => 4) A n pk).IsQueryBounded 2 :=
  nonemptySigIndexed.counterForger_isQueryBounded_capacity (fun _ _ => 4) A n pk

private theorem succProbability_counterEufCmaGame_eq_zero_of_capacity_eq_zero
    (S : IndexedSignatureScheme) (adversary : Forger) {n : ℕ} (hcap : S.capacity n = 0) :
    Game.succProbability (ProbComp.eval (S.counterEufCmaGame adversary n)) = 0 := by
  have hfalse : ProbComp.eval (S.counterEufCmaGame adversary n) = PMF.pure false := by
    simp only [IndexedSignatureScheme.counterEufCmaGame, hcap, Nat.not_lt_zero, decide_false,
      Bool.false_and, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]
  simp only [Game.succProbability, hfalse, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
    ENNReal.toNNReal_zero]

/-- Zero-query counter forger using a verification-key-only forgery map `forge` at index `0`. -/
private def zeroQueryCounterForger (forge : List Bool → List Bool × List Bool) : Forger :=
  fun _ pk =>
    return ((forge pk).1, encProd encUnary encBits (0, (forge pk).2))

private theorem withinAllQueries_zeroQueryCounterForger
    (forge : List Bool → List Bool × List Bool) (n : ℕ) :
    Game.WithinAllQueries n 0 (zeroQueryCounterForger forge) :=
  fun _ => .pure _ 0

private theorem succProbability_counterEufCmaGame_eq_one_of_pkForge
    (S : IndexedSignatureScheme) (forge : List Bool → List Bool × List Bool) {n : ℕ}
    (hcap : 1 ≤ S.capacity n)
    (hforge : ∀ k ∈ (ProbComp.eval (S.keyGen n)).support,
      S.verify k.1 0 (forge k.1).1 (forge k.1).2 = true) :
    Game.succProbability
        (ProbComp.eval (S.counterEufCmaGame (zeroQueryCounterForger forge) n)) = 1 := by
  have hone : ProbComp.eval (S.counterEufCmaGame (zeroQueryCounterForger forge) n) =
      PMF.pure true := by
    simp only [IndexedSignatureScheme.counterEufCmaGame, IndexedSignatureScheme.counterVerify,
      zeroQueryCounterForger, ProbComp.eval_bind, ProbComp.eval_pure, OracleComp.interpret_pure,
      StateT.run_pure, PMF.pure_bind, IndexedSignatureScheme.requestDecoder.decode_enc]
    refine (PMF.bind_congr_on_support _ _ _ fun k hk => ?_).trans
      (PMF.bind_const _ (PMF.pure true))
    have hlt : decide (0 < S.capacity n) = true := decide_eq_true hcap
    simp only [hlt, hforge k hk, List.contains_nil, Bool.not_false, Bool.and_self]
  simp only [Game.succProbability, hone, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]

example (A : Forger) (n : ℕ) :
    Game.succProbability (ProbComp.eval (zeroCapIndexed.counterEufCmaGame A n)) = 0 :=
  succProbability_counterEufCmaGame_eq_zero_of_capacity_eq_zero zeroCapIndexed A rfl

private def nonemptyPkForge (pk : List Bool) : List Bool × List Bool := ([], pk)

example (n : ℕ) :
    Game.WithinAllQueries n 0 (zeroQueryCounterForger nonemptyPkForge) :=
  withinAllQueries_zeroQueryCounterForger nonemptyPkForge n

example (n : ℕ) :
    Game.succProbability (ProbComp.eval (nonemptySigIndexed.counterEufCmaGame
      (zeroQueryCounterForger nonemptyPkForge) n)) = 1 :=
  succProbability_counterEufCmaGame_eq_one_of_pkForge
    nonemptySigIndexed nonemptyPkForge (by simp [nonemptySigIndexed]) fun k hk => by
      have heq : k = ([true], [false]) :=
        (PMF.mem_support_pure_iff _ _).mp (by simpa [nonemptySigIndexed] using hk)
      subst heq
      decide

/-! ### `MerkleSignature.Concrete` behavioral checks -/

-- Concrete `1`-query and `0`-query checks for `oneTimeForgerAt`, `oneTimeForger`, and
-- `collisionForgeAdv`, plus `firstHash`'s immediate `1`-query collision break at probability `1`.
example (adversary : IndexedForger) (i n : ℕ) (vk : List Bool) :
    (MerkleSignature.oneTimeForgerAt vkTagSig firstHash (fun _ => 1)
      (fun n => n + 1) adversary i n vk).IsQueryBounded 1 :=
  MerkleSignature.oneTimeForgerAt_isQueryBounded_one vkTagSig firstHash _ _ adversary i n vk

example (adversary : IndexedForger) (n : ℕ) (vk : List Bool) :
    (MerkleSignature.oneTimeForger vkTagSig firstHash (fun _ => 1)
      (fun n => n + 1) adversary n vk).IsQueryBounded 1 :=
  MerkleSignature.oneTimeForger_isQueryBounded_one vkTagSig firstHash _ _ adversary n vk

example (n : ℕ) :
    Game.WithinAllQueries n 1 (MerkleSignature.collisionForgeAdv [false] [true]) :=
  MerkleSignature.withinAllQueries_collisionForgeAdv [false] [true] n

example (adversary : IndexedForger) (n : ℕ) (hq : Game.WithinAllQueries n 0 adversary) :
    Game.WithinAllQueries n 0
      (MerkleSignature.oneTimeForger vkTagSig firstHash (fun _ => 1)
        (fun n => n + 1) adversary) := by
  simpa only [Nat.zero_min] using
    MerkleSignature.withinAllQueries_oneTimeForger vkTagSig firstHash _ _ adversary hq

example (n : ℕ) :
    Game.succProbability (ProbComp.eval
      ((MerkleSignature.scheme vkTagSig firstHash (fun _ => 1) computableInPolyTime_firstHash
        (fun _ _ => rfl) (by polytime)).indexedEufCmaGame
          (MerkleSignature.collisionForgeAdv [false] [true]) n)) = 1 :=
  MerkleSignature.succProbability_indexedEufCmaGame_eq_one_of_collision vkTagSig firstHash
    (fun _ => 1) computableInPolyTime_firstHash (fun _ _ => rfl) (by polytime) (by decide)
    fun _ _ => rfl

-- Concrete `1` vs `≤ 3 / 4` plug-and-pray separation on `vkTagSig` (`p_keyColl ≤ 1 / 2`).
private def tagForger (k vk₀ : List Bool) : List Bool := firstHash k [true] ++ vk₀

example (n : ℕ) :
    Game.WithinAllQueries n 1
      (MerkleSignature.oneQueryLeafZeroPkForger [false] [true] tagForger) :=
  MerkleSignature.withinAllQueries_oneQueryLeafZeroPkForger [false] [true] tagForger n

example :
    Game.succProbability (ProbComp.eval
      ((MerkleSignature.scheme vkTagSig firstHash (fun _ => 1) computableInPolyTime_firstHash
        (fun _ _ => rfl) (by polytime)).indexedEufCmaGame
          (MerkleSignature.oneQueryLeafZeroPkForger [false] [true] tagForger) 1)) = 1 :=
  MerkleSignature.succProbability_indexedEufCmaGame_oneQueryLeafZeroPkForger vkTagSig firstHash
    (fun _ => 1) computableInPolyTime_firstHash (fun _ _ => rfl) (by polytime) (by decide)
    tagForger fun k _ x _ => by simp [vkTagSig, tagForger]

private theorem vkTagSig_keyColl_le_half :
    ((ProbComp.eval (vkTagSig.keyGen 1)).bind fun x₀ =>
      (ProbComp.eval (vkTagSig.keyGen 1)).map fun x₁ => decide (x₀.1 = x₁.1)) true ≤
      (1 : ℝ≥0∞) / 2 := by
  simp only [vkTagSig, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
    pmf_norm]
  refine PMF.bind_apply_le_on_support _ fun b₀ _ => ?_
  simp only [PMF.bind_apply, PMF.pure_apply]
  rw [tsum_eq_single b₀]
  · simp only [decide_true, ↓reduceIte, mul_one, ← inv_eq_one_div]
    simpa using BitString.uniformList_apply_le 1 b₀
  · intro b₁ hb₁
    simp [hb₁.symm]

example :
    Game.succProbability (ProbComp.eval (vkTagSig.eufOneTimeGame
      (MerkleSignature.oneTimeForger vkTagSig firstHash (fun _ => 1) (fun n => n + 1)
        (MerkleSignature.oneQueryLeafZeroPkForger [false] [true] tagForger)) 1)) ≤ 3 / 4 := by
  have hbound := MerkleSignature.succProbability_eufOneTimeGame_oneTimeForger_leafZero_le vkTagSig
    firstHash (fun _ => 1) (fun n => n + 1) tagForger (n := 1) (m₀ := [false]) (m₁ := [true])
    fun k _ x₀ _ x₁ _ hv => by
      simp only [vkTagSig, tagForger, beq_iff_eq] at hv
      exact List.append_cancel_left hv
  have hnn : (((ProbComp.eval (vkTagSig.keyGen 1)).bind fun x₀ =>
      (ProbComp.eval (vkTagSig.keyGen 1)).map fun x₁ =>
        decide (x₀.1 = x₁.1)) true).toNNReal ≤ 1 / 2 := by
    refine (ENNReal.toNNReal_mono (by simp) vkTagSig_keyColl_le_half).trans_eq ?_
    rw [ENNReal.toNNReal_div, ENNReal.toNNReal_one, ENNReal.toNNReal_ofNat]
  refine hbound.trans ?_
  calc (1 + ((2 ^ 1 - 1 : ℕ) : ℝ≥0) * (((ProbComp.eval (vkTagSig.keyGen 1)).bind fun x₀ =>
          (ProbComp.eval (vkTagSig.keyGen 1)).map fun x₁ =>
            decide (x₀.1 = x₁.1)) true).toNNReal) / (2 ^ 1 : ℝ≥0)
      ≤ (1 + ((2 ^ 1 - 1 : ℕ) : ℝ≥0) * ((1 : ℝ≥0) / 2)) / (2 ^ 1 : ℝ≥0) := by gcongr
    _ = 3 / 4 := by norm_num

end CslibFrontierTests.Crypto.ConcreteHashTreeSigs
