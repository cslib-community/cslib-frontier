/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Computational.IndexedSignature.Concrete
public import CslibFrontier.Crypto.Computational.IndexedSignature.Double
public import CslibFrontier.Crypto.Computational.MerkleSignature.Concrete
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# Concrete quantitative security tests for indexed and Merkle signatures

Constructive behavioral tests on finite schemes for:
1. `CslibFrontier.Crypto.Computational.IndexedSignature.Concrete` (`WithinKeyedQueries`,
   `counterForger_isQueryBounded`, zero-capacity boundary, `counterEufCmaGame` `SuccWithin`
   transfer, and zero-query `1` lower bounds on `counterEufCmaGame` and `S.double`);
2. `CslibFrontier.Crypto.Computational.MerkleSignature.Concrete` (`oneTimeForger` query budget,
   `indexedEufCmaGame` `SuccWithin` transfer, `1`-query collision break `1`, and a finite
   `1`-bit-key plug-and-pray separation of `1` vs `≤ 3 / 4 < 1`).
-/

public section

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

-- At zero capacity, `counterForger` makes `min q 0 = 0` queries and every forger scores `0`.
example (A : Forger) (n q : ℕ) (hq : IndexedSignatureScheme.WithinKeyedQueries n q A) :
    IndexedSignatureScheme.WithinKeyedQueries n 0
      (zeroCapIndexed.counterForger (fun _ _ => 0) A) := by
  simpa only [zeroCapIndexed, Nat.min_zero] using
    zeroCapIndexed.withinKeyedQueries_counterForger (fun _ _ => 0) A hq

theorem succProbability_counterEufCmaGame_eq_zero_of_capacity_eq_zero
    (S : IndexedSignatureScheme) (adversary : Forger) {n : ℕ} (hcap : S.capacity n = 0) :
    Game.succProbability (ProbComp.eval (S.counterEufCmaGame adversary n)) = 0 := by
  have hfalse : ProbComp.eval (S.counterEufCmaGame adversary n) = PMF.pure false := by
    simp only [IndexedSignatureScheme.counterEufCmaGame, hcap, Nat.not_lt_zero, decide_false,
      Bool.false_and, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]
  simp only [Game.succProbability, hfalse, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
    ENNReal.toNNReal_zero]

/-- Zero-query counter forger using a verification-key-only forgery map `forge` at index `0`. -/
def zeroQueryCounterForger (forge : List Bool → List Bool × List Bool) : Forger :=
  fun _ pk =>
    return ((forge pk).1, encProd encUnary encBits (0, (forge pk).2))

theorem withinKeyedQueries_zeroQueryCounterForger
    (forge : List Bool → List Bool × List Bool) (n : ℕ) :
    IndexedSignatureScheme.WithinKeyedQueries n 0 (zeroQueryCounterForger forge) :=
  fun _ => .pure _ 0

theorem succProbability_counterEufCmaGame_eq_one_of_pkForge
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

/-- Zero-query slot-`0` forger against `S.double`, unpacking `pk₀` from `doubleKeyDecoder`. -/
def slotZeroPkForger (forge : List Bool → List Bool × List Bool) : IndexedForger :=
  fun _ pk =>
    let pk₀ := (IndexedSignatureScheme.doubleKeyDecoder.decode pk).1
    return (0, (forge pk₀).1, (forge pk₀).2)

theorem withinKeyedQueries_slotZeroPkForger
    (forge : List Bool → List Bool × List Bool) (n : ℕ) :
    IndexedSignatureScheme.WithinKeyedQueries n 0 (slotZeroPkForger forge) :=
  fun _ => .pure _ 0

theorem succProbability_double_slotZeroPkForger (S : IndexedSignatureScheme)
    (hcap : ∀ n, 1 ≤ S.capacity n) (forge : List Bool → List Bool × List Bool) {n : ℕ}
    (hforge : ∀ k ∈ (ProbComp.eval (S.keyGen n)).support,
      S.verify k.1 0 (forge k.1).1 (forge k.1).2 = true) :
    Game.succProbability
        (ProbComp.eval ((S.double hcap).indexedEufCmaGame (slotZeroPkForger forge) n)) = 1 := by
  have hone : ProbComp.eval ((S.double hcap).indexedEufCmaGame (slotZeroPkForger forge) n) =
      PMF.pure true := by
    simp only [IndexedSignatureScheme.indexedEufCmaGame, IndexedSignatureScheme.double,
      IndexedSignatureScheme.doubleKeyGen, IndexedSignatureScheme.doubleVerify, slotZeroPkForger,
      ProbComp.eval_bind, ProbComp.eval_pure, OracleComp.interpret_pure, StateT.run_pure,
      PMF.bind_bind, PMF.pure_bind]
    refine (PMF.bind_congr_on_support _ _ _ fun k₀ hk₀ => ?_).trans
      (PMF.bind_const _ (PMF.pure true))
    refine (PMF.bind_congr_on_support _ _ _ fun k₁ _ => ?_).trans
      (PMF.bind_const _ (PMF.pure true))
    simp only [IndexedSignatureScheme.doubleKeyDecoder.decode_enc, hforge k₀ hk₀,
      List.contains_nil, Bool.not_false, beq_self_eq_true, Bool.true_or, Bool.and_true]
    rfl
  simp only [Game.succProbability, hone, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]

example (A : Forger) (n : ℕ) :
    Game.succProbability (ProbComp.eval (zeroCapIndexed.counterEufCmaGame A n)) = 0 :=
  succProbability_counterEufCmaGame_eq_zero_of_capacity_eq_zero zeroCapIndexed A rfl

-- Unconditional `counterEufCmaGame` `SuccWithin` transfer at capacity `2` (`ε = 1`), plus
-- zero-query probability-`1` lower bounds against both `counterEufCmaGame` and `double`.
example :
    Game.SuccWithin (fun A n => ProbComp.eval (nonemptySigIndexed.counterEufCmaGame A n))
      IndexedSignatureScheme.WithinKeyedQueries (fun _ _ => 1) :=
  nonemptySigIndexed.counterEufCmaGame_succWithin_of_reduction_le (fun _ _ => 4)
    (fun _ _ _ j hj _ σ hσ => by
      dsimp only [nonemptySigIndexed] at hj hσ
      rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hσ
      subst hσ
      have hcases : j = 0 ∨ j = 1 := by omega
      rcases hcases with rfl | rfl <;> decide)
    (fun _ _ _ _ => Game.succProbability_le_one _)

private def nonemptyPkForge (pk : List Bool) : List Bool × List Bool := ([], pk)

example (n : ℕ) :
    IndexedSignatureScheme.WithinKeyedQueries n 0 (zeroQueryCounterForger nonemptyPkForge) :=
  withinKeyedQueries_zeroQueryCounterForger nonemptyPkForge n

example (n : ℕ) :
    Game.succProbability (ProbComp.eval (nonemptySigIndexed.counterEufCmaGame
      (zeroQueryCounterForger nonemptyPkForge) n)) = 1 :=
  succProbability_counterEufCmaGame_eq_one_of_pkForge
    nonemptySigIndexed nonemptyPkForge (by simp [nonemptySigIndexed]) fun k hk => by
      have heq : k = ([true], [false]) :=
        (PMF.mem_support_pure_iff _ _).mp (by simpa [nonemptySigIndexed] using hk)
      subst heq
      decide

example (n : ℕ) :
    IndexedSignatureScheme.WithinKeyedQueries n 0 (slotZeroPkForger nonemptyPkForge) :=
  withinKeyedQueries_slotZeroPkForger nonemptyPkForge n

example (n : ℕ) :
    Game.succProbability (ProbComp.eval
      ((nonemptySigIndexed.double fun _ => by simp [nonemptySigIndexed]).indexedEufCmaGame
        (slotZeroPkForger nonemptyPkForge) n)) = 1 :=
  succProbability_double_slotZeroPkForger
    nonemptySigIndexed (fun _ => by simp [nonemptySigIndexed]) nonemptyPkForge fun k hk => by
      have heq : k = ([true], [false]) :=
        (PMF.mem_support_pure_iff _ _).mp (by simpa [nonemptySigIndexed] using hk)
      subst heq
      decide

/-! ### `MerkleSignature.Concrete` behavioral checks -/

-- Every `1`-query `oneTimeForger` uses at most `1` external query, and `firstHash` has an
-- immediate `1`-query collision break at probability `1`.
example (adversary : IndexedForger) {n q : ℕ}
    (hq : IndexedSignatureScheme.WithinKeyedQueries n q adversary) :
    IndexedSignatureScheme.WithinKeyedQueries n (min q 1)
      (MerkleSignature.oneTimeForger vkTagSig firstHash (fun _ => 1)
        (fun n => n + 1) adversary) :=
  MerkleSignature.withinKeyedQueries_oneTimeForger vkTagSig firstHash _ _ adversary hq

example (n : ℕ) :
    Game.succProbability (ProbComp.eval
      ((MerkleSignature.scheme vkTagSig firstHash (fun _ => 1) computableInPolyTime_firstHash
        (fun _ _ => rfl) (by polytime)).indexedEufCmaGame
          (MerkleSignature.collisionForgeAdv [false] [true]) n)) = 1 :=
  MerkleSignature.succProbability_indexedEufCmaGame_eq_one_of_collision vkTagSig firstHash
    (fun _ => 1) computableInPolyTime_firstHash (fun _ _ => rfl) (by polytime) (by decide)
    fun _ _ => rfl

-- Unconditional `indexedEufCmaGame` `SuccWithin` transfer (`ε_ots = 1, ε_cr = 1`) yields `3`.
example :
    Game.SuccWithin
      (fun A n => ProbComp.eval
        ((MerkleSignature.scheme vkTagSig firstHash (fun _ => 1) computableInPolyTime_firstHash
          (fun _ _ => rfl) (by polytime)).indexedEufCmaGame A n))
      IndexedSignatureScheme.WithinKeyedQueries (fun _ _ => 3) := by
  have h := MerkleSignature.indexedEufCmaGame_succWithin_of_reduction_le vkTagSig firstHash
    (fun _ => 1) computableInPolyTime_firstHash (fun _ _ => rfl) (by polytime) (fun n => n + 1)
    (fun n x hx msg hmsg σ hσ => by
      simp only [vkTagSig, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hx hσ
      obtain ⟨b, hb, rfl⟩ := hx
      subst hσ
      rw [List.length_append, hmsg, BitString.length_of_mem_support_uniformList hb])
    (fun _ _ _ _ => Game.succProbability_le_one _)
    (fun _ _ _ _ => Game.succProbability_le_one _)
  intro n q A hq
  exact (h n q A hq).trans (by norm_num)

-- Concrete `1` vs `≤ 3 / 4` plug-and-pray separation on `vkTagSig` (`p_keyColl ≤ 1 / 2`).
private def tagForger (k vk₀ : List Bool) : List Bool := firstHash k [true] ++ vk₀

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
  simp only [vkTagSig, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList, pmf_norm,
    PMF.bind_apply, PMF.pure_apply]
  refine (tsum_le_tsum fun b₀ =>
    mul_le_mul_of_nonneg_left (c := (2 : ℝ≥0∞)⁻¹) ?_ zero_le).trans_eq ?_
  · rw [tsum_eq_single b₀]
    · simp only [decide_true, ↓reduceIte, mul_one]
      simpa using BitString.uniformList_apply_le 1 b₀
    · intro b₁ hb₁
      simp [hb₁.symm]
  · rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, inv_eq_one_div]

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
