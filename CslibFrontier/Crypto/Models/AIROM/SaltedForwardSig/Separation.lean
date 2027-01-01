/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedForwardSig.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedForwardSig.AIROM
import CslibFrontier.Crypto.Models.AIROM.SaltedForwardSig.BFROM
import CslibFrontier.Crypto.Models.AIROM.SaltedForwardSig.KeyRecovery
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.NormNum

/-!
# Unsalted Symmetric Forward-Secure Signature (MAC) Break and Salted-vs-Unsalted Separation

This module constructs a zero-online-query preprocessing forger against the unsalted
(`Salt = Unit`) one-epoch symmetric (secret-key / MAC-style, verified under the epoch-0 secret key
`sk_0`) forward-secure signature scheme. Whenever `|K -> K| <= 2 ^ S`, the offline stage stores
the lookup table mapping each epoch-0 tag/signature on `m0` to the epoch-0 tag/signature on `m1`
under a chosen preimage key. Online, the forger reads the honest epoch-0 tag/signature from its
view and outputs the table entry as a past-epoch symmetric forgery on `m1`, with zero
random-oracle queries. It succeeds with probability at least `1 - (1 - 1 / |K|) ^ |K|`.

Combined with `airom_fsForge_le_two`, this gives a concrete separation witness at `L = 1`,
`K = BitString 4`, `Salt = BitString 32`, `S = 64`, `T = 0`, together with closed `T = 1`
non-vacuity examples.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedForwardSig.unsaltedFSTable`: the offline lookup table.
* `Cslib.Crypto.AIROM.SaltedForwardSig.unsaltedFSTableAdversary`: the unsalted symmetric forger.

## Main results

* `Cslib.Crypto.AIROM.SaltedForwardSig.isQueryBounded_unsaltedFSTableAdversary`: zero online
  random-oracle queries.
* `Cslib.Crypto.AIROM.SaltedForwardSig.succProbability_unsaltedFSTableAdversary_ge`: symmetric
  forgery probability at least `1 - (1 - 1 / |K|) ^ |K|`.
* `Cslib.Crypto.AIROM.SaltedForwardSig.salted_vs_unsalted_fs_separation`: concrete separation
  witness (`>= 1 / 2` unsalted vs `< 1 / 2` salted).
-/

namespace Cslib.Crypto.AIROM.SaltedForwardSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Unsalted Preprocessing Forger -/

/-- Offline lookup table of the unsalted symmetric break: each epoch-0 tag/signature on `m0` is
mapped to the epoch-0 tag/signature on `m1` under a chosen preimage key. -/
@[expose] public noncomputable def unsaltedFSTable {K E M : Type} [Nonempty K] (e0 : E)
    (m0 m1 : M) (H : FSDomain Unit K E M → K) : K → K :=
  open scoped Classical in
  Function.extend (fun k : K => H ((), tagSign e0 k m0)) (fun k => H ((), tagSign e0 k m1))
    fun _ => Classical.choice ‹Nonempty K›

/-- Zero-RO-query preprocessing forger against the unsalted (`Salt = Unit`) one-epoch symmetric
(MAC-style) scheme: stores `unsaltedFSTable` in `S >= log2 |K -> K|` advice bits and outputs the
table entry of the honest epoch-0 tag/signature as a forgery on `m1`. -/
public noncomputable def unsaltedFSTableAdversary {K E M : Type} [Fintype K] [Nonempty K]
    [DecidableEq K] (e0 : E) (m0 m1 : M) {S : ℕ} (hS : Fintype.card (K → K) ≤ 2 ^ S) :
    AIROMAdversary (FSDomain Unit K E M) K S (FSView Unit K 1) (Option (Fin 1 × M × K)) where
  preprocess H := tableEmb hS (unsaltedFSTable e0 m0 m1 H)
  online σ c :=
    let (_, sigs, _) := c
    pure (some (0, m1, Function.invFun (tableEmb hS) σ (sigs 0)))

/-- `unsaltedFSTableAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedFSTableAdversary {K E M : Type} [Fintype K]
    [Nonempty K] [DecidableEq K] (e0 : E) (m0 m1 : M) {S : ℕ}
    (hS : Fintype.card (K → K) ≤ 2 ^ S) :
    (unsaltedFSTableAdversary e0 m0 m1 hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => OracleComp.IsCostBounded.pure _ 0

private theorem prob_pure_decide (p : Prop) [Decidable p] :
    Pr[(pure (decide p) : ProbComp Bool)] = if p then 1 else 0 := by
  by_cases h : p
  · simp [h]
  · simp [h]

private theorem prob_unsaltedFS_run_eq {K E M : Type} [Fintype K] [Nonempty K] [DecidableEq K]
    [DecidableEq M] (e0 : E) {m0 m1 : M} (hne : m0 ≠ m1) {S : ℕ}
    (hS : Fintype.card (K → K) ≤ 2 ^ S) (H : FSDomain Unit K E M → K) :
    Pr[(fsForgeExp (fun _ : Fin 1 => e0) (fun _ => m0)
        ((unsaltedFSTableAdversary e0 m0 m1 hS).online
          ((unsaltedFSTableAdversary e0 m0 m1 hS).preprocess H))).run fun x => pure (H x)] =
      (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
        if H ((), tagSign e0 k m1) = unsaltedFSTable e0 m0 m1 H (H ((), tagSign e0 k m0))
        then (1 : ℝ) else 0 := by
  have hinv : Function.invFun (tableEmb hS) (tableEmb hS (unsaltedFSTable e0 m0 m1 H)) =
      unsaltedFSTable e0 m0 m1 H :=
    Function.leftInverse_invFun (tableEmb hS).injective _
  simp only [fsForgeExp, unsaltedFSTableAdversary, run_bind, run_sample, run_fsChainM, pure_bind,
    run_pure, hinv, fsVerifyM, hne.symm, ↓reduceIte, run_query, fsSigs, fsSign, fsKeys_zero,
    Fin.castSucc_zero, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, Nat.cast_one, inv_one,
    one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
    ← Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun k _ => prob_pure_decide _)

/-- **Unsalted Symmetric Forward-Signature Preprocessing Break.** Whenever `m0 != m1` and
`|K -> K| <= 2 ^ S`, the zero-RO-query `unsaltedFSTableAdversary` forges a past-epoch symmetric
tag/signature (verified under `sk_0`) against the unsalted (`Salt = Unit`) one-epoch scheme with
probability at least `1 - (1 - 1 / |K|) ^ |K|`. -/
public theorem succProbability_unsaltedFSTableAdversary_ge {K E M : Type}
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype E] [DecidableEq E]
    [Fintype M] [DecidableEq M] (e0 : E) {m0 m1 : M} (hne : m0 ≠ m1) {S : ℕ}
    (hS : Fintype.card (K → K) ≤ 2 ^ S) :
    1 - (1 - 1 / (Fintype.card K : ℝ)) ^ Fintype.card K ≤
      (Game.succProbability (fsForgeGame (Salt := Unit) (fun _ : Fin 1 => e0) (fun _ => m0)
        (unsaltedFSTableAdversary e0 m0 m1 hS)) : ℝ) := by
  classical
  let e : K ↪ FSDomain Unit K E M := ⟨fun k => ((), tagSign e0 k m0), fun _ _ h => by
    simpa using h⟩
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hexp := expected_image_card_uniformOracle (R := K) e
  rw [Game.coe_succProbability, fsForgeGame, airomGame, Probability.PMF.bind_apply_toReal]
  simp_rw [prob_unsaltedFS_run_eq e0 hne hS]
  have hlhs : 1 - (1 - 1 / (Fintype.card K : ℝ)) ^ Fintype.card K =
      (Fintype.card K : ℝ)⁻¹ * ∑ H : FSDomain Unit K E M → K,
        (uniformOracle (FSDomain Unit K E M) K H).toReal *
          ((Finset.univ.image fun k : K => H (e k)).card : ℝ) := by
    rw [hexp]
    field_simp
  rw [hlhs, Finset.mul_sum]
  refine Finset.sum_le_sum fun H _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (image_card_le_sum_extend (fun k : K => H (e k)) (fun k _ => H ((), tagSign e0 k m1))
      (fun _ => Classical.choice ‹Nonempty K›)) (by positivity))
    ENNReal.toReal_nonneg

/-! ### Concrete Separation Witness and Non-Vacuity Examples -/

/-- **Salted vs. Unsalted Separation Witness.** On `K = BitString 4`, `E = Unit`, `M = Bool`,
`L = 1`, `S = 64`, and `T = 0` online random-oracle queries: the unsalted (`Salt = Unit`) scheme is
broken with probability at least `1 / 2` by `unsaltedFSTableAdversary () false true`, whereas every
`(64, 0)`-`AI-ROM` forger against the salted scheme with `Salt = BitString 32` succeeds with
probability strictly below `1 / 2`. -/
public theorem salted_vs_unsalted_fs_separation :
    (∃ (hS : Fintype.card (BitString 4 → BitString 4) ≤ 2 ^ 64),
      (unsaltedFSTableAdversary (K := BitString 4) () false true hS).IsQueryBounded 0 ∧
      (1 / 2 : ℝ) ≤ (Game.succProbability (fsForgeGame (Salt := Unit)
        (fun _ : Fin 1 => ()) (fun _ => false)
        (unsaltedFSTableAdversary (K := BitString 4) () false true hS)) : ℝ)) ∧
    (∀ A : AIROMAdversary (FSDomain (BitString 32) (BitString 4) Unit Bool) (BitString 4) 64
        (FSView (BitString 32) (BitString 4) 1) (Option (Fin 1 × Bool × BitString 4)),
      A.IsQueryBounded 0 →
      (Game.succProbability (fsForgeGame (fun _ : Fin 1 => ()) (fun _ => false) A) : ℝ) <
        1 / 2) := by
  have hK_card : Fintype.card (BitString 4) = 16 := by simp [BitString]
  constructor
  · have hS : Fintype.card (BitString 4 → BitString 4) ≤ 2 ^ 64 := by simp [BitString]
    refine ⟨hS, isQueryBounded_unsaltedFSTableAdversary () false true hS, ?_⟩
    have h := succProbability_unsaltedFSTableAdversary_ge (K := BitString 4) ()
      Bool.false_ne_true hS
    rw [hK_card] at h
    exact le_trans (by norm_num) h
  · intro A hA
    have h := airom_fsForge_le_two (P := 204) (slack := 4) (fun _ : Fin 1 => ()) (fun _ => false)
      A hA (by norm_num) (by norm_num)
    have hS_card : Fintype.card (BitString 32) = 2 ^ 32 := by simp [BitString]
    have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [hS_card, hK_card, h2pow] at h
    exact lt_of_le_of_lt h (by norm_num)

/-- Non-vacuity (`T = 1`, `S = 0`): a one-query forger on one epoch over `K = BitString 8` succeeds
with probability at most `3 / 256`. -/
example (A : AIROMAdversary (FSDomain (BitString 32) (BitString 8) Unit Bool) (BitString 8) 0
      (FSView (BitString 32) (BitString 8) 1) (Option (Fin 1 × Bool × BitString 8)))
    (hA : A.IsQueryBounded 1) :
    (Game.succProbability (fsForgeGame (fun _ : Fin 1 => ()) (fun _ => false) A) : ℝ) ≤
      3 / 256 := by
  have h := airom_fsForge_zero_advice_le (fun _ : Fin 1 => ()) (fun _ => false) A hA
  have hK_card : Fintype.card (BitString 8) = 256 := by simp [BitString]
  rw [hK_card] at h
  norm_num at h
  exact h

/-- Non-vacuity (`T = 1`, `S = 0`): a one-query key-recovery adversary on one epoch over
`K = BitString 8` succeeds with probability at most `1 / 64`. -/
example (A : AIROMAdversary (FSDomain (BitString 32) (BitString 8) Unit Bool) (BitString 8) 0
      (FSView (BitString 32) (BitString 8) 1) (Option (Fin 1 × BitString 8)))
    (hA : A.IsQueryBounded 1) :
    (Game.succProbability (fsKeyGame (fun _ : Fin 1 => ()) (fun _ => false) A) : ℝ) ≤
      1 / 64 := by
  have h := airom_fsKey_zero_advice_le (fun _ : Fin 1 => ()) (fun _ => false) A hA
  have hK_card : Fintype.card (BitString 8) = 256 := by simp [BitString]
  rw [hK_card] at h
  norm_num at h
  exact h

/-- Non-vacuity (`T = 1`, `S = 64`): a one-query forger with `64` advice bits on one epoch over
`K = BitString 8` and `Salt = BitString 32` succeeds with probability below `1 / 8`. -/
example (A : AIROMAdversary (FSDomain (BitString 32) (BitString 8) Unit Bool) (BitString 8) 64
      (FSView (BitString 32) (BitString 8) 1) (Option (Fin 1 × Bool × BitString 8)))
    (hA : A.IsQueryBounded 1) :
    (Game.succProbability (fsForgeGame (fun _ : Fin 1 => ()) (fun _ => false) A) : ℝ) < 1 / 8 := by
  have h := airom_fsForge_le_two (P := 272) (slack := 4) (fun _ : Fin 1 => ()) (fun _ => false)
    A hA (by norm_num) (by norm_num)
  have hS_card : Fintype.card (BitString 32) = 2 ^ 32 := by simp [BitString]
  have hK_card : Fintype.card (BitString 8) = 256 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [hS_card, hK_card, h2pow] at h
  exact lt_of_le_of_lt h (by norm_num)

/-- Non-vacuity of secret-key correctness: an honest epoch tag verifies under its epoch key on a
concrete oracle. -/
example : fsVerify (fun q : FSDomain Unit Bool Unit Bool => decide (q.2 = tagSign () true false))
    () () true false
    (fsSign (fun q : FSDomain Unit Bool Unit Bool => decide (q.2 = tagSign () true false))
      () () true false) = true :=
  fsVerify_fsSign _ _ _ _ _

end Cslib.Crypto.AIROM.SaltedForwardSig
