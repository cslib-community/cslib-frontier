/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Crypto.Negligible
public import CslibFrontier.Crypto.Models.AIROM.SaltedTreeHash.Defs
import CslibFrontier.Crypto.Models.AIROM.Salted
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Salted Tree-Hash Preimage Resistance in the `BF-ROM` and `AI-ROM`

This module reduces depth-`d` salted binary tree-hash random-target preimage resistance directly
to `Salted.bfrom_saltedRoPreimage_le`, proving the `(P, T)`-`BF-ROM` bound
`P / (|K| * |X|) + (T + 2 ^ d) / |X|`.

We lift the resulting `BF-ROM` bound through bit-fixing presampling to obtain concrete
`(S, T)`-`AI-ROM` bounds and an asymptotic `Negligible` corollary assuming `Filter.Eventually`
`2 ^ n <= |X n|` and `Negligible (S n / (|K n| * |X n|))` (with no redundant `2 ^ n <= |K n|`
assumption).

## Main results

* `Cslib.Crypto.AIROM.SaltedTreeHash.bfrom_saltedTreePreimg_le`: concrete `(P, T)`-`BF-ROM`
  tree-hash preimage bound `P / (|K| * |X|) + (T + 2 ^ d) / |X|`.
* `Cslib.Crypto.AIROM.SaltedTreeHash.airom_saltedTreePreimg_le`,
  `Cslib.Crypto.AIROM.SaltedTreeHash.airom_saltedTreePreimg_le_two`: concrete `(S, T)`-`AI-ROM`
  bounds via bit-fixing presampling.
* `Cslib.Crypto.AIROM.SaltedTreeHash.negligible_airom_saltedTreePreimg`: asymptotic `Negligible`
  preimage resistance without a redundant `2 ^ n <= |K n|` hypothesis.
-/

namespace Cslib.Crypto.AIROM.SaltedTreeHash

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Reduction of Salted Tree-Hash Preimage Resistance to Compression Preimage -/

section TreePreimage

variable {K X : Type}
  [Fintype K] [Nonempty K] [DecidableEq K]
  [Fintype X] [Nonempty X] [DecidableEq X]

private noncomputable def treePreimgToRo (d : ℕ)
    (B : K × X → ProbOracleComp (fun _ : K × TreeInput X => X) (Fin (2 ^ d) → X)) :
    K × X → ProbOracleComp (fun _ : K × TreeInput X => X) (TreeInput X) := fun c => do
  let m ← B c
  let r ← merkleTreeRootM c.1 m
  return .root r

omit [Fintype K] [Nonempty K] [DecidableEq K] [Fintype X] [Nonempty X] [DecidableEq X] in
private theorem isQueryBounded_treePreimgToRo {d T : ℕ}
    {B : K × X → ProbOracleComp (fun _ : K × TreeInput X => X) (Fin (2 ^ d) → X)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ c, (treePreimgToRo d B c).IsQueryBounded (T + (2 ^ d - 1)) := fun c => by
  unfold treePreimgToRo
  refine ((hB c).bind fun m =>
    (isQueryBounded_merkleTreeRootM c.1 m).bind fun _ => .pure _ 0).mono (by omega)

/-- **BF-ROM Salted Tree-Hash Preimage Bound.** Against any `P`-bit-fixing oracle `O`, every
`T`-query algorithm given a uniform salt `a <- K` and target `y <- X` finds a `2 ^ d`-block
preimage under `treeHash` with probability at most `P / (|K| * |X|) + (T + 2 ^ d) / |X|`.
Valid for all `P, T, d : Nat`. -/
public theorem bfrom_saltedTreePreimg_le {P T d : ℕ}
    (O : BitFixingOracle (K × TreeInput X) X P)
    (B : K × X → ProbOracleComp (fun _ : K × TreeInput X => X) (Fin (2 ^ d) → X))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedTreePreimgExp d) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card K : ℝ) * (Fintype.card X : ℝ)) +
        ((T + 2 ^ d : ℕ) : ℝ) / (Fintype.card X : ℝ) := by
  have heq : bfromGame O (saltedTreePreimgExp d) B =
      bfromGame O saltedRoPreimageExp (treePreimgToRo d B) := by
    unfold bfromGame evalAgainstOracle saltedTreePreimgExp saltedRoPreimageExp treePreimgToRo
      treeHashEvalM
    refine congrArg (O.toPMF.bind ·) (funext fun H => ?_)
    simp [bind_assoc]
  rw [heq]
  have hpre := bfrom_saltedRoPreimage_le O (treePreimgToRo d B) (isQueryBounded_treePreimgToRo hB)
  have hpow : 1 ≤ 2 ^ d := Nat.two_pow_pos d
  have hnum : T + (2 ^ d - 1) + 1 = T + 2 ^ d := by omega
  rw [hnum, add_div, div_div] at hpre
  exact hpre

/-- **AI-ROM Salted Tree-Hash Preimage Bound.** Every `(S, T)`-`AI-ROM` adversary breaks
depth-`d` salted tree-hash random-target preimage resistance with probability at most
`exp(log 2 * (S + slack) * (T + 2 ^ d) / P) * (P / (|K| * |X|) + (T + 2 ^ d) / |X|) +
2 ^ (-slack)`. -/
public theorem airom_saltedTreePreimg_le {S T d P : ℕ}
    (A : AIROMAdversary (K × TreeInput X) X S (K × X) (Fin (2 ^ d) → X))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedTreePreimgGame d A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 2 ^ d : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / ((Fintype.card K : ℝ) * (Fintype.card X : ℝ)) +
            ((T + 2 ^ d : ℕ) : ℝ) / (Fintype.card X : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  unfold saltedTreePreimgGame
  exact airom_to_bfrom_search_of_le (saltedTreePreimgExp d)
    (fun _ hB => isQueryBounded_saltedTreePreimgExp hB) A hA hP hslack fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedTreePreimg_le O (A.online σ) (hA.online_bounded σ)

/-- **AI-ROM Salted Tree-Hash Preimage Bound in the Standard Regime
`(S + slack) * (T + 2 ^ d) <= P`.** -/
public theorem airom_saltedTreePreimg_le_two {S T d P : ℕ}
    (A : AIROMAdversary (K × TreeInput X) X S (K × X) (Fin (2 ^ d) → X))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + 2 ^ d : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedTreePreimgGame d A) : ℝ) ≤
      2 * ((P : ℝ) / ((Fintype.card K : ℝ) * (Fintype.card X : ℝ)) +
            ((T + 2 ^ d : ℕ) : ℝ) / (Fintype.card X : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  have hbf : (bfromMaxSucc (K × TreeInput X) X P T (saltedTreePreimgExp d) : ℝ) ≤
      (P : ℝ) / ((Fintype.card K : ℝ) * (Fintype.card X : ℝ)) +
        ((T + 2 ^ d : ℕ) : ℝ) / (Fintype.card X : ℝ) := by
    let bound : ℝ≥0 := (P : ℝ≥0) / ((Fintype.card K : ℝ≥0) * (Fintype.card X : ℝ≥0)) +
      ((T + 2 ^ d : ℕ) : ℝ≥0) / (Fintype.card X : ℝ≥0)
    have hle : bfromMaxSucc (K × TreeInput X) X P T (saltedTreePreimgExp d) ≤ bound :=
      bfromMaxSucc_le fun O B hB => by
        rw [← NNReal.coe_le_coe]
        simpa [bound] using bfrom_saltedTreePreimg_le O B hB
    simpa [bound] using NNReal.coe_le_coe.mpr hle
  unfold saltedTreePreimgGame
  exact (airom_to_bfrom_search_two (saltedTreePreimgExp d)
    (fun _ hB => isQueryBounded_saltedTreePreimgExp hB) A hA hslack hregime).trans
    (add_le_add (mul_le_mul_of_nonneg_left hbf zero_le_two) le_rfl)

end TreePreimage

/-- **Asymptotic `AI-ROM` Salted Tree-Hash Preimage Resistance.** For polynomially bounded
online query budget `T` and tree size `2 ^ d`, arbitrary advice schedule `S` with
`Negligible (S n / (|K n| * |X n|))`, and eventually `2 ^ n <= |X n|`, every
`(S n, T n)`-`AI-ROM` adversary family has negligible random-target preimage probability.
No separate `2 ^ n <= |K n|` assumption is needed. -/
public theorem negligible_airom_saltedTreePreimg {K X : ℕ → Type} [∀ n, Fintype (K n)]
    [∀ n, Nonempty (K n)] [∀ n, DecidableEq (K n)] [∀ n, Fintype (X n)]
    [∀ n, Nonempty (X n)] [∀ n, DecidableEq (X n)]
    {S T d : ℕ → ℕ} (hT : PolynomiallyBounded T)
    (hTwoPow : PolynomiallyBounded (fun n => 2 ^ d n))
    (hSKX : Negligible (fun n =>
      (S n : ℝ≥0) / ((Fintype.card (K n) : ℝ≥0) * (Fintype.card (X n) : ℝ≥0))))
    (hX : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (X n))
    (A : ∀ n, AIROMAdversary (K n × TreeInput (X n)) (X n) (S n) (K n × X n)
      (Fin (2 ^ d n) → X n))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (saltedTreePreimgGame (d n) (A n))) := by
  let polyS : ℕ → ℕ := fun n => 2 * (T n + 2 ^ d n)
  let polyX : ℕ → ℕ := fun n => 2 * (n + 2) * (T n + 2 ^ d n)
  have hTexp : PolynomiallyBounded (fun n => T n + 2 ^ d n) := hT.add hTwoPow
  have hpolyS : PolynomiallyBounded polyS := (PolynomiallyBounded.const 2).mul hTexp
  have hpolyX : PolynomiallyBounded polyX :=
    ((PolynomiallyBounded.const 2).mul (PolynomiallyBounded.id.add (.const 2))).mul hTexp
  have hneg : Negligible (fun n =>
      (polyS n : ℝ≥0) * ((S n : ℝ≥0) /
          ((Fintype.card (K n) : ℝ≥0) * (Fintype.card (X n) : ℝ≥0))) +
        (polyX n : ℝ≥0) / (2 : ℝ≥0) ^ n + ((2 : ℝ≥0) ^ (n + 1))⁻¹) :=
    ((hSKX.polynomiallyBounded_mul hpolyS).add (by negligible)).add (by negligible)
  refine negligible_of_eventually_le hneg ?_
  filter_upwards [hX] with n hXn
  let P : ℕ := (S n + (n + 1)) * (T n + 2 ^ d n)
  have hb := airom_saltedTreePreimg_le_two (A n) (hA n) (P := P)
    (slack := ((n + 1 : ℕ) : ℝ)) (by positivity)
    (le_of_eq (by
      simp only [P]
      push_cast
      ring))
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
  have hK1 : (1 : ℝ) ≤ (Fintype.card (K n) : ℝ) := by exact_mod_cast Fintype.card_pos (α := K n)
  have hXn' : (2 : ℝ) ^ n ≤ (Fintype.card (X n) : ℝ) := by exact_mod_cast hXn
  have hKX : (2 : ℝ) ^ n ≤ (Fintype.card (K n) : ℝ) * (Fintype.card (X n) : ℝ) := by nlinarith
  have hPsplit : 2 * ((P : ℝ) / ((Fintype.card (K n) : ℝ) * (Fintype.card (X n) : ℝ))) =
      (polyS n : ℝ) * ((S n : ℝ) / ((Fintype.card (K n) : ℝ) * (Fintype.card (X n) : ℝ))) +
        2 * ((n + 1 : ℕ) : ℝ) * ((T n + 2 ^ d n : ℕ) : ℝ) /
          ((Fintype.card (K n) : ℝ) * (Fintype.card (X n) : ℝ)) := by
    simp only [P, polyS]
    push_cast
    ring
  have hrest :
      2 * ((n + 1 : ℕ) : ℝ) * ((T n + 2 ^ d n : ℕ) : ℝ) /
          ((Fintype.card (K n) : ℝ) * (Fintype.card (X n) : ℝ)) +
        2 * (((T n + 2 ^ d n : ℕ) : ℝ) / (Fintype.card (X n) : ℝ)) ≤
      (polyX n : ℝ) / (2 : ℝ) ^ n := by
    calc _ ≤ 2 * ((n + 1 : ℕ) : ℝ) * ((T n + 2 ^ d n : ℕ) : ℝ) / (2 : ℝ) ^ n +
              2 * (((T n + 2 ^ d n : ℕ) : ℝ) / (2 : ℝ) ^ n) := by gcongr
      _ = (polyX n : ℝ) / (2 : ℝ) ^ n := by
            dsimp only [polyX]
            push_cast
            ring
  rw [← NNReal.coe_le_coe]
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_inv, NNReal.coe_pow,
    NNReal.coe_natCast, NNReal.coe_ofNat]
  linarith

end Cslib.Crypto.AIROM.SaltedTreeHash
