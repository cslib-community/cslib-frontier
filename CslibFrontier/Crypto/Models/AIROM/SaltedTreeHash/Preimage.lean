/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Crypto.Negligible
public import CslibFrontier.Crypto.Models.AIROM.SaltedTreeHash.Defs
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Salted Tree-Hash Preimage Resistance in the `BF-ROM` and `AI-ROM`

This module proves the `(P, T)`-`BF-ROM` salted compression random-target preimage bound
`P / (|K| * |X|) + (T + 1) / |X|` for any salted random oracle `H : K x D -> X`, and reduces
depth-`d` salted binary tree-hash random-target preimage resistance directly to it.

We lift the resulting `BF-ROM` bound `P / (|K| * |X|) + (T + 2 ^ d) / |X|` through bit-fixing
presampling to obtain concrete `(S, T)`-`AI-ROM` bounds and an asymptotic `Negligible` corollary
assuming `Filter.Eventually` `2 ^ n <= |X n|` and `Negligible (S n / (|K n| * |X n|))` (with no
redundant `2 ^ n <= |K n|` assumption).

## Main definitions

* `Cslib.Crypto.AIROM.SaltedTreeHash.saltedRoPreimageExp`: salted compression random-target
  preimage experiment on `K x D -> X`.

## Main results

* `Cslib.Crypto.AIROM.SaltedTreeHash.bfrom_saltedRoPreimage_le`: concrete `(P, T)`-`BF-ROM`
  salted compression preimage bound `P / (|K| * |X|) + (T + 1) / |X|`.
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

/-! ### Salted Compression Random-Target Preimage Bound in the `BF-ROM` -/

/-- Salted random-oracle preimage experiment on `H : K x D -> X`: sample a uniform salt `a <- K`
and target `y <- X`, run `B (a, y)`, query `H (a, x)`, and accept iff `H (a, x) = y`. -/
@[expose] public noncomputable def saltedRoPreimageExp {K D X : Type}
    [Fintype K] [Nonempty K] [Fintype X] [Nonempty X] [DecidableEq X]
    (B : K × X → ProbOracleComp (fun _ : K × D => X) D) :
    ProbOracleComp (fun _ : K × D => X) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ K)
  let y ← ProbOracleComp.sample ($ᵗ X)
  let x ← B (a, y)
  let y' ← ProbOracleComp.query (a, x)
  return decide (y' = y)

section CompressionPreimage

variable {K D X : Type}
  [Fintype K] [DecidableEq K] [Fintype D] [DecidableEq D]
  [Fintype X] [Nonempty X] [DecidableEq X]

private noncomputable def saltedHitTarget (a : K) (y : X)
    (p : ProbOracleComp (fun _ : K × D => X) D) :
    ProbOracleComp (fun _ : K × D => X) Bool := do
  let x ← p
  let y' ← ProbOracleComp.query (a, x)
  return decide (y' = y)

omit [Fintype K] [DecidableEq K] [Fintype D] [DecidableEq D] [Fintype X] [Nonempty X] in
private theorem saltedHitTarget_bind {α : Type} (a : K) (y : X)
    (p : ProbOracleComp (fun _ : K × D => X) α)
    (cont : α → ProbOracleComp (fun _ : K × D => X) D) :
    saltedHitTarget a y (p >>= cont) = p >>= fun v => saltedHitTarget a y (cont v) := by
  simp [saltedHitTarget, bind_assoc]

private theorem cylinderAcc_query_unfixed_hit_le {P : ℕ} (O : BitFixingOracle (K × D) X P)
    {y : X} {m : ℕ} {J : Finset (K × D)} (hJI : Disjoint J O.fixed)
    {z : K × D → X} {q : K × D} (hqI : q ∉ O.fixed)
    (hqJ : q ∉ J) (f : X → ProbOracleComp (fun _ : K × D => X) Bool)
    (ih : ∀ r, r ≠ y →
      cylinderAcc O.toPMF (insert q J) (Function.update z q r) (f r) ≤
        (((m : ℕ) : ℝ) / (Fintype.card X : ℝ)) *
          (1 / (Fintype.card X : ℝ) ^ (insert q J).card)) :
    cylinderAcc O.toPMF J z (OracleComp.query (Sum.inr q) >>= f) ≤
      (((m + 1 : ℕ) : ℝ) / (Fintype.card X : ℝ)) * (1 / (Fintype.card X : ℝ) ^ J.card) := by
  have hX_pos : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  have hJI' : Disjoint (insert q J) O.fixed := Finset.disjoint_insert_left.mpr ⟨hqI, hJI⟩
  have hcard' : (insert q J).card = J.card + 1 := Finset.card_insert_of_notMem hqJ
  rw [cylinderAcc_split_coord O.toPMF z hqJ f]
  have hterm (r : X) :
      cylinderAcc O.toPMF (insert q J) (Function.update z q r) (f r) ≤
        (if r = y then 1 / (Fintype.card X : ℝ) ^ (J.card + 1) else 0) +
          ((m : ℝ) / (Fintype.card X : ℝ)) * (1 / (Fintype.card X : ℝ) ^ (J.card + 1)) := by
    by_cases hry : r = y
    · rw [ite_eq_left hry]
      have h := cylinderAcc_le_cylinder O.toPMF (insert q J) (Function.update z q r) (f r)
      rw [O.toPMF_cylinder_toReal hJI', hcard'] at h
      exact h.trans (le_add_of_nonneg_right (by positivity))
    · rw [ite_eq_right hry, zero_add, ← hcard']
      exact ih r hry
  refine (Finset.sum_le_sum fun r _ => hterm r).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ite_eq_left (Finset.mem_univ y), pow_succ]
  push_cast
  field_simp [hX_pos.ne']
  ring

private theorem cylinderAcc_saltedHitTarget_le {P : ℕ} (O : BitFixingOracle (K × D) X P)
    {a : K} {y : X} (hyI : ∀ u ∈ O.fixed, u.1 = a → O.vals u ≠ y)
    {p : ProbOracleComp (fun _ : K × D => X) D} {k : ℕ} (hp : p.IsQueryBounded k) :
    ∀ J : Finset (K × D), Disjoint J O.fixed →
      ∀ z : K × D → X, (∀ u ∈ J, u.1 = a → z u ≠ y) →
        cylinderAcc O.toPMF J z (saltedHitTarget a y p) ≤
          (((k + 1 : ℕ) : ℝ) / (Fintype.card X : ℝ)) * (1 / (Fintype.card X : ℝ) ^ J.card) := by
  induction hp with
  | pure x n =>
    intro J hJI z hyJ
    rw [show saltedHitTarget a y (pure x) =
        OracleComp.query (Sum.inr (a, x)) >>= fun y' => pure (decide (y' = y)) by
      simp [saltedHitTarget, ProbOracleComp.query]]
    have hstep (r : X) (hr : r ≠ y) :
        cylinderAcc O.toPMF (insert (a, x) J) (Function.update z (a, x) r)
          (pure (decide (r = y))) ≤ 0 := by
      rw [decide_eq_false hr, cylinderAcc_pure_false]
    by_cases hxI : (a, x) ∈ O.fixed
    · rw [cylinderAcc_query_inr_fixed O.toPMF J z
        (fun H hH => (O.mem_support_toPMF_iff H).mp hH) hxI,
        decide_eq_false (hyI (a, x) hxI rfl), cylinderAcc_pure_false]
      positivity
    · by_cases hxJ : (a, x) ∈ J
      · rw [cylinderAcc_query_inr_mem O.toPMF z hxJ,
          decide_eq_false (hyJ (a, x) hxJ rfl), cylinderAcc_pure_false]
        positivity
      · refine (cylinderAcc_query_unfixed_hit_le (y := y) (m := 0) O hJI hxI hxJ _
          fun r hr => ?_).trans (by
            gcongr
            exact Nat.zero_le n)
        simpa using hstep r hr
  | liftBind q cont n _ ih =>
    intro J hJI z hyJ
    cases q with
    | inl m =>
      rw [saltedHitTarget_bind, cylinderAcc_query_inl]
      simp only [Sum.elim_inl, add_zero]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c J hJI z hyJ)
        (by positivity)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    | inr q =>
      rw [saltedHitTarget_bind]
      simp only [Sum.elim_inr]
      by_cases hqI : q ∈ O.fixed
      · rw [cylinderAcc_query_inr_fixed O.toPMF J z
          (fun H hH => (O.mem_support_toPMF_iff H).mp hH) hqI]
        exact (ih (O.vals q) J hJI z hyJ).trans (by
          gcongr
          omega)
      · by_cases hqJ : q ∈ J
        · rw [cylinderAcc_query_inr_mem O.toPMF z hqJ]
          exact (ih (z q) J hJI z hyJ).trans (by
            gcongr
            omega)
        · exact cylinderAcc_query_unfixed_hit_le (y := y) (m := n + 1) O hJI hqI hqJ _ fun r hry =>
            ih r (insert q J) (Finset.disjoint_insert_left.mpr ⟨hqI, hJI⟩)
              (Function.update z q r) fun u hu hua => by
                rcases Finset.mem_insert.mp hu with rfl | huJ
                · simp [hry]
                · simp [show u ≠ q from fun h => hqJ (h ▸ huJ), hyJ u huJ hua]

private theorem bfrom_saltedRoPreimage_eq_avg [Nonempty K] {P : ℕ}
    (O : BitFixingOracle (K × D) X P)
    (B : K × X → ProbOracleComp (fun _ : K × D => X) D) :
    (Game.succProbability (bfromGame O saltedRoPreimageExp B) : ℝ) =
      ((Fintype.card K : ℝ) * (Fintype.card X : ℝ))⁻¹ *
        ∑ p : K × X, Pr[evalAgainstOracle O.toPMF (saltedHitTarget p.1 p.2 (B p))] := by
  rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  have hrun (H : K × D → X) :
      Pr[(saltedRoPreimageExp B).run fun x => pure (H x)] =
        ((Fintype.card K : ℝ) * (Fintype.card X : ℝ))⁻¹ *
          ∑ p : K × X, Pr[(saltedHitTarget p.1 p.2 (B p)).run fun x => pure (H x)] := by
    unfold saltedRoPreimageExp saltedHitTarget
    simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    rw [← mul_assoc, mul_inv]
  simp_rw [hrun, evalAgainstOracle, Probability.PMF.bind_apply_toReal, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun H _ => ?_
  ring

/-- **BF-ROM Salted Compression Random-Target Preimage Bound.** Against any `P`-bit-fixing
oracle `O` on `K x D -> X`, every `T`-query algorithm given a uniform salt `a <- K` and target
`y <- X` finds `x` with `H (a, x) = y` with probability at most
`P / (|K| * |X|) + (T + 1) / |X|`. -/
public theorem bfrom_saltedRoPreimage_le [Nonempty K] {P T : ℕ}
    (O : BitFixingOracle (K × D) X P)
    (B : K × X → ProbOracleComp (fun _ : K × D => X) D)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O saltedRoPreimageExp B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card K : ℝ) * (Fintype.card X : ℝ)) +
        ((T + 1 : ℕ) : ℝ) / (Fintype.card X : ℝ) := by
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  rw [bfrom_saltedRoPreimage_eq_avg]
  let badPairs : Finset (K × X) := O.fixed.image fun u => (u.1, O.vals u)
  calc ((Fintype.card K : ℝ) * (Fintype.card X : ℝ))⁻¹ *
          ∑ p : K × X, Pr[evalAgainstOracle O.toPMF (saltedHitTarget p.1 p.2 (B p))]
      ≤ ((Fintype.card K : ℝ) * (Fintype.card X : ℝ))⁻¹ *
          ∑ p : K × X, ((if p ∈ badPairs then (1 : ℝ) else 0) +
            ((T + 1 : ℕ) : ℝ) / (Fintype.card X : ℝ)) := by
        gcongr with p
        by_cases hp : p ∈ badPairs
        · rw [ite_eq_left hp]
          exact (Probability.PMF.toReal_apply_le_one _ _).trans
            (le_add_of_nonneg_right (by positivity))
        · rw [ite_eq_right hp, zero_add]
          have hfa : ∀ u ∈ O.fixed, u.1 = p.1 → O.vals u ≠ p.2 := fun u hu hua hv =>
            hp (Finset.mem_image.mpr ⟨u, hu, Prod.ext hua hv⟩)
          simpa only [cylinderAcc_empty, Finset.card_empty, pow_zero, div_one, mul_one] using
            cylinderAcc_saltedHitTarget_le O hfa (hB p) ∅ (Finset.disjoint_empty_left _) O.vals
              (fun _ hu => absurd hu (Finset.notMem_empty _))
    _ = (badPairs.card : ℝ) / ((Fintype.card K : ℝ) * (Fintype.card X : ℝ)) +
          ((T + 1 : ℕ) : ℝ) / (Fintype.card X : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          nsmul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
          nsmul_eq_mul, mul_add, inv_mul_eq_div, Nat.cast_mul, ← mul_assoc,
          inv_mul_cancel₀ (mul_ne_zero hK.ne' hX.ne'), one_mul]
    _ ≤ _ := by
        gcongr
        exact_mod_cast Finset.card_image_le.trans O.card_le

end CompressionPreimage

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
  rwa [hnum] at hpre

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
