/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Foundations.BooleanAnalysis.Affinity
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Foundations.Data.Code.Hadamard
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Probability.MajorityVote
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith
import CslibFrontier.Tactic.RealizePPT

/-!
# Finding a Fourier coefficient of magnitude above one half

For each coordinate, compare the target at uniform points and at the same points
with that coordinate flipped. A strict majority vote recovers the corresponding
bit of the heavy mask. The same sample is reused across coordinates. Replacing the target by its
negation leaves all comparisons unchanged, so negative coefficients work as well.

## Main results

* `isOraclePPTOn_heavyParity` certifies a polynomial clock on a native oracle machine.
* `heavyParity_failure_le` bounds the error of that program at any inverse margin
  parameter `d` with `d ε ≥ 1`. Taking `d = ⌈1/ε⌉` suffices.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Exercise 3.44.
-/

public section

namespace Cslib.MachineLearning.UniformLearning

open BitString Finset Cslib.Probability Turing.MultiTapeTM

private def readLabel (x : List Bool) : FunctionOracleComp Unit (List Bool) :=
  List.take 1 <$> ProbOracleComp.query ((), x)

private def difference (i : ℕ) (x : List Bool) : FunctionOracleComp Unit Bool := do
  let y ← readLabel x
  let z ← readLabel (x.zipWith Bool.xor ((List.range x.length).map fun j => decide (j = i)))
  pure (y.headD false ^^ z.headD false)

private def recoverBit (xs : List (List Bool)) (i : ℕ) : FunctionOracleComp Unit Bool :=
  (fun ys => decide (ys.length < 2 * ys.count true)) <$> xs.mapM (difference i)

private noncomputable def recoverMask (n r : ℕ) : FunctionOracleComp Unit (List Bool) := do
  let xs ← ProbOracleComp.sample (OracleComp.replicate (2 * r) (sampleList n))
  (List.range n).mapM (recoverBit xs)

/-- Recover a heavy parity in dimension `n` with inverse margin parameter `d`.
The output is its membership word in coordinate order. -/
noncomputable def heavyParity (n d : ℕ) : FunctionOracleComp Unit (List Bool) :=
  recoverMask n (3 * n * d ^ 2)

/-- The uniform oracle machine charges for generating the sample, writing all requests,
reading each reply bit and forming the majority votes. Its clock is polynomial in the
dimension and inverse margin parameter, both supplied in unary. -/
theorem isOraclePPTOn_heavyParity :
    IsOraclePPTOn (encProd encUnary encUnary) (encList encBool)
      (fun p => heavyParity p.1 p.2) := by
  have hread : IsOraclePPTOn encBits encBits readLabel :=
    IsOraclePPTOn.query_take () (by realize_ppt) (by realize_ppt)
  have hd : IsOraclePPTOn (encProd encUnary encBits) encBool
      (fun p => difference p.1 p.2) := by
    realize_ppt [difference]
  have hr : IsOraclePPTOn (encProd (encList encBits) encUnary) encBool
      (fun p => recoverBit p.1 p.2) := by
    unfold recoverBit
    apply IsOraclePPTOn.map (middle := encList encBool)
    · apply IsOraclePPTOn.mapMWith (item := encBits)
      · realize_ppt
      · apply hd.preprocess (prepare := fun p : (List (List Bool) × ℕ) × List Bool => (p.1.2, p.2))
        realize_ppt
    · realize_ppt
  unfold heavyParity recoverMask
  apply IsOraclePPTOn.bind_with (middle := encList encBits)
  · realize_ppt
  · apply IsOraclePPTOn.mapMWith (item := encUnary)
    · realize_ppt
    · apply hr.preprocess (prepare := fun p : ((ℕ × ℕ) × List (List Bool)) × ℕ => (p.1.2, p.2))
      realize_ppt

variable {n r : ℕ}

/-- Membership oracle reading the query as a string of `n` bits. -/
def labelOracle (f : BooleanFunction n) (q : Unit × List Bool) : ProbComp (List Bool) :=
  pure [f (ofList n q.2)]

private def vote (f : BooleanFunction n) (x : Fin (2 * r) → BitString n) (i : Fin n) : Bool :=
  decide (r < #{j | selfCorrect f (Pi.single i 1) (x j) = true})

private theorem run_votes (f : BooleanFunction n) (x : Fin (2 * r) → BitString n) :
    (((List.range n).mapM (recoverBit ((List.ofFn x).map List.ofFn))).run (labelOracle f)) =
      pure (List.ofFn (vote f x)) := by
  simp only [ProbOracleComp.run_mapM, recoverBit, ProbOracleComp.run_map, difference,
    ProbOracleComp.run_bind, readLabel, ProbOracleComp.run_query, labelOracle,
    ProbOracleComp.run_pure, map_pure, pure_bind, List.mapM_pure]
  congr 1
  refine List.ext_getElem (by simp) fun i hi hi' => ?_
  let k : Fin n := ⟨i, by simpa using hi'⟩
  have he (y : BitString n) :
      (List.ofFn y).zipWith Bool.xor ((List.range n).map
        fun j => decide (j = i)) = List.ofFn (Pi.single k 1 + y) := by
    refine List.ext_getElem (by simp) fun j hj hj' => ?_
    simp only [List.getElem_zipWith, List.getElem_ofFn, List.getElem_map, List.getElem_range,
      Pi.add_apply, Pi.single_apply, Fin.ext_iff, k, Bool.add_eq_xor]
    split <;> simp_all [Bool.xor_comm, Bool.one_eq_true, Bool.zero_eq_false]
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, List.map_ofFn,
    Function.comp_apply, he, ofList_ofFn, List.length_ofFn, count_true_ofFn, weight, vote,
    Nat.mul_lt_mul_left (by decide : 0 < 2)]
  simp [selfCorrect, k]

private theorem eval_recoverMask (f : BooleanFunction n) (r : ℕ) :
    ProbComp.eval ((recoverMask n r).run (labelOracle f)) =
      (PMF.uniformOfFintype (Fin (2 * r) → BitString n)).map
        (fun x => List.ofFn (vote f x)) := by
  rw [recoverMask, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbComp.eval_bind, ProbComp.eval_replicate_sampleList]
  simp only [PMF.bind_map, Function.comp_def, run_votes, ProbComp.eval_pure]
  rfl

variable {f : BooleanFunction n} {S : Finset (Fin n)} {ε : ℝ}

private theorem le_card_correct
    (h : 1 / 2 + ε ≤ |fourierCoeff (fun x => signVal (f x)) S|) (i : Fin n) :
    (1 - (1 / 2 - ε)) * (Fintype.card (BitString n) : ℝ) ≤
      #{y | selfCorrect f (Pi.single i 1) y = decide (i ∈ S)} := by
  obtain ⟨b, hb⟩ := exists_hammingDist_xor_parityOn_le_of_le_abs_fourierCoeff h
  have he : hammingDist (fun x => b ^^ f x) (parityOn S) =
      hammingDist f (fun x => b ^^ parityOn S x) := by
    unfold hammingDist
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and]
    cases b <;> cases f x <;> cases parityOn S x <;> decide
  rw [← he] at hb
  have hc := one_sub_two_mul_le_expect_selfCorrect hb (Pi.single i 1)
  have hpar : parityOn S (Pi.single i 1) = decide (i ∈ S) := by
    rw [parityOn_eq_sum]
    simp only [Pi.single_apply, sum_ite_eq']
    simp [Bool.one_eq_true, Bool.zero_eq_false]
  have hxor (y : BitString n) :
      selfCorrect (fun x => b ^^ f x) (Pi.single i 1) y = selfCorrect f (Pi.single i 1) y := by
    simp only [selfCorrect]
    cases b <;> cases f y <;> cases f (Pi.single i 1 + y) <;> rfl
  simp only [hpar, hxor, Fintype.expect_boole, nnratCast_dens] at hc
  rw [le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)] at hc
  convert hc using 2
  ring

/-- At most one mask has absolute Fourier coefficient strictly above one half.
For each bit, the self-correction test agrees with that bit on a strict majority. -/
theorem eq_of_half_lt_abs_fourierCoeff {T : Finset (Fin n)}
    (hS : 1 / 2 < |fourierCoeff (fun x => signVal (f x)) S|)
    (hT : 1 / 2 < |fourierCoeff (fun x => signVal (f x)) T|) : S = T := by
  ext i
  let ε := min |fourierCoeff (fun x => signVal (f x)) S|
    |fourierCoeff (fun x => signVal (f x)) T| - 1 / 2
  have hε : 0 < ε := sub_pos.mpr (lt_min hS hT)
  have hs := le_card_correct (ε := ε) (f := f) (S := S)
    (by unfold ε; rw [add_sub_cancel]; exact min_le_left _ _) i
  have ht := le_card_correct (ε := ε) (f := f) (S := T)
    (by unfold ε; rw [add_sub_cancel]; exact min_le_right _ _) i
  have hsum := card_filter_add_card_filter_not (s := univ)
    (fun y => selfCorrect f (Pi.single i 1) y = true)
  simp only [Bool.not_eq_true, card_univ] at hsum
  have hc : 0 < (2 : ℝ) ^ n := by positivity
  have he := congrArg Nat.cast (α := ℕ) (β := ℝ) hsum
  rw [Nat.cast_add] at he
  by_cases hi : i ∈ S <;> by_cases hj : i ∈ T <;>
    simp [hi, hj] at hs ht he ⊢ <;> linarith [mul_pos hε hc]

private theorem card_vote_ne_le (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (h : 1 / 2 + ε ≤ |fourierCoeff (fun x => signVal (f x)) S|) (r : ℕ) (i : Fin n) :
    (#{x : Fin (2 * r) → BitString n | vote f x i ≠ decide (i ∈ S)} : ℝ) ≤
      (1 - 4 * ε ^ 2) ^ r * (Fintype.card (BitString n) : ℝ) ^ (2 * r) := by
  have hc := card_filter_card_filter_le_of_err_lt_half _
    (sub_nonneg.mpr hε') (sub_lt_self _ hε) (le_card_correct h i) r
  rw [show 4 * (1 / 2 - ε) * (1 - (1 / 2 - ε)) = 1 - 4 * ε ^ 2 by ring] at hc
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hc
  intro x hx
  replace hx := (mem_filter.mp hx).2
  unfold vote at hx
  simp only [mem_filter, mem_univ, true_and]
  have ht := card_filter_add_card_filter_not (s := univ)
    (fun j => selfCorrect f (Pi.single i 1) (x j) = true)
  rw [card_univ, Fintype.card_fin] at ht
  cases hbit : decide (i ∈ S) <;> rw [hbit] at hx
  · simp only [Bool.not_eq_true] at ht
    exact Nat.le_of_not_gt fun he => hx (decide_eq_false (by omega))
  · exact le_of_not_gt fun he => hx (decide_eq_true he)

private theorem mul_pow_le_tenth (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (hr : 10 * (n : ℝ) ≤ r * (4 * ε ^ 2)) :
    n * (1 - 4 * ε ^ 2) ^ r ≤ (1 / 10 : ℝ) := by
  set a := 4 * ε ^ 2
  have ha : 0 ≤ a := by positivity
  have ha' : 0 ≤ 1 - a := by dsimp [a]; nlinarith
  rw [le_div_iff₀ (by norm_num), mul_comm _ (10 : ℝ), ← mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_right
    (hr.trans ((le_add_of_nonneg_left zero_le_one).trans
      (one_add_mul_le_pow (a := a) (by linarith) r))) (pow_nonneg ha' r)) ?_
  rw [← mul_pow]
  exact pow_le_one₀ (by positivity) (by nlinarith)

/-- **Finding a heavy parity** [O'Donnell, Exercise 3.44][ODonnell2014]. For any mask
whose absolute coefficient exceeds one half by at least `ε`, the oracle algorithm
outputs its characteristic string with probability at least `9/10`. Take `d` to be
the ceiling of `1/ε`. The program is independent of the mask and coefficient sign. -/
theorem heavyParity_failure_le (hε : 0 < ε)
    (h : 1 / 2 + ε ≤ |fourierCoeff (fun x => signVal (f x)) S|)
    {d : ℕ} (hd : 1 ≤ (d : ℝ) * ε) :
    ((ProbComp.eval ((heavyParity n d).run (labelOracle f))).toOuterMeasure
      {w | w ≠ List.ofFn fun i => decide (i ∈ S)}).toReal ≤ 1 / 10 := by
  classical
  have hε' : ε ≤ 1 / 2 := by linarith [h.trans (abs_fourierCoeff_signVal_le_one f S)]
  let r := 3 * n * d ^ 2
  have hr : 10 * (n : ℝ) ≤ r * (4 * ε ^ 2) := by
    have hsq : (1 : ℝ) ≤ ((d : ℝ) * ε) ^ 2 := one_le_pow₀ hd
    dsimp only [r]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ) n)]
  rw [heavyParity, eval_recoverMask, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_uniformOfFintype_toReal]
  let bad (i : Fin n) :=
    univ.filter fun x : Fin (2 * r) → BitString n => vote f x i ≠ decide (i ∈ S)
  rw [div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  refine le_trans (b := (#(univ.biUnion bad) : ℝ)) (Nat.cast_le.mpr (card_le_card ?_)) ?_
  · intro x hx
    refine mem_biUnion.mpr ?_
    by_contra! he
    exact (mem_filter.mp hx).2 (congrArg List.ofFn (funext fun i => by
      by_contra hi
      exact he i (mem_univ _) (mem_filter.mpr ⟨mem_univ _, hi⟩)))
  refine le_trans (Nat.cast_le.mpr (card_biUnion_le)) ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum fun i _ => card_vote_ne_le hε hε' h r i).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right (mul_pow_le_tenth hε hε' hr) (by positivity)

end Cslib.MachineLearning.UniformLearning
