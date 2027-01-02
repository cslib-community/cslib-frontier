/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.MatrixRank
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Defs

import CslibFrontier.Foundations.LinearAlgebra.Matrix.LowRankDeterminant
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer

/-!
# Modular comparison of rational tensors

A trace of a tensor computation produces an error small in norm together with an integral error
divisible by a large power of two. Neither controls the other. *Modular comparison*
[OpenAI2026ArithmeticTensorGeometry, Definition 5.1] allows both at once. `X` is modularly below
`Y` (`Cslib.PartyTensor.ModularLe`) if for every `ε > 0` and every positive integer `c`, all
sufficiently large `n` admit a restriction `P` of at most `2 ^ (ε n)` direct copies of `Y ^ n` with
`X ^ n = P + G + L`, where every entry of `G` lies in `2 ^ (c n) ℤ` and every entry of `L` is at
most `2 ^ (-c n)` in absolute value. The restriction maps have dyadic entries of height `O(n)`: a
dyadic number has height at most `h` (`Cslib.IsDyadicOfHeight`) if its denominator divides
`2 ^ h` and its absolute value is at most `2 ^ h`. One such restriction at a fixed power is a
`Cslib.PartyTensor.ModularApprox`.

The comparison is reflexive (`Cslib.PartyTensor.ModularLe.refl`), and it is monotone for the rank
of every bipartite flattening (`Cslib.PartyTensor.ModularLe.rank_toMatrix_push_le`), as in
[OpenAI2026ArithmeticTensorGeometry, Lemma 5.2, *Flattening ranks*]. Suppose the flattening ranks
are `r > s`. Choose a nonsingular `r × r` block of the flattening of `X`, scaled to integers. On
the `n`-th power this block is the `n`-th Kronecker power of the scaled block. A comparison writes
it as a matrix of rank at most `2 ^ (ε n) s ^ n` plus a small error plus a multiple of `2 ^ (c n)`,
which `Cslib.ForMathlib.Matrix.exists_rate_forall_eventually_not_kroneckerPow_approx` excludes for a
suitable rate `c` and small `ε`.

The paper states the definition on tensors over a set of at least two points. Here any finite set
is allowed, and the flattening statement assumes only that it is nonempty.

## Main definitions

* `Cslib.IsDyadicOfHeight`: dyadic rationals of bounded height.
* `Cslib.PartyTensor.LocalMap.IsDyadicOfHeight`: local maps with entries of bounded height.
* `Cslib.PartyTensor.ModularApprox`: an approximation of `X ^ n` from copies of `Y ^ n`.
* `Cslib.PartyTensor.ModularLe`: modular comparison.

## Main results

* `Cslib.PartyTensor.LocalMap.abs_eval_le`, `Cslib.PartyTensor.ModularApprox.abs_eval_le`:
  bounds on the entries of a restriction.
* `Cslib.PartyTensor.ModularApprox.rank_le`: the restriction has rank at most the number of
  copies times the `n`-th power of the rank of `Y` across every cut.
* `Cslib.PartyTensor.ModularLe.refl`: modular comparison is reflexive.
* `Cslib.PartyTensor.ModularLe.rank_toMatrix_push_le`: modular comparison is monotone for
  flattening rank.

## References

* [OpenAI2026ArithmeticTensorGeometry], Definition 5.1 and Lemma 5.2.
-/

public section

namespace Cslib

/-- A rational number has *dyadic height at most `h`* if its denominator divides `2 ^ h` and its
absolute value is at most `2 ^ h` [OpenAI2026ArithmeticTensorGeometry, §5.1]. -/
@[expose] def IsDyadicOfHeight (h : ℕ) (q : ℚ) : Prop :=
  (∃ z : ℤ, q * 2 ^ h = z) ∧ |q| ≤ 2 ^ h

namespace IsDyadicOfHeight

/-- Zero has every height. -/
theorem zero (h : ℕ) : IsDyadicOfHeight h 0 :=
  ⟨⟨0, by simp⟩, by simp⟩

/-- One has every height. -/
theorem one (h : ℕ) : IsDyadicOfHeight h 1 :=
  ⟨⟨2 ^ h, by simp⟩, by simpa using one_le_pow₀ (one_le_two : (1 : ℚ) ≤ 2)⟩

end IsDyadicOfHeight

namespace PartyTensor

open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Every entry of the local matrices of `f` has dyadic height at most `h`. -/
@[expose] def LocalMap.IsDyadicOfHeight {X Y : I → Type} (h : ℕ) (f : LocalMap ℚ X Y) : Prop :=
  ∀ p y x, Cslib.IsDyadicOfHeight h (f.matrix p y x)

omit [Fintype I] [DecidableEq I] in
/-- A relabelling has height `0`. -/
theorem LocalMap.IsDyadicOfHeight.select_one {X Y : I → Type} [∀ p, DecidableEq (X p)]
    (g : ∀ p, Y p → X p) :
    (LocalMap.select (fun _ _ => (1 : ℚ)) g).IsDyadicOfHeight 0 := fun p y x => by
  simp only [LocalMap.select, Matrix.of_apply]
  split_ifs
  exacts [Cslib.IsDyadicOfHeight.one 0, Cslib.IsDyadicOfHeight.zero 0]

/-- A *modular approximation* of `X ^ n` at accuracy rate `c` and height `h`: a restriction of
direct copies of `Y ^ n`, by local maps with dyadic entries of height at most `h`, that differs
from `X ^ n` at every entry by a multiple of `2 ^ (c n)` (the *high error*) plus at most
`2 ^ (-c n)` in absolute value (the *low error*) [OpenAI2026ArithmeticTensorGeometry,
Definition 5.1]. -/
structure ModularApprox (X Y : PartyTensor ℚ I) (n c h : ℕ) where
  /-- The number of direct copies of `Y ^ n`. -/
  copies : ℕ
  /-- The local maps of the restriction. -/
  map : LocalMap ℚ (unit ℚ I copies * Y ^ n).Index (X ^ n).Index
  /-- The local maps have dyadic entries of height at most `h`. -/
  isDyadicOfHeight : map.IsDyadicOfHeight h
  /-- The high error, divided by `2 ^ (c n)`. -/
  high : (∀ p, (X ^ n).Index p) → ℤ
  /-- The low error is at most `2 ^ (-c n)` in absolute value. -/
  abs_low_le : ∀ x, |(X ^ n).entry x - map.eval (unit ℚ I copies * Y ^ n).entry x -
    2 ^ (c * n) * high x| ≤ (2 ^ (c * n))⁻¹

/-- **Modular comparison** [OpenAI2026ArithmeticTensorGeometry, Definition 5.1]. `X` is
modularly below `Y` if for every `ε > 0` and every positive integer `c` there is a height
constant `H` such that all sufficiently large `n` admit a modular approximation of `X ^ n` at
accuracy rate `c` and height `H n` from at most `2 ^ (ε n)` copies of `Y ^ n`. -/
@[expose] def ModularLe (X Y : PartyTensor ℚ I) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ c : ℕ, 0 < c → ∃ H : ℕ, ∀ᶠ n in Filter.atTop,
    ∃ A : ModularApprox X Y n c (H * n), (A.copies : ℝ) ≤ 2 ^ (ε * n)

/-- The entries of a restriction are at most the number of input labels times the bounds on the
local matrices, one factor per party, and on the input. -/
theorem LocalMap.abs_eval_le {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    {X Y : I → Type} [∀ p, Fintype (X p)] (f : LocalMap K X Y) {a b : K} (ha0 : 0 ≤ a)
    (ha : ∀ p y x, |f.matrix p y x| ≤ a) {t : (∀ p, X p) → K} (ht : ∀ x, |t x| ≤ b)
    (y : ∀ p, Y p) : |f.eval t y| ≤ Fintype.card (∀ p, X p) * (a ^ Fintype.card I * b) := by
  calc |f.eval t y| ≤ ∑ x, |(∏ p, f.matrix p (y p) (x p)) * t x| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : ∀ p, X p, a ^ Fintype.card I * b := sum_le_sum fun x _ => by
        rw [abs_mul, abs_prod]
        exact mul_le_mul ((prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p _ => ha _ _ _).trans_eq
          (by rw [prod_const, card_univ])) (ht x) (abs_nonneg _) (pow_nonneg ha0 _)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- The labels of `m` copies of `Y ^ n`: `m ^ |I|` times the `n`-th power of the number of labels
of `Y`. -/
theorem card_index_unit_mul_pow {K : Type*} [CommSemiring K] (m n : ℕ) (Y : PartyTensor K I) :
    Fintype.card (∀ p, (unit K I m * Y ^ n).Index p) =
      m ^ Fintype.card I * Fintype.card (∀ p, Y.Index p) ^ n := by
  have hp (p : I) : Fintype.card ((unit K I m * Y ^ n).Index p) =
      m * Fintype.card (Y.Index p) ^ n := by
    change Fintype.card (Fin m × (Fin n → Y.Index p)) = _
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin]
  rw [Fintype.card_pi, Fintype.card_pi, prod_congr rfl fun p _ => hp p, prod_mul_distrib,
    prod_const, card_univ, prod_pow]

/-- The entries of a modular approximation are at most
`copies ^ |I| * N ^ n * (2 ^ h) ^ |I| * B ^ n` in absolute value, where `Y` has `N` entries, all at
most `B` in absolute value. -/
theorem ModularApprox.abs_eval_le {X Y : PartyTensor ℚ I} {n c h : ℕ}
    (A : ModularApprox X Y n c h) {B : ℚ} (hB : ∀ y, |Y.entry y| ≤ B)
    (x : ∀ p, (X ^ n).Index p) :
    |A.map.eval (unit ℚ I A.copies * Y ^ n).entry x| ≤
      A.copies ^ Fintype.card I * Fintype.card (∀ p, Y.Index p) ^ n *
        ((2 ^ h) ^ Fintype.card I * B ^ n) := by
  have hcard := card_index_unit_mul_pow (K := ℚ) A.copies n Y
  have := LocalMap.abs_eval_le A.map (a := 2 ^ h) (b := B ^ n)
    (t := (unit ℚ I A.copies * Y ^ n).entry) (by positivity)
    (fun p y x => (A.isDyadicOfHeight p y x).2) (fun z => ?_) x
  · rw [hcard] at this
    exact_mod_cast this
  rw [mul_entry, abs_mul]
  have hu : |(unit ℚ I A.copies).entry fun p => (z p).1| ≤ 1 := by
    simp only [unit]
    split_ifs <;> simp
  have hy : |(Y ^ n).entry fun p => (z p).2| ≤ B ^ n := by
    rw [show (Y ^ n).entry _ = ∏ k, Y.entry _ from prod_entry _ _, abs_prod]
    exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun k _ => hB _).trans_eq (by simp)
  simpa using mul_le_mul hu hy (abs_nonneg _) zero_le_one

/-- Across every cut, the restriction in a modular approximation of `X ^ n` from `Y ^ n` has
flattening rank at most the number of copies times the `n`-th power of the flattening rank of
`Y`. -/
theorem ModularApprox.rank_le [Nonempty I] {X Y : PartyTensor ℚ I} {n c h : ℕ}
    (A : ModularApprox X Y n c h) (cut : I → Fin 2) :
    ((push cut ((X ^ n).withEntry (A.map.eval (unit ℚ I A.copies * Y ^ n).entry))).toMatrix.rank :
      ℝ) ≤ A.copies * (push cut Y).toMatrix.rank ^ n := by
  set F := (SpectralPoint.matrixRank ℚ).pull cut
  have hF (t : PartyTensor ℚ I) : F t = (push cut t).toMatrix.rank := by
    rw [SpectralPoint.pull_apply, SpectralPoint.matrixRank_apply]
  rw [← hF, ← hF]
  calc F ((X ^ n).withEntry (A.map.eval (unit ℚ I A.copies * Y ^ n).entry))
      ≤ F (unit ℚ I A.copies * Y ^ n) := F.toUpperFunctional.monotone ⟨A.map, rfl⟩
    _ = F (unit ℚ I A.copies) * F Y ^ n := by rw [F.map_mul, F.map_pow]
    _ ≤ A.copies * F Y ^ n := by
        gcongr
        · exact pow_nonneg (F.nonneg Y) n
        · exact F.toUpperFunctional.le_of_le_unit le_rfl

/-- **Reflexivity**: one copy of `X ^ n` and the identity maps approximate `X ^ n` exactly. -/
theorem ModularLe.refl (X : PartyTensor ℚ I) : ModularLe X X := fun ε hε _ _ =>
  ⟨0, Filter.Eventually.of_forall fun n =>
    ⟨⟨1, .select (fun _ _ => 1) (fun _ x => ((0 : Fin 1), x)),
      (zero_mul n).symm ▸ LocalMap.IsDyadicOfHeight.select_one _, fun _ => 0,
      fun x => by simp [LocalMap.eval_select, mul_entry, unit_entry]⟩,
    by simpa using Real.one_le_rpow one_le_two (by positivity)⟩⟩

/-- **Modular comparison is monotone for flattening rank** [OpenAI2026ArithmeticTensorGeometry,
Lemma 5.2, *Flattening ranks*]. If `X` is modularly below `Y`, then across every cut the
flattening rank of `X` is at most that of `Y`. -/
theorem ModularLe.rank_toMatrix_push_le [Nonempty I] {X Y : PartyTensor ℚ I} (h : ModularLe X Y)
    (cut : I → Fin 2) : (push cut X).toMatrix.rank ≤ (push cut Y).toMatrix.rank := by
  by_contra hlt
  push Not at hlt
  set r := (push cut X).toMatrix.rank
  set s := (push cut Y).toMatrix.rank
  obtain ⟨ρ, κ, -, -, hdetA⟩ := Matrix.exists_submatrix_det_ne_zero (push cut X).toMatrix
  -- A positive common denominator `d` of the entries of `X`.
  obtain ⟨⟨e, he⟩, he'⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) (S := ℚ) X.entry
  set d := e.natAbs
  have hd : 0 < d := Int.natAbs_pos.2 (mem_nonZeroDivisors_iff_ne_zero.1 he)
  have hdX (x : ∀ p, X.Index p) : ∃ z : ℤ, (d : ℚ) * X.entry x = z := by
    obtain ⟨z, hz⟩ := he' x
    refine ⟨e.sign * z, ?_⟩
    rw [Int.cast_mul, show ((z : ℤ) : ℚ) = e • X.entry x from hz, zsmul_eq_mul, ← mul_assoc,
      ← Int.cast_mul, Int.sign_mul_self]
    rfl
  choose Z hZ using hdX
  -- The nonsingular block of the flattening of `X`, scaled to integers.
  set A : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun a b => Z (cutEquiv cut X (ρ a, κ b))
  have hA : A.det ≠ 0 := by
    have hmap : (Int.castRingHom ℚ).mapMatrix A =
        (d : ℚ) • (push cut X).toMatrix.submatrix ρ κ := by
      ext a b
      simp [A, ← hZ, toMatrix_push_apply]
    intro h0
    have := congrArg Matrix.det hmap
    rw [← RingHom.map_det, h0, map_zero, Matrix.det_smul] at this
    exact hdetA ((mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ (by exact_mod_cast hd.ne')))
  -- The rate `c` and the copy exponent `logb 2 β` excluded by the Kronecker power theorem.
  set β : ℚ := r / (s + 1 / 2)
  have hr : (s : ℚ) + 1 ≤ r := by exact_mod_cast hlt
  have hβ1 : 1 < β := (one_lt_div (by positivity)).2 (by linarith)
  have hβ : β * s < r := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨c, hc, hrate⟩ :=
    ForMathlib.Matrix.exists_rate_forall_eventually_not_kroneckerPow_approx hA (by positivity) hβ d
  obtain ⟨H, hH⟩ := h (Real.logb 2 β) (Real.logb_pos one_lt_two (by exact_mod_cast hβ1)) c hc
  set B : ℚ := ∑ y, |Y.entry y|
  have hB (y) : |Y.entry y| ≤ B := single_le_sum (fun y _ => abs_nonneg (Y.entry y)) (mem_univ y)
  obtain ⟨n, ⟨M, hM⟩, hfalse⟩ := (hH.and (hrate (d * (β ^ Fintype.card I *
    Fintype.card (∀ p, Y.Index p) * ((2 ^ H) ^ Fintype.card I * B))))).exists
  have hcopies : (M.copies : ℚ) ≤ β ^ n := by
    have : (2 : ℝ) ^ (Real.logb 2 β * n) = (β : ℝ) ^ n := by
      rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb two_pos (by norm_num) (by positivity), Real.rpow_natCast]
    exact_mod_cast hM.trans this.le
  -- The block of the `n`-th power: the evaluation, the low error and the high error.
  set S := unit ℚ I M.copies * Y ^ n
  set T := (X ^ n).withEntry (M.map.eval S.entry)
  let row (i : Fin n → Fin r) : (push cut T).Index 0 := fun q k => ρ (i k) q
  let col (j : Fin n → Fin r) : (push cut T).Index 1 := fun q k => κ (j k) q
  have hblock (i j) :
      cutEquiv cut T (row i, col j) = fun p k => cutEquiv cut X (ρ (i k), κ (j k)) p :=
    cutEquiv_pow cut X n (ρ ∘ i) (κ ∘ j)
  refine hfalse ((d : ℚ) ^ n • (push cut T).toMatrix.submatrix row col)
    (fun i j => (d : ℚ) ^ n * ((X ^ n).entry (cutEquiv cut T (row i, col j)) -
      M.map.eval S.entry (cutEquiv cut T (row i, col j)) -
        2 ^ (c * n) * M.high (cutEquiv cut T (row i, col j))))
    (fun i j => (d : ℤ) ^ n * M.high (cutEquiv cut T (row i, col j))) (fun i j => ?_) ?_
    (fun i j => ?_) (fun i j => ?_)
  · have hX : (X ^ n).entry (cutEquiv cut T (row i, col j)) =
        ∏ k, X.entry (cutEquiv cut X (ρ (i k), κ (j k))) := by
      rw [hblock]
      rfl
    simp only [Matrix.kroneckerPow_apply, Matrix.smul_apply, Matrix.submatrix_apply,
      toMatrix_push_apply, T, withEntry_entry, smul_eq_mul, A, Matrix.of_apply, Int.cast_prod,
      ← hZ, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, hX]
    push_cast
    ring
  · have h3 : ((push cut T).toMatrix.rank : ℝ) ≤ M.copies * s ^ n := M.rank_le cut
    have h4 : ((d : ℚ) ^ n • (push cut T).toMatrix.submatrix row col).rank ≤ M.copies * s ^ n :=
      ((Matrix.rank_smul_le _ _).trans (Matrix.rank_submatrix_le_of_finite_width _ _ _)).trans
        (by exact_mod_cast h3)
    calc (((d : ℚ) ^ n • (push cut T).toMatrix.submatrix row col).rank : ℚ)
        ≤ M.copies * s ^ n := by exact_mod_cast h4
      _ ≤ β ^ n * s ^ n := by gcongr
  · calc |((d : ℚ) ^ n • (push cut T).toMatrix.submatrix row col) i j|
        = d ^ n * |M.map.eval S.entry (cutEquiv cut T (row i, col j))| := by
          rw [Matrix.smul_apply, Matrix.submatrix_apply, toMatrix_push_apply, smul_eq_mul, abs_mul,
            abs_pow, Nat.abs_cast]
          rfl
      _ ≤ d ^ n * ((β ^ n) ^ Fintype.card I * Fintype.card (∀ p, Y.Index p) ^ n *
          ((2 ^ (H * n)) ^ Fintype.card I * B ^ n)) := by
          gcongr
          exact (M.abs_eval_le hB _).trans (mul_le_mul_of_nonneg_right (by gcongr)
            (mul_nonneg (by positivity) (pow_nonneg (sum_nonneg fun _ _ => abs_nonneg _) n)))
      _ = _ := by ring
  · rw [abs_mul, abs_pow, Nat.abs_cast, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (M.abs_low_le _) (by positivity)

/-- A boundary check: a diagonal with two labels is not modularly below one with a single label,
since their flattening ranks across the two parties are `2` and `1`. -/
example : ¬ ModularLe (unit ℚ (Fin 2) 2) (unit ℚ (Fin 2) 1) := fun h => by
  have e (m : ℕ) : (push id (unit ℚ (Fin 2) m)).toMatrix.rank = m := by
    have := SpectralPoint.matrixRank_unit (K := ℚ) m
    rw [← SpectralPoint.pull_id (SpectralPoint.matrixRank ℚ), SpectralPoint.pull_apply,
      SpectralPoint.matrixRank_apply] at this
    exact_mod_cast this
  have := h.rank_toMatrix_push_le id
  rw [e, e] at this
  omega

end PartyTensor

end Cslib
