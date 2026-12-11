/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.PRG.WeightedRichardson.Basic
public import CslibFrontier.Crypto.Primitives.PRG.WeightedRichardson.CayleyTower
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Richardson–INW weighted pseudorandom generator construction

Given a base weighted PRG `base : WeightedPRG (BitString s₀) Bool L` and a `d`-level
Boolean-cube Cayley expander tower `T : CayleyTower (s₀ + 2) m d` with `k ≤ 2 ^ d`, this module
constructs the expander-derandomized Richardson weighted pseudorandom generator
`WeightedPRG.richardsonINW hk base T` on seed space
`CutConfig L k × BitString (s₀ + 2 + 2 * m * d)`.

For each cutpoint configuration `cfg = ⟨j, f⟩` partitioning `[0, L)` into `j + 1 ≤ k` contiguous
intervals, the Cayley tower generates `2 ^ d` block seeds in `BitString (s₀ + 2)`. Each block seed
unpacks into a base seed, a fresh single-step coin bit, and a sign bit; interval `0` realizes the
preconditioner block `B_{0, f₀}`, while each subsequent interval `r > 0` realizes the exact
signed right-residual block `M_{a} * B_{a + 1, b} - B_{a, b}` in expectation. Combining the
layered Richardson contraction (`Matrix.sum_abs_intervalProd_sub_richardson_le`), the cutpoint-tuple
expansion (`Matrix.richardsonRight_layered_zero_last_eq_sum`), and the recursive signed
matrix-product INW bound (`sum_abs_cayleyTowerProd_sub_le`) yields exact row-`ℓ₁` error and
`L₁`-weight bounds.

## Main definitions

* `Cslib.Crypto.PRG.WeightedPRG.richardsonINW`: expander-derandomized Richardson error-reduction
  weighted PRG combining a base `WeightedPRG` with a `CayleyTower` and cutpoint configurations.

## Main results

* `Cslib.Crypto.PRG.WeightedPRG.sum_abs_intervalMatrix_richardsonINW_sub_le`: exact combined
  Richardson-truncation and Cayley-tower INW-mixing row-`ℓ₁` error bound on `[0, L)`.
* `Cslib.Crypto.PRG.WeightedPRG.l1Weight_richardsonINW_le`: explicit `L₁`-weight bound
  `card (CutConfig L k) * 2 ^ (k - 1) * Winf ^ k`.

## Implementation notes

`cutEndpointTo b f` generalizes the `j + 2` endpoints of a `CutTuple b.val j` to an arbitrary
upper layer `b : Fin (L + 1)`, so both the coordinate-to-interval map (`cutIntervalIdx_eq_of_mem`)
and the inductive identification of expected slot products with `Matrix.cutBlockProd`
(`expect_richardsonSlotMatrix_eq_cutBlockProd`) share the same endpoint reduction lemmas. All
internal block, slot, and cutpoint definitions remain `private`, exposing only
`WeightedPRG.richardsonINW` and its error and `L₁`-weight theorems.

## References

* [E. Chattopadhyay and J.-J. Liao, *Optimal Error Pseudodistributions for Read-Once Branching
  Programs*][ChattopadhyayLiao2020]
* [G. Cohen, D. Doron, O. Renard, O. Sberlo, A. Ta-Shma, *Error Reduction for Weighted PRGs
  Against Read Once Branching Programs*][CohenDoronRenardSberloTaShma2021]
* [W. M. Hoza, *Better Pseudodistributions and Derandomization for Space-Bounded
  Computation*][Hoza2021]
* [E. Pyne and S. Vadhan, *Pseudodistributions That Beat All Pseudorandom
  Generators*][PyneVadhan2021]
-/

public section

namespace Cslib.Crypto.PRG

open Cslib Cslib.BitString Cslib.BranchingPrograms Cslib.RotationMap Finset Matrix
open scoped BigOperators

/-! ### Block seed unpacking and cutpoint intervals -/

/-- Unpack a single-interval block seed `z : BitString (s₀ + 2)` into
`(baseSeed : BitString s₀, coin : Bool, sign : Bool)`. -/
private def blockSeedEquiv (s₀ : ℕ) : BitString (s₀ + 2) ≃ BitString s₀ × Bool × Bool :=
  (bitSplitEquiv s₀ 2).trans
    (Equiv.prodCongr (Equiv.refl _)
      { toFun := fun b => (b 0, b 1)
        invFun := fun p i => if i = 0 then p.fst else p.snd
        left_inv := fun b => funext fun i => by fin_cases i <;> rfl
        right_inv := fun p => by
          have h10 : (1 : Fin 2) ≠ 0 := by decide
          simp only [↓reduceIte, ite_eq_right h10] })

section CutEndpoints

variable {L j : ℕ}

/-- Endpoints of the `j + 1` contiguous intervals partitioning `[0, b)` defined by
`f : CutTuple b.val j`: index `0` is `0`, index `r` (`1 ≤ r ≤ j`) is `f (r - 1)`, and index
`j + 1` is `b`. -/
private def cutEndpointTo (b : Fin (L + 1)) (f : CutTuple b.val j) (r : Fin (j + 2)) :
    Fin (L + 1) :=
  if h0 : r.val = 0 then 0
  else if hj : r.val ≤ j then
    ⟨(f.val ⟨r.val - 1, by omega⟩).val, (f.val ⟨r.val - 1, by omega⟩).isLt.trans b.isLt⟩
  else b

/-- Endpoints of the `j + 1` contiguous intervals partitioning `[0, L)` defined by
`f : CutTuple L j`. -/
private abbrev cutEndpoint (f : CutTuple L j) (r : Fin (j + 2)) : Fin (L + 1) :=
  cutEndpointTo (Fin.last L) f r

private theorem cutEndpointTo_zero (b : Fin (L + 1)) (f : CutTuple b.val j) :
    cutEndpointTo b f 0 = 0 := by
  simp only [cutEndpointTo, Fin.val_zero, ↓reduceDIte]

private theorem cutEndpointTo_last (b : Fin (L + 1)) (f : CutTuple b.val j) :
    cutEndpointTo b f (Fin.last (j + 1)) = b := by
  simp only [cutEndpointTo, Fin.val_last]
  rw [dite_eq_right (by omega), dite_eq_right (by omega)]

private theorem cutEndpointTo_of_pos_le (b : Fin (L + 1)) (f : CutTuple b.val j)
    {r : Fin (j + 2)} (h0 : r.val ≠ 0) (hj : r.val ≤ j) :
    cutEndpointTo b f r =
      ⟨(f.val ⟨r.val - 1, by omega⟩).val, (f.val ⟨r.val - 1, by omega⟩).isLt.trans b.isLt⟩ := by
  unfold cutEndpointTo
  rw [dite_eq_right h0, dite_eq_left hj]

private theorem cutEndpointTo_castSucc_eq_cutInit (b : Fin (L + 1)) (f : CutTuple b.val (j + 1))
    (r : Fin (j + 2)) :
    cutEndpointTo b f r.castSucc =
      cutEndpointTo ⟨(f.val (Fin.last j)).val, (f.val (Fin.last j)).isLt.trans b.isLt⟩
        (cutInit f) r := by
  by_cases h0 : r.val = 0
  · simp only [cutEndpointTo, Fin.val_castSucc, h0, ↓reduceDIte]
  · simp only [cutEndpointTo, Fin.val_castSucc, dite_eq_right h0]
    by_cases hj : r.val ≤ j
    · rw [dite_eq_left (by omega : r.val ≤ j + 1), dite_eq_left hj]
      ext
      rfl
    · have heq : r.val = j + 1 := by
        have hr := r.isLt
        omega
      rw [dite_eq_left (by omega : r.val ≤ j + 1), dite_eq_right hj]
      ext
      simp only [heq, Nat.add_sub_cancel]
      rfl

private theorem cutEndpoint_zero (f : CutTuple L j) : cutEndpoint f 0 = 0 :=
  cutEndpointTo_zero (Fin.last L) f

private theorem cutEndpoint_last (f : CutTuple L j) :
    cutEndpoint f (Fin.last (j + 1)) = Fin.last L :=
  cutEndpointTo_last (Fin.last L) f

private theorem cutEndpoint_of_pos_le (f : CutTuple L j) {r : Fin (j + 2)}
    (h0 : r.val ≠ 0) (hj : r.val ≤ j) :
    cutEndpoint f r =
      ⟨(f.val ⟨r.val - 1, by omega⟩).val,
        (f.val ⟨r.val - 1, by omega⟩).isLt.trans (Nat.lt_succ_self L)⟩ :=
  cutEndpointTo_of_pos_le (Fin.last L) f h0 hj

private theorem cutEndpoint_succ_le_succ (f : CutTuple L j) (r : Fin (j + 1)) :
    (cutEndpoint f r.castSucc).val ≤ (cutEndpoint f r.succ).val := by
  unfold cutEndpoint cutEndpointTo
  simp only [Fin.val_castSucc, Fin.val_succ]
  by_cases h0 : r.val = 0
  · simp only [h0, ↓reduceDIte, Fin.val_zero, Nat.zero_le]
  · have hle : r.val ≤ j := Nat.lt_succ_iff.mp r.isLt
    rw [dite_eq_right h0, dite_eq_right (Nat.succ_ne_zero r.val), dite_eq_left hle]
    by_cases hlt : r.val + 1 ≤ j
    · rw [dite_eq_left hlt]
      have hidx : (⟨r.val - 1, by omega⟩ : Fin j) < ⟨r.val, by omega⟩ :=
        Fin.mk_lt_mk.mpr (by omega)
      exact (f.property hidx).le
    · rw [dite_eq_right hlt]
      exact (f.val ⟨r.val - 1, by omega⟩).isLt.le

/-- Unique interval index `r ∈ Fin (j + 1)` containing coordinate `i : Fin L`: the count of
cutpoints `f q ≤ i`. -/
private def cutIntervalIdx (f : CutTuple L j) (i : Fin L) : Fin (j + 1) :=
  ⟨#(Finset.univ.filter fun q : Fin j => f.val q ≤ i),
    Nat.lt_succ_of_le
      ((Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin]))⟩

private theorem cutIntervalIdx_eq_of_mem (f : CutTuple L j) (r : Fin (j + 1)) (i : Fin L)
    (hlo : (cutEndpoint f r.castSucc).val ≤ i.val) (hhi : i.val < (cutEndpoint f r.succ).val) :
    cutIntervalIdx f i = r := by
  apply Fin.ext
  change #(Finset.univ.filter fun q : Fin j => f.val q ≤ i) = r.val
  -- Step 1: Identify `{q | f q ≤ i}` with `{q | q < r}` via monotonicity of `f`.
  have hset : Finset.univ.filter (fun q : Fin j => f.val q ≤ i) =
      Finset.univ.filter (fun q : Fin j => q.val < r.val) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hqi
      by_contra hge
      have hge' : r.val ≤ q.val := not_lt.mp hge
      have hrj : r.val < j := lt_of_le_of_lt hge' q.isLt
      have hstep := cutEndpoint_of_pos_le f
        (r := r.succ) (by simp [Fin.val_succ]) (Nat.succ_le_of_lt hrj)
      have hhi' : i.val < (f.val ⟨r.val, hrj⟩).val := by
        rw [hstep] at hhi
        simpa only [Fin.val_succ, Nat.add_sub_cancel] using hhi
      have hle : (f.val ⟨r.val, hrj⟩).val ≤ (f.val q).val := by
        rcases Nat.eq_or_lt_of_le hge' with heq | hlt
        · exact (congrArg (fun x => (f.val x).val) (Fin.ext heq)).le
        · have hlt' : (⟨r.val, hrj⟩ : Fin j) < q := hlt
          exact (f.property hlt').le
      have hqi' : (f.val q).val ≤ i.val := hqi
      omega
    · intro hqr
      have hrpos : r.val ≠ 0 := by omega
      have hstep := cutEndpoint_of_pos_le f
        (r := r.castSucc) (by simpa only [Fin.val_castSucc] using hrpos)
        (by simpa only [Fin.val_castSucc] using Nat.lt_succ_iff.mp r.isLt)
      have hlo' : (f.val ⟨r.val - 1, by omega⟩).val ≤ i.val := by
        rw [hstep] at hlo
        exact hlo
      have hle : (f.val q).val ≤ (f.val ⟨r.val - 1, by omega⟩).val := by
        rcases Nat.eq_or_lt_of_le (Nat.le_sub_one_of_lt hqr) with heq | hlt
        · exact (congrArg (fun x => (f.val x).val) (Fin.ext heq)).le
        · have hlt' : q < (⟨r.val - 1, by omega⟩ : Fin j) := hlt
          exact (f.property hlt').le
      exact le_trans hle hlo'
  -- Step 2: Count `{q : Fin j | q.val < r.val}` by bijection with `Fin r.val`.
  rw [hset]
  have hrj : r.val ≤ j := Nat.lt_succ_iff.mp r.isLt
  refine (Finset.card_bij (s := Finset.univ.filter fun q : Fin j => q.val < r.val)
    (t := (Finset.univ : Finset (Fin r.val)))
    (fun q hq => ⟨q.val, (Finset.mem_filter.mp hq).2⟩)
    (fun _ _ => mem_univ _)
    (fun _ _ _ _ h => Fin.ext (congrArg (fun x : Fin r.val => x.val) h))
    (fun i _ => ⟨⟨i.val, i.isLt.trans_le hrj⟩,
      Finset.mem_filter.mpr ⟨mem_univ _, i.isLt⟩, Fin.ext rfl⟩)).trans ?_
  rw [Finset.card_univ, Fintype.card_fin]

end CutEndpoints

/-! ### Single-interval Richardson blocks and their expectations -/

section BlockMatrices

variable {s₀ L : ℕ}

/-- Single-interval bit output of the Richardson block generator on `[a, b)` for block seed `z`.
At `isResidual = false`, outputs `base.gen y`. At `isResidual = true` (so `a < b`), if
`sign = true` outputs `coin` at position `a` and `base.gen y` on `(a, b)`; if `sign = false`,
outputs `base.gen y` on `[a, b)`. -/
private def richardsonBlockWord (base : WeightedPRG (BitString s₀) Bool L)
    (isResidual : Bool) (a : ℕ) (z : BitString (s₀ + 2)) : Fin L → Bool :=
  let (baseSeed, coin, sign) := blockSeedEquiv s₀ z
  if isResidual then
    if sign then
      fun i => if i.val = a then coin else base.gen baseSeed i
    else
      base.gen baseSeed
  else
    base.gen baseSeed

/-- Single-interval signed weight factor of the Richardson block generator on `[a, b)`. -/
private def richardsonBlockWeight (base : WeightedPRG (BitString s₀) Bool L)
    (isResidual : Bool) (a b : ℕ) (z : BitString (s₀ + 2)) : ℝ :=
  let (baseSeed, _, sign) := blockSeedEquiv s₀ z
  if isResidual then
    if sign then
      if a + 1 = b then 2 else 2 * base.weight baseSeed
    else
      -2 * base.weight baseSeed
  else
    if a = b then 1 else base.weight baseSeed

/-- Single-interval random transition matrix on `[a, b)` driven by block seed `z`. -/
private noncomputable def richardsonBlockMatrix {S : Type*} [DecidableEq S]
    (base : WeightedPRG (BitString s₀) Bool L) (P : ReadOnceProgram L S Bool)
    (isResidual : Bool) (a b : ℕ) (z : BitString (s₀ + 2)) : Matrix S S ℝ :=
  fun s t =>
    richardsonBlockWeight base isResidual a b z *
      if runInterval P a b s (richardsonBlockWord base isResidual a z) = t then 1 else 0

/-- Preconditioner `(a, b)` block `blockUpperBlock (base.intervalMatrix P) a b`. -/
private noncomputable def baseBlock {S : Type*} [DecidableEq S]
    (base : WeightedPRG (BitString s₀) Bool L) (P : ReadOnceProgram L S Bool)
    (a b : Fin (L + 1)) : Matrix S S ℝ :=
  blockUpperBlock (L := L) (fun x y => base.intervalMatrix P x.val y.val) a b

private theorem baseBlock_self {S : Type*} [DecidableEq S]
    (base : WeightedPRG (BitString s₀) Bool L) (P : ReadOnceProgram L S Bool)
    (a : Fin (L + 1)) :
    baseBlock base P a a = 1 := by
  simp only [baseBlock, blockUpperBlock, ↓reduceIte]

private theorem baseBlock_of_lt {S : Type*} [DecidableEq S]
    (base : WeightedPRG (BitString s₀) Bool L) (P : ReadOnceProgram L S Bool)
    {a b : Fin (L + 1)} (hab : a < b) :
    baseBlock base P a b = base.intervalMatrix P a.val b.val := by
  simp only [baseBlock, blockUpperBlock, ite_eq_right (Fin.ne_of_lt hab), ite_eq_left hab]

/-- Right-residual `(a, b)` block `M_a * B_{a + 1, b} - B_{a, b}` for `a < b`, and `0`
otherwise. -/
private noncomputable def residualBlock {S : Type*} [Fintype S] [DecidableEq S]
    (base : WeightedPRG (BitString s₀) Bool L) (P : ReadOnceProgram L S Bool)
    (a b : Fin (L + 1)) : Matrix S S ℝ :=
  if h : a.val < b.val then
    stepMatrix P ⟨a.val, lt_of_lt_of_le h (Nat.lt_succ_iff.mp b.isLt)⟩ *
        baseBlock base P ⟨a.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt h) b.isLt⟩ b -
      baseBlock base P a b
  else 0

/-- Magnitude bound on a single-interval Richardson block weight. -/
private theorem abs_richardsonBlockWeight_le (base : WeightedPRG (BitString s₀) Bool L)
    {Winf : ℝ} (hWinf1 : 1 ≤ Winf) (hbaseW : ∀ y, |base.weight y| ≤ Winf)
    (isResidual : Bool) (a b : ℕ) (z : BitString (s₀ + 2)) :
    |richardsonBlockWeight base isResidual a b z| ≤ if isResidual then 2 * Winf else Winf := by
  simp only [richardsonBlockWeight]
  cases isResidual
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs
    · simpa only [abs_one] using hWinf1
    · exact hbaseW _
  · simp only [↓reduceIte]
    split_ifs
    · rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith [hbaseW (blockSeedEquiv s₀ z).fst]
    · rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith [hbaseW (blockSeedEquiv s₀ z).fst]

/-- Row-`ℓ₁` norm of a single-interval random transition matrix is bounded by the magnitude of
its scalar weight. -/
private theorem sum_abs_richardsonBlockMatrix_le {S : Type*} [Fintype S] [DecidableEq S]
    (base : WeightedPRG (BitString s₀) Bool L) (P : ReadOnceProgram L S Bool)
    (isResidual : Bool) (a b : ℕ) (z : BitString (s₀ + 2)) (s : S) :
    ∑ t, |richardsonBlockMatrix base P isResidual a b z s t| ≤
      |richardsonBlockWeight base isResidual a b z| := by
  simp only [richardsonBlockMatrix, mul_ite, mul_one, mul_zero, apply_ite abs, abs_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, le_refl]

/-- Expectation of the interval-`0` block matrix (`isResidual = false`) equals `baseBlock`. -/
private theorem expect_richardsonBlockMatrix_base {S : Type*} [DecidableEq S]
    (base : WeightedPRG (BitString s₀) Bool L) (P : ReadOnceProgram L S Bool)
    {a b : Fin (L + 1)} (hab : a.val ≤ b.val) (s t : S) :
    𝔼 z : BitString (s₀ + 2), richardsonBlockMatrix base P false a.val b.val z s t =
      baseBlock base P a b s t := by
  rw [Fintype.expect_equiv (blockSeedEquiv s₀)
    (fun z => richardsonBlockMatrix base P false a.val b.val z s t)
    (fun u => (if a.val = b.val then (1 : ℝ) else base.weight u.fst) *
      if runInterval P a.val b.val s (base.gen u.fst) = t then 1 else 0)
    (fun z => by
      dsimp only [richardsonBlockMatrix, richardsonBlockWeight, richardsonBlockWord]
      simp only [Bool.false_eq_true, ↓reduceIte]),
    Fintype.expect_prod_type]
  dsimp only
  refine (Finset.expect_congr rfl fun _ _ => Fintype.expect_const _).trans ?_
  rcases Nat.eq_or_lt_of_le hab with heq | hlt
  · obtain rfl : a = b := Fin.ext heq
    rw [baseBlock_self]
    simp only [↓reduceIte, one_mul, runInterval_self, Fintype.expect_const]
    rfl
  · rw [baseBlock_of_lt base P (Fin.lt_def.mpr hlt)]
    simp only [ite_eq_right (ne_of_lt hlt)]
    rfl

/-- Positive-sign branch of `expect_richardsonBlockMatrix_residual`: replacing coordinate `a` with
a fresh uniform coin bit produces `stepMatrix P a * baseBlock base P (a + 1) b`. -/
private theorem expect_richardsonBlockMatrix_residual_pos {S : Type*} [Fintype S] [DecidableEq S]
    (base : WeightedPRG (BitString s₀) Bool L) (P : ReadOnceProgram L S Bool)
    {a b : Fin (L + 1)} (hab : a.val < b.val) (s t : S) :
    (𝔼 y : BitString s₀, 𝔼 c : Bool,
      (if a.val + 1 = b.val then (1 : ℝ) else base.weight y) *
        if runInterval P a.val b.val s
          (fun i => if i.val = a.val then c else base.gen y i) = t then 1 else 0) =
      (stepMatrix P ⟨a.val, lt_of_lt_of_le hab (Nat.lt_succ_iff.mp b.isLt)⟩ *
        baseBlock base P ⟨a.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hab) b.isLt⟩ b) s t := by
  have haL : a.val < L := lt_of_lt_of_le hab (Nat.lt_succ_iff.mp b.isLt)
  have hbL : b.val ≤ L := Nat.lt_succ_iff.mp b.isLt
  let a1 : Fin (L + 1) := ⟨a.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hab) b.isLt⟩
  have hrun (y : BitString s₀) (c : Bool) :
      runInterval P a.val b.val s (fun i => if i.val = a.val then c else base.gen y i) =
        runInterval P (a.val + 1) b.val (P.step ⟨a.val, haL⟩ s c) (base.gen y) := by
    rw [← runInterval_comp P (Nat.le_succ a.val) hab hbL s,
      runInterval_succ_right P le_rfl haL s, runInterval_self]
    simp only [↓reduceIte]
    exact runInterval_congr P _ fun i hi _ => by
      rw [ite_eq_right (by omega : i.val ≠ a.val)]
  simp_rw [hrun]
  rw [Finset.expect_comm]
  by_cases heq : a.val + 1 = b.val
  · have hblk1 : baseBlock base P a1 b = 1 := by
      rw [show a1 = b from Fin.ext heq, baseBlock_self]
    rw [show baseBlock base P ⟨a.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hab) b.isLt⟩ b = 1 from
      hblk1, mul_one]
    simp_rw [ite_eq_left heq, one_mul, heq, runInterval_self, Fintype.expect_const]
    rfl
  · have ha1_lt : a1 < b := Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hab) heq
    rw [show baseBlock base P ⟨a.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hab) b.isLt⟩ b =
      base.intervalMatrix P (a.val + 1) b.val from baseBlock_of_lt base P ha1_lt, Matrix.mul_apply]
    simp only [ite_eq_right heq]
    have hstep (c : Bool) :
        (𝔼 y : BitString s₀, base.weight y *
          if runInterval P (a.val + 1) b.val (P.step ⟨a.val, haL⟩ s c) (base.gen y) = t
          then 1 else 0) =
        ∑ u : S, (if P.step ⟨a.val, haL⟩ s c = u then (1 : ℝ) else 0) *
          base.intervalMatrix P (a.val + 1) b.val u t := by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rfl
    simp_rw [hstep]
    rw [Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [← Finset.expect_mul]
    rfl

/-- Expectation of a residual block matrix (`isResidual = true`, `a < b`) equals the exact
right-residual block `residualBlock base P a b`. -/
private theorem expect_richardsonBlockMatrix_residual {S : Type*} [Fintype S] [DecidableEq S]
    (base : WeightedPRG (BitString s₀) Bool L) (P : ReadOnceProgram L S Bool)
    {a b : Fin (L + 1)} (hab : a.val < b.val) (s t : S) :
    𝔼 z : BitString (s₀ + 2), richardsonBlockMatrix base P true a.val b.val z s t =
      residualBlock base P a b s t := by
  let posVal (y : BitString s₀) (c : Bool) : ℝ :=
    (if a.val + 1 = b.val then (1 : ℝ) else base.weight y) *
      if runInterval P a.val b.val s
        (fun i => if i.val = a.val then c else base.gen y i) = t then 1 else 0
  let negVal (y : BitString s₀) : ℝ :=
    base.weight y * if runInterval P a.val b.val s (base.gen y) = t then 1 else 0
  -- Step 1: Unpack the block seed into `(y, c, σ)` and average out the sign bit `σ`.
  rw [Fintype.expect_equiv (blockSeedEquiv s₀)
    (fun z => richardsonBlockMatrix base P true a.val b.val z s t)
    (fun (y, c, σ) => if σ then 2 * posVal y c else -(2 * negVal y))
    (fun z => by
      simp only [richardsonBlockMatrix, richardsonBlockWeight, richardsonBlockWord, posVal, negVal,
        ↓reduceIte]
      split_ifs <;> ring),
    Fintype.expect_prod_type]
  simp_rw [Fintype.expect_prod_type]
  have havg (y : BitString s₀) (c : Bool) :
      (𝔼 σ : Bool, if σ then 2 * posVal y c else -(2 * negVal y)) = posVal y c - negVal y := by
    rw [Fintype.expect_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    ring
  simp_rw [havg, Finset.expect_sub_distrib, Fintype.expect_const]
  -- Step 2: Identify the positive and negative branches with `M_a * B_{a + 1, b}` and `B_{a, b}`.
  have hneg_blk : (𝔼 y : BitString s₀, negVal y) = baseBlock base P a b s t := by
    rw [baseBlock_of_lt base P (Fin.lt_def.mpr hab)]
    rfl
  rw [expect_richardsonBlockMatrix_residual_pos base P hab s t, hneg_blk]
  dsimp only [residualBlock]
  rw [dite_eq_left hab]
  rfl

end BlockMatrices

/-! ### The Richardson–INW WPRG and its slot-matrix factorization -/

section RichardsonINW

variable {s₀ L k m d : ℕ}

/-- Combined length-`L` output word assembled from a cutpoint configuration `cfg = ⟨j, f⟩` and a
tuple of `2 ^ d` block seeds `zs` (with `k ≤ 2 ^ d`). -/
private def richardsonCombinedWord (hk : k ≤ 2 ^ d) (base : WeightedPRG (BitString s₀) Bool L)
    (cfg : CutConfig L k) (zs : Fin (2 ^ d) → BitString (s₀ + 2)) : Fin L → Bool :=
  fun i =>
    let r := cutIntervalIdx cfg.snd i
    let q : Fin (2 ^ d) :=
      ⟨r.val, lt_of_lt_of_le r.isLt (Nat.succ_le_of_lt (cfg.fst.isLt.trans_le hk))⟩
    richardsonBlockWord base (decide (0 < r.val)) (cutEndpoint cfg.snd r.castSucc).val (zs q) i

/-- Combined scalar weight for a cutpoint configuration `cfg = ⟨j, f⟩` and `2 ^ d` block seeds `zs`,
scaled by `Fintype.card (CutConfig L k)` so averaging over `cfg` realizes the sum over all
cutpoint configurations. -/
private def richardsonCombinedWeight (hk : k ≤ 2 ^ d) (base : WeightedPRG (BitString s₀) Bool L)
    (cfg : CutConfig L k) (zs : Fin (2 ^ d) → BitString (s₀ + 2)) : ℝ :=
  (Fintype.card (CutConfig L k) : ℝ) *
    ∏ r : Fin (cfg.fst.val + 1),
      richardsonBlockWeight base (decide (0 < r.val))
        (cutEndpoint cfg.snd r.castSucc).val (cutEndpoint cfg.snd r.succ).val
        (zs ⟨r.val, lt_of_lt_of_le r.isLt (Nat.succ_le_of_lt (cfg.fst.isLt.trans_le hk))⟩)

/-- **The Richardson–INW weighted pseudorandom generator**: combines a base `WeightedPRG` on
`BitString s₀` with a `d`-level `CayleyTower` on `BitString (s₀ + 2)` and cutpoint configurations
of size `< k ≤ 2 ^ d`. -/
def WeightedPRG.richardsonINW (hk : k ≤ 2 ^ d)
    (base : WeightedPRG (BitString s₀) Bool L) (T : CayleyTower (s₀ + 2) m d) :
    WeightedPRG (CutConfig L k × BitString (s₀ + 2 + 2 * m * d)) Bool L where
  gen p := richardsonCombinedWord hk base p.fst (cayleyTowerEval T p.snd)
  weight p := richardsonCombinedWeight hk base p.fst (cayleyTowerEval T p.snd)

/-- Slot-`q` matrix factor of a cutpoint configuration `cfg` on `P`: active intervals `q ≤ j` use
`richardsonBlockMatrix`, and padding slots `q > j` use the identity matrix `1`. -/
private noncomputable def richardsonSlotMatrix {S : Type*} [DecidableEq S]
    (base : WeightedPRG (BitString s₀) Bool L) (P : ReadOnceProgram L S Bool)
    (cfg : CutConfig L k) (q : Fin (2 ^ d)) (z : BitString (s₀ + 2)) : Matrix S S ℝ :=
  if hq : q.val < cfg.fst.val + 1 then
    let r : Fin (cfg.fst.val + 1) := ⟨q.val, hq⟩
    richardsonBlockMatrix base P (decide (0 < r.val))
      (cutEndpoint cfg.snd r.castSucc).val (cutEndpoint cfg.snd r.succ).val z
  else 1

/-- Active-prefix factorization of the Richardson slot-matrix product for `n ≤ cfg.fst + 1`. -/
private theorem finMatProd_richardsonSlotMatrix_prefix {S : Type*} [Fintype S] [DecidableEq S]
    (hk : k ≤ 2 ^ d) (base : WeightedPRG (BitString s₀) Bool L) (P : ReadOnceProgram L S Bool)
    (cfg : CutConfig L k) (zs : Fin (2 ^ d) → BitString (s₀ + 2)) (s : S) :
    ∀ (n : ℕ) (hn : n ≤ cfg.fst.val + 1) (t : S),
      finMatProd (fun q : Fin n =>
          richardsonSlotMatrix base P cfg
            ⟨q.val, q.isLt.trans_le (hn.trans (Nat.succ_le_of_lt (cfg.fst.isLt.trans_le hk)))⟩
            (zs ⟨q.val,
              q.isLt.trans_le (hn.trans (Nat.succ_le_of_lt (cfg.fst.isLt.trans_le hk)))⟩)) s t =
        (∏ r : Fin n,
          richardsonBlockWeight base (decide (0 < r.val))
            (cutEndpoint cfg.snd ⟨r.val, by omega⟩).val
            (cutEndpoint cfg.snd ⟨r.val + 1, by omega⟩).val
            (zs ⟨r.val,
              r.isLt.trans_le (hn.trans (Nat.succ_le_of_lt (cfg.fst.isLt.trans_le hk)))⟩)) *
          (if runInterval P 0 (cutEndpoint cfg.snd ⟨n, by omega⟩).val s
              (richardsonCombinedWord hk base cfg zs) = t then (1 : ℝ) else 0)
  | 0, _, t => by
    rw [finMatProd_zero, Fintype.prod_empty, one_mul]
    have h0 : (cutEndpoint cfg.snd ⟨0, by omega⟩).val = 0 := by
      change (cutEndpoint cfg.snd 0).val = 0
      rw [cutEndpoint_zero]
      rfl
    rw [h0, runInterval_self]
    rfl
  | n + 1, hn, t => by
    have hle_n : n ≤ cfg.fst.val + 1 := Nat.le_of_succ_le hn
    have hlt : n < cfg.fst.val + 1 := hn
    have hn_lt : n < 2 ^ d := hlt.trans_le (Nat.succ_le_of_lt (cfg.fst.isLt.trans_le hk))
    let r : Fin (cfg.fst.val + 1) := ⟨n, hlt⟩
    let u₀ := runInterval P 0 (cutEndpoint cfg.snd r.castSucc).val s
      (richardsonCombinedWord hk base cfg zs)
    have hlast : richardsonSlotMatrix base P cfg ⟨n, hn_lt⟩ (zs ⟨n, hn_lt⟩) =
        richardsonBlockMatrix base P (decide (0 < r.val))
          (cutEndpoint cfg.snd r.castSucc).val (cutEndpoint cfg.snd r.succ).val
          (zs ⟨n, hn_lt⟩) := by
      simp only [richardsonSlotMatrix, dite_eq_left hlt, r]
    -- Step 1: Isolate the unique intermediate state `u₀` reached at the start of interval `r`.
    rw [finMatProd_succ, Matrix.mul_apply]
    change ∑ u : S, finMatProd (fun q : Fin n =>
          richardsonSlotMatrix base P cfg
            ⟨q.val, q.isLt.trans_le (hle_n.trans (Nat.succ_le_of_lt (cfg.fst.isLt.trans_le hk)))⟩
            (zs ⟨q.val,
              q.isLt.trans_le (hle_n.trans (Nat.succ_le_of_lt (cfg.fst.isLt.trans_le hk)))⟩)) s u *
        richardsonSlotMatrix base P cfg ⟨n, hn_lt⟩ (zs ⟨n, hn_lt⟩) u t = _
    rw [Finset.sum_eq_single u₀]
    · -- Step 2: Compose the `[0, a_r)` prefix run with the `[a_r, a_{r + 1})` block run.
      rw [finMatProd_richardsonSlotMatrix_prefix hk base P cfg zs s n hle_n u₀, hlast]
      simp only [richardsonBlockMatrix, u₀, r, Fin.castSucc_mk, ↓reduceIte, mul_one]
      have hcongr := runInterval_congr P
        (a := (cutEndpoint cfg.snd r.castSucc).val) (b := (cutEndpoint cfg.snd r.succ).val) u₀
        (x := richardsonBlockWord base (decide (0 < r.val))
          (cutEndpoint cfg.snd r.castSucc).val (zs ⟨n, hn_lt⟩))
        (y := richardsonCombinedWord hk base cfg zs) fun i hlo hhi => by
          dsimp only [richardsonCombinedWord]
          simp only [cutIntervalIdx_eq_of_mem cfg.snd r i hlo hhi]
          rfl
      have hword : runInterval P (cutEndpoint cfg.snd r.castSucc).val
            (cutEndpoint cfg.snd r.succ).val u₀
            (richardsonBlockWord base (decide (0 < r.val))
              (cutEndpoint cfg.snd r.castSucc).val (zs ⟨n, hn_lt⟩)) =
          runInterval P 0 (cutEndpoint cfg.snd r.succ).val s
            (richardsonCombinedWord hk base cfg zs) :=
        hcongr.trans (runInterval_comp P (Nat.zero_le _) (cutEndpoint_succ_le_succ cfg.snd r)
          (Nat.lt_succ_iff.mp (cutEndpoint cfg.snd r.succ).isLt) s _)
      dsimp only [u₀, r, Fin.castSucc_mk, Fin.succ_mk] at hword
      simp only [Fin.succ_mk, Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last]
      rw [← mul_assoc]
      congr 1
      simp only [hword]
    · intro u _ hu
      rw [finMatProd_richardsonSlotMatrix_prefix hk base P cfg zs s n hle_n u]
      simp only [u₀, r, Fin.castSucc_mk] at hu
      rw [ite_eq_right (Ne.symm hu), mul_zero, zero_mul]
    · exact fun h => absurd (mem_univ _) h

/-- Exact matrix-product factorization of the weighted indicator of `richardsonCombinedWord` across
the `2 ^ d` slots. -/
private theorem richardsonCombined_eq_finMatProd {S : Type*} [Fintype S] [DecidableEq S]
    (hk : k ≤ 2 ^ d) (base : WeightedPRG (BitString s₀) Bool L) (P : ReadOnceProgram L S Bool)
    (cfg : CutConfig L k) (zs : Fin (2 ^ d) → BitString (s₀ + 2)) (s t : S) :
    (∏ r : Fin (cfg.fst.val + 1),
        richardsonBlockWeight base (decide (0 < r.val))
          (cutEndpoint cfg.snd r.castSucc).val (cutEndpoint cfg.snd r.succ).val
          (zs ⟨r.val, lt_of_lt_of_le r.isLt (Nat.succ_le_of_lt (cfg.fst.isLt.trans_le hk))⟩)) *
      (if runInterval P 0 L s (richardsonCombinedWord hk base cfg zs) = t then (1 : ℝ) else 0) =
      finMatProd (fun q : Fin (2 ^ d) => richardsonSlotMatrix base P cfg q (zs q)) s t := by
  have hkn : cfg.fst.val + 1 ≤ 2 ^ d := Nat.succ_le_of_lt (cfg.fst.isLt.trans_le hk)
  rw [finMatProd_eq_take_of_eq_one hkn _ fun q hq => by
      simp only [richardsonSlotMatrix, dite_eq_right (not_lt.mpr hq)],
    finMatProd_richardsonSlotMatrix_prefix hk base P cfg zs s (cfg.fst.val + 1) le_rfl t]
  have hlast_ep : (cutEndpoint cfg.snd ⟨cfg.fst.val + 1, by omega⟩).val = L := by
    change (cutEndpoint cfg.snd (Fin.last (cfg.fst.val + 1))).val = L
    rw [cutEndpoint_last]
    rfl
  rw [hlast_ep]
  rfl

/-- Inductive core of `expect_richardsonSlotMatrix_eq_cutBlockProd`: the expected block product
over a `CutTuple b.val j` equals `Matrix.cutBlockProd`. -/
private theorem finMatProd_expect_block_eq_cutBlockProd {S : Type*} [Fintype S] [DecidableEq S]
    (base : WeightedPRG (BitString s₀) Bool L) (P : ReadOnceProgram L S Bool) :
    ∀ (j : ℕ) (b : Fin (L + 1)) (f : CutTuple b.val j),
      finMatProd (fun r : Fin (j + 1) =>
          expectMatrix fun z : BitString (s₀ + 2) =>
            richardsonBlockMatrix base P (decide (0 < r.val))
              (cutEndpointTo b f r.castSucc).val (cutEndpointTo b f r.succ).val z) =
        cutBlockProd L (baseBlock base P) (residualBlock base P) b f
  | 0, b, f => by
    rw [finMatProd_succ, finMatProd_zero, Matrix.one_mul]
    ext s t
    have h0 : cutEndpointTo b f (Fin.last 0).castSucc = 0 := cutEndpointTo_zero b f
    have h1 : cutEndpointTo b f (Fin.last 0).succ = b := cutEndpointTo_last b f
    rw [expectMatrix_apply, h0, h1]
    exact expect_richardsonBlockMatrix_base base P (Nat.zero_le _) s t
  | j + 1, b, f => by
    let c : Fin (L + 1) := ⟨(f.val (Fin.last j)).val, (f.val (Fin.last j)).isLt.trans b.isLt⟩
    have hcb : c.val < b.val := (f.val (Fin.last j)).isLt
    rw [finMatProd_succ, cutBlockProd]
    congr 1
    · rw [← finMatProd_expect_block_eq_cutBlockProd base P j c (cutInit f)]
      refine finMatProd_congr rfl _ _ fun r => by
        ext x y
        simp only [expectMatrix_apply, Fin.val_castSucc]
        have h1 : cutEndpointTo b f r.castSucc.succ = cutEndpointTo b f r.succ.castSucc :=
          congrArg (cutEndpointTo b f) (Fin.ext rfl)
        rw [h1, cutEndpointTo_castSucc_eq_cutInit, cutEndpointTo_castSucc_eq_cutInit]
    · ext s t
      have hlast_pos : decide (0 < (Fin.last (j + 1)).val) = true := by
        simp only [Fin.val_last, decide_eq_true_eq]
        omega
      have hep_c : cutEndpointTo b f (Fin.last (j + 1)).castSucc = c := by
        rw [cutEndpointTo_castSucc_eq_cutInit]
        exact cutEndpointTo_last c (cutInit f)
      have hep_b : cutEndpointTo b f (Fin.last (j + 1)).succ = b :=
        cutEndpointTo_last b f
      rw [expectMatrix_apply, hlast_pos, hep_c, hep_b]
      exact expect_richardsonBlockMatrix_residual base P hcb s t

/-- The expected slot matrix product of `cfg = ⟨j, f⟩` equals `Matrix.cutBlockProd` along `f`. -/
private theorem expect_richardsonSlotMatrix_eq_cutBlockProd {S : Type*} [Fintype S] [DecidableEq S]
    (hk : k ≤ 2 ^ d) (base : WeightedPRG (BitString s₀) Bool L) (P : ReadOnceProgram L S Bool)
    (cfg : CutConfig L k) :
    finMatProd (fun q : Fin (2 ^ d) => expectMatrix (richardsonSlotMatrix base P cfg q)) =
      cutBlockProd L (baseBlock base P) (residualBlock base P) (Fin.last L) cfg.snd := by
  have hkn : cfg.fst.val + 1 ≤ 2 ^ d := Nat.succ_le_of_lt (cfg.fst.isLt.trans_le hk)
  rw [finMatProd_eq_take_of_eq_one hkn _ fun q hq => by
      ext x y
      rw [expectMatrix_apply]
      simp only [richardsonSlotMatrix, dite_eq_right (not_lt.mpr hq)]
      exact Fintype.expect_const _]
  rw [← finMatProd_expect_block_eq_cutBlockProd base P cfg.fst.val (Fin.last L) cfg.snd]
  refine finMatProd_congr rfl _ _ fun r => by
    ext x y
    simp only [expectMatrix_apply, richardsonSlotMatrix, dite_eq_left r.isLt]

/-- Elementary product identity:
`∏ r : Fin (n + 1), (if r = 0 then W else 2 * W) = 2 ^ n * W ^ (n + 1)`. -/
private theorem prod_first_other {n : ℕ} (W : ℝ) :
    ∏ r : Fin (n + 1), (if r.val = 0 then W else 2 * W) = (2 : ℝ) ^ n * W ^ (n + 1) := by
  rw [Fin.prod_univ_succ, Fin.val_zero, ite_eq_left rfl]
  simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [mul_pow, pow_succ']
  ring

/-- Single-configuration INW mixing error bound for `richardsonSlotMatrix`. -/
private theorem sum_abs_richardsonSlotMatrix_sub_le {S : Type*} [Fintype S] [DecidableEq S]
    (hk1 : 1 ≤ k) (hk : k ≤ 2 ^ d)
    (base : WeightedPRG (BitString s₀) Bool L) (T : CayleyTower (s₀ + 2) m d)
    {Winf lam : ℝ} (hWinf1 : 1 ≤ Winf) (hlam : 0 ≤ lam)
    (hbaseW : ∀ y, |base.weight y| ≤ Winf)
    (hT : ∀ r : Fin d, (cubeCayley (T r)).spectralExpansion ≤ lam)
    (P : ReadOnceProgram L S Bool) (cfg : CutConfig L k) (s : S) :
    ∑ t : S, |(𝔼 v : BitString (s₀ + 2 + 2 * m * d),
        finMatProd (fun q => richardsonSlotMatrix base P cfg q (cayleyTowerEval T v q)) s t) -
        finMatProd (fun q : Fin (2 ^ d) =>
          expectMatrix (richardsonSlotMatrix base P cfg q)) s t| ≤
      ((2 : ℝ) ^ d - 1) * lam * √(Fintype.card S) * (2 : ℝ) ^ (k - 1) * Winf ^ k := by
  -- Step 1: Bound the pointwise row-`ℓ₁` norm of each slot matrix `q` by `α q`.
  let α : Fin (2 ^ d) → ℝ := fun q =>
    if q.val = 0 then Winf else if q.val < cfg.fst.val + 1 then 2 * Winf else 1
  have hα_nn (q : Fin (2 ^ d)) : 0 ≤ α q := by
    dsimp only [α]
    split_ifs <;> linarith
  have hF_bd (q : Fin (2 ^ d)) (z : BitString (s₀ + 2)) (x : S) :
      ∑ y, |richardsonSlotMatrix base P cfg q z x y| ≤ α q := by
    dsimp only [richardsonSlotMatrix, α]
    split_ifs with hq hq0
    · refine (sum_abs_richardsonBlockMatrix_le base P _ _ _ z x).trans ?_
      simpa only [hq0, lt_self_iff_false, decide_false, Bool.false_eq_true, ↓reduceIte] using
        abs_richardsonBlockWeight_le base hWinf1 hbaseW false _ _ z
    · refine (sum_abs_richardsonBlockMatrix_le base P _ _ _ z x).trans ?_
      have hpos : 0 < q.val := Nat.pos_of_ne_zero hq0
      simpa only [hpos, decide_true, ↓reduceIte] using
        abs_richardsonBlockWeight_le base hWinf1 hbaseW true _ _ z
    · omega
    · exact (sum_abs_one_apply x).le
  -- Step 2: Bound `∏ q, α q` by `2 ^ (k - 1) * Winf ^ k`.
  have hprod_le : ∏ q : Fin (2 ^ d), α q ≤ (2 : ℝ) ^ (k - 1) * Winf ^ k := by
    let α' : Fin (2 ^ d) → ℝ := fun q =>
      if q.val = 0 then Winf else if q.val < k then 2 * Winf else 1
    have hprod1 : ∏ q : Fin (2 ^ d), α q ≤ ∏ q : Fin (2 ^ d), α' q :=
      Finset.prod_le_prod₀ (fun q _ => hα_nn q) fun q _ => by
        dsimp only [α, α']
        have hj : cfg.fst.val < k := cfg.fst.isLt
        split_ifs <;> linarith
    have hsub : ∏ q : Fin (2 ^ d), α' q =
        ∏ q ∈ Finset.univ.filter (fun q : Fin (2 ^ d) => q.val < k), α' q := by
      symm
      refine Finset.prod_subset (Finset.filter_subset _ _) fun q _ hnot => ?_
      have hge : ¬ q.val < k := fun h => hnot (mem_filter.mpr ⟨mem_univ _, h⟩)
      have hne0 : q.val ≠ 0 := by omega
      simp only [α', ite_eq_right hne0, ite_eq_right hge]
    have heqv : ∏ q ∈ Finset.univ.filter (fun q : Fin (2 ^ d) => q.val < k), α' q =
        ∏ i : Fin k, (if i.val = 0 then Winf else 2 * Winf) := by
      symm
      refine Finset.prod_bij (fun (i : Fin k) _ => (⟨i.val, i.isLt.trans_le hk⟩ : Fin (2 ^ d)))
        (fun i _ => mem_filter.mpr ⟨mem_univ _, i.isLt⟩)
        (fun _ _ _ _ h => Fin.ext (congrArg (fun x : Fin (2 ^ d) => x.val) h))
        (fun q hq => ⟨⟨q.val, (mem_filter.mp hq).2⟩, mem_univ _, Fin.ext rfl⟩)
        (fun i _ => by simp only [α', ite_eq_left i.isLt])
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk1
    calc ∏ q : Fin (2 ^ d), α q
        ≤ ∏ q : Fin (2 ^ d), α' q := hprod1
      _ = ∏ i : Fin (k' + 1), (if i.val = 0 then Winf else 2 * Winf) := hsub.trans heqv
      _ = (2 : ℝ) ^ k' * Winf ^ (k' + 1) := prod_first_other Winf
      _ = (2 : ℝ) ^ (k' + 1 - 1) * Winf ^ (k' + 1) := by rw [Nat.add_sub_cancel]
  -- Step 3: Apply the recursive `d`-level Cayley-tower mixing inequality.
  refine (sum_abs_cayleyTowerProd_sub_le T hlam hT _ α hα_nn hF_bd s).trans ?_
  have hpow_nn : 0 ≤ (2 : ℝ) ^ d - 1 := sub_nonneg.mpr (one_le_pow₀ one_le_two)
  have hcoeff_nn : 0 ≤ ((2 : ℝ) ^ d - 1) * lam * √(Fintype.card S) := by positivity
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hprod_le hcoeff_nn

private theorem nonempty_cutConfig {L k : ℕ} (hk1 : 1 ≤ k) : Nonempty (CutConfig L k) :=
  ⟨⟨⟨0, hk1⟩, ⟨Fin.elim0, fun i => i.elim0⟩⟩⟩

/-- Decomposing the `[0, L)` interval matrix of `base.richardsonINW hk T` as a sum over
cutpoint configurations of Cayley-tower-averaged slot-matrix products. -/
private theorem intervalMatrix_richardsonINW_eq_sum {S : Type*} [Fintype S] [DecidableEq S]
    (hk1 : 1 ≤ k) (hk : k ≤ 2 ^ d)
    (base : WeightedPRG (BitString s₀) Bool L) (T : CayleyTower (s₀ + 2) m d)
    (P : ReadOnceProgram L S Bool) (s t : S) :
    (base.richardsonINW hk T).intervalMatrix P 0 L s t =
      ∑ cfg : CutConfig L k, 𝔼 v : BitString (s₀ + 2 + 2 * m * d),
        finMatProd (fun q : Fin (2 ^ d) =>
          richardsonSlotMatrix base P cfg q (cayleyTowerEval T v q)) s t := by
  have hcard_pos : (0 : ℝ) < Fintype.card (CutConfig L k) := by
    have : Nonempty (CutConfig L k) := nonempty_cutConfig hk1
    exact Nat.cast_pos.mpr Fintype.card_pos
  change 𝔼 p : CutConfig L k × BitString (s₀ + 2 + 2 * m * d),
      richardsonCombinedWeight hk base p.fst (cayleyTowerEval T p.snd) *
        (if runInterval P 0 L s
            (richardsonCombinedWord hk base p.fst (cayleyTowerEval T p.snd)) = t
          then (1 : ℝ) else 0) = _
  rw [Fintype.expect_prod_type]
  have hscale (cfg : CutConfig L k) :
      𝔼 v : BitString (s₀ + 2 + 2 * m * d),
        richardsonCombinedWeight hk base cfg (cayleyTowerEval T v) *
          (if runInterval P 0 L s (richardsonCombinedWord hk base cfg (cayleyTowerEval T v)) = t
            then (1 : ℝ) else 0) =
      (Fintype.card (CutConfig L k) : ℝ) *
        𝔼 v : BitString (s₀ + 2 + 2 * m * d),
          finMatProd (fun q : Fin (2 ^ d) =>
            richardsonSlotMatrix base P cfg q (cayleyTowerEval T v q)) s t := by
    simp only [richardsonCombinedWeight, mul_assoc, ← Finset.mul_expect]
    congr 1
    exact Finset.expect_congr rfl fun v _ =>
      richardsonCombined_eq_finMatProd hk base P cfg (cayleyTowerEval T v) s t
  simp_rw [hscale]
  rw [← Finset.mul_expect, Fintype.expect_eq_sum_div_card, mul_div_cancel₀ _ hcard_pos.ne']

/-- The `(0, L)` block of the `k`-step layered Richardson iterate for `P` preconditioned by
`base`. -/
private noncomputable abbrev richardsonTargetBlock {S : Type*} [Fintype S] [DecidableEq S]
    (base : WeightedPRG (BitString s₀) Bool L) (P : ReadOnceProgram L S Bool) (k : ℕ) :
    Matrix S S ℝ :=
  fun x y =>
    richardsonRight (1 - layeredStepMatrix (stepMatrix P))
      (blockUpperMatrix (L := L) (fun a b => base.intervalMatrix P a.val b.val))
      k (0, x) (Fin.last L, y)

/-- INW derandomization error between `(base.richardsonINW hk T).intervalMatrix P 0 L` and the
exact `k`-step layered Richardson iterate `richardsonTargetBlock base P k`. -/
private theorem sum_abs_intervalMatrix_richardsonINW_sub_richardsonRight_le
    {S : Type*} [Fintype S] [DecidableEq S]
    (hk1 : 1 ≤ k) (hk : k ≤ 2 ^ d)
    (base : WeightedPRG (BitString s₀) Bool L) (T : CayleyTower (s₀ + 2) m d)
    {Winf lam : ℝ} (hWinf1 : 1 ≤ Winf)
    (hbaseW : ∀ y, |base.weight y| ≤ Winf)
    (hT : ∀ r : Fin d, (cubeCayley (T r)).spectralExpansion ≤ lam)
    (P : ReadOnceProgram L S Bool) (s : S) :
    ∑ t : S, |(base.richardsonINW hk T).intervalMatrix P 0 L s t -
        richardsonTargetBlock base P k s t| ≤
      (Fintype.card (CutConfig L k) : ℝ) * ((2 : ℝ) ^ d - 1) * lam * √(Fintype.card S) *
        (2 : ℝ) ^ (k - 1) * Winf ^ k := by
  let diffCfg (cfg : CutConfig L k) (t : S) : ℝ :=
    (𝔼 v : BitString (s₀ + 2 + 2 * m * d),
        finMatProd (fun q =>
          richardsonSlotMatrix base P cfg q (cayleyTowerEval T v q)) s t) -
      finMatProd (fun q : Fin (2 ^ d) =>
        expectMatrix (richardsonSlotMatrix base P cfg q)) s t
  have hrk_eq (t : S) :
      richardsonTargetBlock base P k s t =
        ∑ cfg : CutConfig L k,
          finMatProd (fun q : Fin (2 ^ d) =>
            expectMatrix (richardsonSlotMatrix base P cfg q)) s t := by
    rw [richardsonTargetBlock, richardsonRight_layered_zero_last_eq_sum (stepMatrix P)
      (fun a b => base.intervalMatrix P a.val b.val) k s t]
    exact Finset.sum_congr rfl fun cfg _ => by
      rw [expect_richardsonSlotMatrix_eq_cutBlockProd hk base P cfg]
      rfl
  calc ∑ t : S, |(base.richardsonINW hk T).intervalMatrix P 0 L s t -
          richardsonTargetBlock base P k s t|
      = ∑ t : S, |∑ cfg : CutConfig L k, diffCfg cfg t| :=
        Finset.sum_congr rfl fun t _ => by
          rw [intervalMatrix_richardsonINW_eq_sum hk1 hk base T P s t, hrk_eq t,
            Finset.sum_sub_distrib]
    _ ≤ ∑ t : S, ∑ cfg : CutConfig L k, |diffCfg cfg t| :=
        Finset.sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _
    _ = ∑ cfg : CutConfig L k, ∑ t : S, |diffCfg cfg t| := Finset.sum_comm
    _ ≤ ∑ _cfg : CutConfig L k,
          (((2 : ℝ) ^ d - 1) * lam * √(Fintype.card S) * (2 : ℝ) ^ (k - 1) * Winf ^ k) := by
        rcases Nat.eq_zero_or_pos d with rfl | hd
        · simp only [pow_zero, sub_self, zero_mul] at *
          exact Finset.sum_le_sum fun cfg _ => by
            simpa [diffCfg] using sum_abs_richardsonSlotMatrix_sub_le hk1 hk base T hWinf1
              (le_refl 0) hbaseW (fun r => r.elim0) P cfg s
        · have hlam : 0 ≤ lam :=
            (cubeCayley (T ⟨0, hd⟩)).spectralExpansion_nonneg.trans (hT ⟨0, hd⟩)
          exact Finset.sum_le_sum fun cfg _ =>
            sum_abs_richardsonSlotMatrix_sub_le hk1 hk base T hWinf1 hlam hbaseW hT P cfg s
    _ = (Fintype.card (CutConfig L k) : ℝ) * ((2 : ℝ) ^ d - 1) * lam * √(Fintype.card S) *
          (2 : ℝ) ^ (k - 1) * Winf ^ k := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- **Exact error theorem for `WeightedPRG.richardsonINW`**:
for any base `WeightedPRG (BitString s₀) Bool L` with pointwise weight bound `Winf ≥ 1` and ROBP
error `δ₀ ≥ 0`, and any `d`-level `CayleyTower` (`k ≤ 2 ^ d`) with spectral expansion `≤ lam`,
every row of `(base.richardsonINW hk T).intervalMatrix P 0 L - intervalProd (stepMatrix P) 0 L`
has `ℓ₁`-norm at most
`(4 * L * δ₀) ^ k + card (CutConfig L k) * (2 ^ d - 1) * lam * √|S| * 2 ^ (k - 1) * Winf ^ k`. -/
theorem WeightedPRG.sum_abs_intervalMatrix_richardsonINW_sub_le
    {S : Type*} [Fintype S] [DecidableEq S]
    (hk1 : 1 ≤ k) (hk : k ≤ 2 ^ d)
    (base : WeightedPRG (BitString s₀) Bool L) (T : CayleyTower (s₀ + 2) m d)
    {δ₀ Winf lam : ℝ} (hWinf1 : 1 ≤ Winf)
    (hbaseW : ∀ y, |base.weight y| ≤ Winf)
    (hT : ∀ r : Fin d, (cubeCayley (T r)).spectralExpansion ≤ lam)
    (hbaseFool : ∀ Q : ReadOnceProgram L S Bool, base.FoolsProgram Q δ₀)
    (P : ReadOnceProgram L S Bool) (s : S) :
    ∑ t : S, |(base.richardsonINW hk T).intervalMatrix P 0 L s t -
        intervalProd (stepMatrix P) 0 L s t| ≤
      (4 * L * δ₀) ^ k +
        (Fintype.card (CutConfig L k) : ℝ) * ((2 : ℝ) ^ d - 1) * lam * √(Fintype.card S) *
          (2 : ℝ) ^ (k - 1) * Winf ^ k := by
  let Rk := richardsonTargetBlock base P k
  -- Step 1: Bound the exact Richardson truncation error `‖intervalProd - Rk‖_∞ ≤ (4 * L * δ₀) ^ k`.
  have hrich_err : ∑ t : S, |intervalProd (stepMatrix P) 0 L s t - Rk s t| ≤ (4 * L * δ₀) ^ k := by
    have h := sum_abs_intervalProd_sub_richardson_le (M := stepMatrix P)
      (P := fun a b => base.intervalMatrix P a.val b.val) (ε₀ := 2 * δ₀)
      (stepMatrix_nonneg P) (fun i x => (sum_stepMatrix_eq_one P i x).le)
      (fun a b hab x => base.sum_abs_intervalMatrix_sub_le P hbaseFool hab.le
        (Nat.lt_succ_iff.mp b.isLt) x)
      k (a := 0) (b := Fin.last L) (Nat.zero_le L) s
    have h4L : 2 * (L : ℝ) * (2 * δ₀) = 4 * L * δ₀ := by ring
    simpa only [Fin.val_zero, Fin.val_last, h4L] using h
  -- Step 2: Bound the INW derandomization error and combine by the triangle inequality.
  have hinw_total := sum_abs_intervalMatrix_richardsonINW_sub_richardsonRight_le hk1 hk base T
    hWinf1 hbaseW hT P s
  calc ∑ t : S, |(base.richardsonINW hk T).intervalMatrix P 0 L s t -
          intervalProd (stepMatrix P) 0 L s t|
      ≤ ∑ t : S, (|(base.richardsonINW hk T).intervalMatrix P 0 L s t - Rk s t| +
          |Rk s t - intervalProd (stepMatrix P) 0 L s t|) :=
        Finset.sum_le_sum fun _ _ => abs_sub_le _ _ _
    _ = (∑ t : S, |(base.richardsonINW hk T).intervalMatrix P 0 L s t - Rk s t|) +
          (∑ t : S, |intervalProd (stepMatrix P) 0 L s t - Rk s t|) := by
        rw [Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _
    _ ≤ (Fintype.card (CutConfig L k) : ℝ) * ((2 : ℝ) ^ d - 1) * lam * √(Fintype.card S) *
          (2 : ℝ) ^ (k - 1) * Winf ^ k + (4 * L * δ₀) ^ k :=
        add_le_add hinw_total hrich_err
    _ = (4 * L * δ₀) ^ k +
          (Fintype.card (CutConfig L k) : ℝ) * ((2 : ℝ) ^ d - 1) * lam * √(Fintype.card S) *
            (2 : ℝ) ^ (k - 1) * Winf ^ k := add_comm _ _

/-- Explicit `L₁`-weight bound for `WeightedPRG.richardsonINW`:
`l1Weight ≤ (Fintype.card (CutConfig L k) : ℝ) * 2 ^ (k - 1) * Winf ^ k`. -/
theorem WeightedPRG.l1Weight_richardsonINW_le (hk1 : 1 ≤ k) (hk : k ≤ 2 ^ d)
    (base : WeightedPRG (BitString s₀) Bool L) (T : CayleyTower (s₀ + 2) m d)
    {Winf : ℝ} (hWinf1 : 1 ≤ Winf) (hbaseW : ∀ y, |base.weight y| ≤ Winf) :
    (base.richardsonINW hk T).l1Weight ≤
      (Fintype.card (CutConfig L k) : ℝ) * (2 : ℝ) ^ (k - 1) * Winf ^ k := by
  have : Nonempty (CutConfig L k) := nonempty_cutConfig hk1
  have hne : Nonempty (CutConfig L k × BitString (s₀ + 2 + 2 * m * d)) := inferInstance
  have hpt : ∀ p : CutConfig L k × BitString (s₀ + 2 + 2 * m * d),
      |(base.richardsonINW hk T).weight p| ≤
        (Fintype.card (CutConfig L k) : ℝ) * (2 : ℝ) ^ (k - 1) * Winf ^ k := by
    intro ⟨cfg, v⟩
    simp only [richardsonINW, richardsonCombinedWeight, abs_mul, Finset.abs_prod]
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
      mul_assoc (Fintype.card (CutConfig L k) : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hfactor (r : Fin (cfg.fst.val + 1)) :
        |richardsonBlockWeight base (decide (0 < r.val))
          (cutEndpoint cfg.snd r.castSucc).val (cutEndpoint cfg.snd r.succ).val
          (cayleyTowerEval T v ⟨r.val,
            lt_of_lt_of_le r.isLt (Nat.succ_le_of_lt (cfg.fst.isLt.trans_le hk))⟩)| ≤
          if r.val = 0 then Winf else 2 * Winf := by
      have h := abs_richardsonBlockWeight_le base hWinf1 hbaseW (decide (0 < r.val))
        (cutEndpoint cfg.snd r.castSucc).val (cutEndpoint cfg.snd r.succ).val
        (cayleyTowerEval T v ⟨r.val,
          lt_of_lt_of_le r.isLt (Nat.succ_le_of_lt (cfg.fst.isLt.trans_le hk))⟩)
      by_cases h0 : r.val = 0
      · simpa only [h0, lt_self_iff_false, decide_false, Bool.false_eq_true, ↓reduceIte] using h
      · have hpos : 0 < r.val := Nat.pos_of_ne_zero h0
        simpa only [hpos, decide_true, ↓reduceIte, ite_eq_right h0] using h
    have hprod_le : ∏ r : Fin (cfg.fst.val + 1),
        |richardsonBlockWeight base (decide (0 < r.val))
          (cutEndpoint cfg.snd r.castSucc).val (cutEndpoint cfg.snd r.succ).val
          (cayleyTowerEval T v ⟨r.val,
            lt_of_lt_of_le r.isLt (Nat.succ_le_of_lt (cfg.fst.isLt.trans_le hk))⟩)| ≤
        (2 : ℝ) ^ cfg.fst.val * Winf ^ (cfg.fst.val + 1) :=
      (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun r _ => hfactor r).trans_eq
        (prod_first_other Winf)
    refine hprod_le.trans ?_
    have hjk : cfg.fst.val ≤ k - 1 := Nat.le_sub_one_of_lt cfg.fst.isLt
    have hjk1 : cfg.fst.val + 1 ≤ k := cfg.fst.isLt
    exact mul_le_mul (pow_le_pow_right₀ one_le_two hjk) (pow_le_pow_right₀ hWinf1 hjk1)
      (by positivity) (by positivity)
  exact (Finset.expect_le_expect fun p _ => hpt p).trans_eq (Fintype.expect_const _)

end RichardsonINW

end Cslib.Crypto.PRG
