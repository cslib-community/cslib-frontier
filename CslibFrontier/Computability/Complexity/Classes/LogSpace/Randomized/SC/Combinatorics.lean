/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.ConfigurationMatrix
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.CoinReplay
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ToeplitzHash
public import Mathlib.Data.Nat.Dist
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.PairwiseIndependentHash.Mixing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial Nisan (1994) hash-finder, `ℓ¹` telescoping, and compact coin step

Purely combinatorial core of Nisan's `BPL ⊆ SC²` derandomization ([Nisan1994]; building on
[Nisan1992]):
1. **Toeplitz seed generator**: `seedFold`, `blockOfSeeds`, and `walkOfSeeds` evaluate the
   `2 ^ hs.length`-step walk generated from an initial `b`-bit block `x` and a list `hs` of packed
   Toeplitz hash seeds.
2. **Per-level hash existence**: by the Toeplitz pairwise-independent mixing inequality
   (`Cslib.Probability.IsPairwiseIndependentHash.expect_abs_dens_filter_apply_mem_sub_le`) and
   Cauchy–Schwarz, some packed seed `h < 2 ^ (3 * b - 1)` achieves total `ℓ¹` squaring discrepancy
   at most `N² / 2 ^ (b / 2)` (`exists_lt_two_pow_squaringErrNat_le`).
3. **Row-`ℓ¹` telescoping**: since both empirical walk matrices `transMat` and exact Markov powers
   `stepMatPow` are row-stochastic, per-level squaring errors telescope to
   `((2 ^ hs.length) - 1) * ε` (`rowL1_transMat_sub_stepMatPow_le`).
4. **Compact configuration graph bridge**: `compactCoinStep` implements the exact 1-step coin
   transition on `Fin (vertexBound (radix D w.length))`, matching the acceptance probability
   `M.acceptCoins w t / 2 ^ t` (`sum_bad_stepMatPow_eq_acceptCoins_div`).

## Main definitions

* `Cslib.Complexity.NisanSC.seedFold`, `blockOfSeeds`, `walkOfSeeds`: packed-seed Nisan generator.
* `Cslib.Complexity.NisanSC.transCount`, `transMat`, `squaringErrNat`, `stepMatPow`: empirical and
  exact transition counts/matrices and integer squaring discrepancy.
* `Cslib.Complexity.NisanSC.compactCoinStep`, `compactStartVertex`: total 1-step transition and
  start vertex on the compact configuration graph.

## Main results

* `Cslib.Complexity.NisanSC.exists_lt_two_pow_squaringErrNat_le`: existence of a good packed
  Toeplitz seed at each level.
* `Cslib.Complexity.NisanSC.rowL1_transMat_sub_stepMatPow_le`: inductive row-`ℓ¹` telescoping bound.
* `Cslib.Complexity.NisanSC.sum_bad_stepMatPow_eq_acceptCoins_div`: exact Markov-power sum over
  accepting compact vertices equals `M.acceptCoins w t / 2 ^ t`.

## Implementation notes

`transCount` is marked `@[irreducible]` so trajectory and complexity proofs never expand the
`2 ^ b`-element list filter in `whnf`; callers unfold it explicitly via `transCount_eq`.
`seedFold` is shared between `blockOfSeeds` here and the `QueryMachine` coin evaluator in
`SC.Machine` / `SC.Certificates`.

## References

* [N. Nisan, *Pseudorandom generators for space-bounded computation*][Nisan1992]
* [N. Nisan, *RL ⊆ SC*][Nisan1994]
-/

public section

namespace Cslib.Complexity.NisanSC

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeNTM.ConfigurationGraph
open Cslib.Probability Cslib.BitString Finset
open scoped BigOperators

/-! ### 1. Packed Toeplitz-seed generator and combinatorial error analysis -/

section SeedFold

/-- Fold step over packed Toeplitz seeds `hs` for block index `r`, starting at remaining level
`rem` and block state `y`. -/
@[expose] def seedFold (b r : ℕ) (hs : List ℕ) (rem y : ℕ) : ℕ × ℕ :=
  hs.foldl (fun p h =>
    (p.1 - 1, if r.testBit (p.1 - 1) then toeplitzHashNat b h 0 p.2 else p.2)) (rem, y)

/-- Evaluates block `r < 2 ^ hs.length` of Nisan's generator from block `x` using a list `hs` of
packed Toeplitz hash seeds (head `hs[0]` corresponds to MSB `hs.length - 1`). -/
@[expose] def blockOfSeeds (b : ℕ) (hs : List ℕ) (x r : ℕ) : ℕ :=
  (seedFold b r hs hs.length x).2

theorem blockOfSeeds_congr_testBit (b : ℕ) (hs : List ℕ) (x r₁ r₂ : ℕ)
    (hbits : ∀ j < hs.length, r₁.testBit j = r₂.testBit j) :
    blockOfSeeds b hs x r₁ = blockOfSeeds b hs x r₂ := by
  suffices ∀ (l : List ℕ) (k : ℕ) (y : ℕ), l.length ≤ k →
      (∀ j < k, r₁.testBit j = r₂.testBit j) →
      (seedFold b r₁ l k y).2 = (seedFold b r₂ l k y).2 by
    exact this hs hs.length x le_rfl hbits
  intro l
  induction l with
  | nil =>
    intro _ _ _ _
    rfl
  | cons h l ih =>
    intro k y hlen hk
    simp only [seedFold, List.foldl_cons]
    rcases k with _ | k
    · simp only [List.length_cons] at hlen
      omega
    · rw [Nat.add_sub_cancel, hk k (Nat.lt_succ_self k)]
      have hl_le : l.length ≤ k := by
        simp only [List.length_cons] at hlen
        omega
      exact ih k _ hl_le (fun j hj => hk j (Nat.lt_succ_of_lt hj))

theorem blockOfSeeds_cons_lt (b h : ℕ) (hs : List ℕ) (x r : ℕ)
    (hr : r < 2 ^ hs.length) :
    blockOfSeeds b (h :: hs) x r = blockOfSeeds b hs x r := by
  unfold blockOfSeeds seedFold
  simp only [List.length_cons, List.foldl_cons, Nat.add_sub_cancel,
    Nat.testBit_lt_two_pow hr, Bool.false_eq_true, ↓reduceIte]

theorem blockOfSeeds_cons_add (b h : ℕ) (hs : List ℕ) (x r : ℕ)
    (hr : r < 2 ^ hs.length) :
    blockOfSeeds b (h :: hs) x (2 ^ hs.length + r) =
      blockOfSeeds b hs (toeplitzHashNat b h 0 x) r := by
  have htop : (2 ^ hs.length + r).testBit hs.length = true := by
    rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hr, Bool.not_false]
  have hlow (j : ℕ) (hj : j < hs.length) : (2 ^ hs.length + r).testBit j = r.testBit j :=
    Nat.testBit_two_pow_add_gt hj r
  change (seedFold b (2 ^ hs.length + r) (h :: hs) (hs.length + 1) x).2 = _
  simp only [seedFold, List.foldl_cons, Nat.add_sub_cancel, htop, ↓reduceIte]
  exact blockOfSeeds_congr_testBit b hs (toeplitzHashNat b h 0 x) (2 ^ hs.length + r) r hlow

/-- Pack a `BitString b` into a natural `< 2 ^ b`. -/
private def natOfBits {b : ℕ} (x : BitString b) : ℕ :=
  (List.ofFn x).foldr Nat.bit 0

private theorem testBit_natOfBits {b : ℕ} (x : BitString b) (i : Fin b) :
    (natOfBits x).testBit i = x i := by
  induction b with
  | zero => exact Fin.elim0 i
  | succ b ih =>
    rw [natOfBits, List.ofFn_succ, List.foldr_cons]
    cases i using Fin.cases with
    | zero => simp
    | succ j => simpa [natOfBits, Nat.testBit_bit_succ] using ih (fun k => x k.succ) j

private theorem natOfBits_lt {b : ℕ} (x : BitString b) : natOfBits x < 2 ^ b := by
  simpa only [natOfBits, List.length_ofFn] using Nat.foldr_bit_lt (List.ofFn x)

private def finBitEquiv (b : ℕ) : Fin (2 ^ b) ≃ BitString b where
  toFun n i := n.val.testBit i
  invFun x := ⟨natOfBits x, natOfBits_lt x⟩
  left_inv n := Fin.ext (Nat.eq_of_testBit_eq fun k => by
    by_cases hk : k < b
    · exact testBit_natOfBits (fun i : Fin b => n.val.testBit i) ⟨k, hk⟩
    · have h1 : (natOfBits (fun i : Fin b => n.val.testBit i)).testBit k = false :=
        Nat.testBit_lt_two_pow ((natOfBits_lt _).trans_le (Nat.pow_le_pow_right two_pos (by omega)))
      have h2 : n.val.testBit k = false :=
        Nat.testBit_lt_two_pow (n.isLt.trans_le (Nat.pow_le_pow_right two_pos (by omega)))
      rw [h1, h2])
  right_inv x := funext fun i => testBit_natOfBits x i

private theorem exists_nat_hashSeedOfNat {b : ℕ} (hb : 1 ≤ b)
    (s : (Fin (b + b - 1) → Bool) × BitString b) :
    ∃ h < 2 ^ (3 * b - 1), hashSeedOfNat b h 0 = s := by
  let bits : BitString (3 * b - 1) := fun k =>
    if hk : k.val < b + b - 1 then s.1 ⟨k.val, hk⟩
    else s.2 ⟨k.val - (b + b - 1), by omega⟩
  refine ⟨natOfBits bits, natOfBits_lt bits, Prod.ext (funext fun t => ?_) (funext fun i => ?_)⟩
  · simp only [hashSeedOfNat, zero_add]
    have ht : t.val < 3 * b - 1 := by omega
    have hbit := testBit_natOfBits bits ⟨t.val, ht⟩
    simpa only [bits, t.isLt, ↓reduceDIte, Fin.eta] using hbit
  · simp only [hashSeedOfNat, zero_add]
    have hi : b + b - 1 + i.val < 3 * b - 1 := by omega
    have hnot : ¬ b + b - 1 + i.val < b + b - 1 := by omega
    have hbit := testBit_natOfBits bits ⟨b + b - 1 + i.val, hi⟩
    simpa only [bits, hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta] using hbit

end SeedFold

section Generator

variable {N : ℕ} (step : Fin N → Bool → Fin N)

/-- `2 ^ hs.length`-step walk driven by coin `0` of each generated block of `blockOfSeeds`. -/
@[expose] def walkOfSeeds (b : ℕ) (hs : List ℕ) (x : ℕ) (u : Fin N) : Fin N :=
  (List.range (2 ^ hs.length)).foldl (fun q r => step q ((blockOfSeeds b hs x r).testBit 0)) u

private theorem walkOfSeeds_nil (b x : ℕ) (u : Fin N) :
    walkOfSeeds step b [] x u = step u (x.testBit 0) := by
  simp only [walkOfSeeds, List.length_nil, pow_zero, List.range_one, List.foldl_cons,
    List.foldl_nil, blockOfSeeds, seedFold]

private theorem walkOfSeeds_cons (b h : ℕ) (hs : List ℕ) (x : ℕ) (u : Fin N) :
    walkOfSeeds step b (h :: hs) x u =
      walkOfSeeds step b hs (toeplitzHashNat b h 0 x) (walkOfSeeds step b hs x u) := by
  unfold walkOfSeeds
  rw [List.length_cons, pow_succ, mul_two, List.range_add, List.foldl_append, List.foldl_map]
  have h1 : (List.range (2 ^ hs.length)).foldl
      (fun q r => step q ((blockOfSeeds b (h :: hs) x r).testBit 0)) u =
      (List.range (2 ^ hs.length)).foldl
        (fun q r => step q ((blockOfSeeds b hs x r).testBit 0)) u :=
    List.foldl_ext _ _ _ fun q r hr => by
      rw [blockOfSeeds_cons_lt b h hs x r (List.mem_range.mp hr)]
  rw [h1]
  exact List.foldl_ext _ _ _ fun q r hr => by
    rw [blockOfSeeds_cons_add b h hs x r (List.mem_range.mp hr)]

/-- Number of `b`-bit seeds `x < 2 ^ b` whose generated walk moves `u` to `v`. -/
@[irreducible] def transCount (b : ℕ) (hs : List ℕ) (u v : Fin N) : ℕ :=
  ((List.range (2 ^ b)).filter fun x => decide (walkOfSeeds step b hs x u = v)).length

/-- Unfolding equation for `transCount`. -/
theorem transCount_eq (b : ℕ) (hs : List ℕ) (u v : Fin N) :
    transCount step b hs u v =
      ((List.range (2 ^ b)).filter fun x => decide (walkOfSeeds step b hs x u = v)).length := by
  unfold transCount
  rfl

theorem transCount_le_two_pow (b : ℕ) (hs : List ℕ) (u v : Fin N) :
    transCount step b hs u v ≤ 2 ^ b := by
  rw [transCount_eq]
  simpa only [List.length_range] using List.length_filter_le _ (List.range (2 ^ b))

/-- Empirical transition matrix of the generator with seed list `hs`. -/
@[expose] noncomputable def transMat (b : ℕ) (hs : List ℕ) (u v : Fin N) : ℝ :=
  (transCount step b hs u v : ℝ) / (2 : ℝ) ^ b

/-- Exact 1-step Markov transition matrix of `step`. -/
private noncomputable def stepMat (u v : Fin N) : ℝ :=
  ((if step u false = v then (1 : ℝ) else 0) + (if step u true = v then (1 : ℝ) else 0)) / 2

/-- Exact integer `ℓ¹` squaring discrepancy of extending `hs` by candidate seed `h`. -/
@[expose] def squaringErrNat (b : ℕ) (hs : List ℕ) (h : ℕ) : ℕ :=
  ∑ u : Fin N, ∑ v : Fin N,
    Nat.dist (2 ^ b * transCount step b (h :: hs) u v)
      (∑ w : Fin N, transCount step b hs u w * transCount step b hs w v)

private theorem transCount_eq_card_bitString {b : ℕ} (hs : List ℕ) (u v : Fin N) :
    transCount step b hs u v =
      (Finset.univ.filter fun x : BitString b =>
        walkOfSeeds step b hs (natOfBits x) u = v).card := by
  have hwalk (n : Fin (2 ^ b)) :
      walkOfSeeds step b hs (natOfBits (finBitEquiv b n)) u = walkOfSeeds step b hs n.val u := by
    have heq : natOfBits (finBitEquiv b n) = n.val :=
      congrArg Fin.val ((finBitEquiv b).left_inv n)
    rw [heq]
  have h1 : transCount step b hs u v =
      (Finset.univ.filter fun n : Fin (2 ^ b) => walkOfSeeds step b hs n.val u = v).card := by
    rw [transCount_eq]
    have hmap : (Finset.range (2 ^ b)).filter (fun x => walkOfSeeds step b hs x u = v) =
        (Finset.univ.filter fun n : Fin (2 ^ b) => walkOfSeeds step b hs n.val u = v).map
          Fin.valEmbedding := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply]
      exact ⟨fun ⟨hx, h⟩ => ⟨⟨x, hx⟩, h, rfl⟩, fun ⟨n, h, heq⟩ => heq ▸ ⟨n.isLt, h⟩⟩
    rw [← Finset.card_map Fin.valEmbedding, ← hmap]
    simp [Finset.card, Finset.filter_val, Finset.range_val, Multiset.range]
  rw [h1]
  refine Finset.card_bij (fun n _ => finBitEquiv b n) ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢
    rwa [hwalk n]
  · intro n₁ _ n₂ _ h
    exact (finBitEquiv b).injective h
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨(finBitEquiv b).symm x, ?_, (finBitEquiv b).apply_symm_apply x⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rwa [← hwalk, (finBitEquiv b).apply_symm_apply]

private theorem transMat_eq_dens {b : ℕ} (_hb : 1 ≤ b) (hs : List ℕ) (u v : Fin N) :
    transMat step b hs u v =
      ((Finset.univ.filter fun x : BitString b =>
        walkOfSeeds step b hs (natOfBits x) u = v).dens : ℝ) := by
  rw [transMat, transCount_eq_card_bitString step, Finset.dens, NNRat.cast_div,
    NNRat.cast_natCast, NNRat.cast_natCast, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  simp only [Nat.cast_pow, Nat.cast_ofNat]

private theorem transMat_nonneg (b : ℕ) (hs : List ℕ) (u v : Fin N) :
    0 ≤ transMat step b hs u v := by
  unfold transMat
  positivity

private theorem sum_transMat {b : ℕ} (hb : 1 ≤ b) (hs : List ℕ) (u : Fin N) :
    ∑ v : Fin N, transMat step b hs u v = 1 := by
  simp_rw [transMat_eq_dens step hb]
  rw [← Fintype.expect_const (a := (1 : ℝ)) (ι := BitString b)]
  simp only [← Fintype.expect_boole]
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_congr rfl fun x _ => ?_
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private theorem stepMat_nonneg (u v : Fin N) : 0 ≤ stepMat step u v := by
  unfold stepMat
  positivity

private theorem sum_stepMat (u : Fin N) : ∑ v : Fin N, stepMat step u v = 1 := by
  simp only [stepMat, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  norm_num

private theorem transMat_nil {b : ℕ} (hb : 1 ≤ b) (u v : Fin N) :
    transMat step b [] u v = stepMat step u v := by
  rw [transMat_eq_dens step hb, ← Fintype.expect_boole]
  have hwalk (x : BitString b) :
      walkOfSeeds step b [] (natOfBits x) u = step u (x ⟨0, hb⟩) := by
    rw [walkOfSeeds_nil]
    have hbit : (natOfBits x).testBit 0 = x ⟨0, hb⟩ := testBit_natOfBits x ⟨0, hb⟩
    rw [hbit]
  simp_rw [hwalk]
  -- Split off bit 0 from the remaining `b - 1` uniform bits.
  let e : BitString b ≃ Bool × BitString (b - 1) :=
    { toFun := fun x => (x ⟨0, hb⟩, fun i => x ⟨i.val + 1, by omega⟩)
      invFun := fun p j => if hj : j.val = 0 then p.1 else p.2 ⟨j.val - 1, by omega⟩
      left_inv := fun x => funext fun j => by
        by_cases hj : j.val = 0
        · simp only [hj, ↓reduceDIte]
          congr 1
          exact Fin.ext hj.symm
        · simp only [hj, ↓reduceDIte]
          congr 1
          refine Fin.ext ?_
          dsimp only
          omega
      right_inv := fun ⟨a, y⟩ => Prod.ext (by simp only [↓reduceDIte])
        (funext fun i => by simp only [Nat.add_one_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]) }
  rw [Fintype.expect_equiv e
    (fun x : BitString b => if step u (x ⟨0, hb⟩) = v then (1 : ℝ) else 0)
    (fun p : Bool × BitString (b - 1) => if step u p.1 = v then (1 : ℝ) else 0) (fun _ => rfl),
    Fintype.expect_prod_type]
  simp only [Fintype.expect_bool, stepMat]
  have hc (a : ℝ) : (𝔼 _i : BitString (b - 1), a) = a := Fintype.expect_const a
  by_cases hF : step u false = v <;> by_cases hT : step u true = v <;>
    simp only [hF, hT, ↓reduceIte, hc]

/-- Normalized integer squaring discrepancy equals the sum of entrywise matrix differences. -/
private theorem squaringErrNat_div_eq {b : ℕ} (hs : List ℕ) (h : ℕ) :
    (squaringErrNat step b hs h : ℝ) / ((2 : ℝ) ^ b) ^ 2 =
      ∑ u : Fin N, ∑ v : Fin N,
        |transMat step b (h :: hs) u v -
          ∑ w, transMat step b hs u w * transMat step b hs w v| := by
  have h2b_pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  unfold squaringErrNat
  simp only [Nat.cast_sum]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hdist (x y : ℕ) : (Nat.dist x y : ℝ) = |(x : ℝ) - (y : ℝ)| := by
    rcases le_total x y with hxy | hxy
    · rw [Nat.dist_eq_sub_of_le hxy, Nat.cast_sub hxy,
        abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hxy)), neg_sub]
    · rw [Nat.dist_eq_sub_of_le_right hxy, Nat.cast_sub hxy,
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hxy))]
  rw [hdist, ← abs_of_pos (pow_pos h2b_pos 2), ← abs_div]
  congr 1
  simp only [transMat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sum]
  rw [sub_div, sq]
  congr 1
  · field_simp
  · rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun w _ => ?_
    field_simp

/-- Expected row-`ℓ¹` squaring discrepancy over uniform Toeplitz seeds for a fixed row `u`. -/
private theorem expect_squaring_err_row_le {b : ℕ} (A : Fin N → Fin N → Finset (BitString b))
    (hAsum : ∀ u, ∑ w : Fin N, ((A u w).dens : ℝ) = 1) (u : Fin N) :
    𝔼 s : (Fin (b + b - 1) → Bool) × BitString b,
      ∑ v : Fin N,
        |∑ w : Fin N, ((Finset.univ.filter fun x : BitString b =>
            x ∈ A u w ∧ toeplitzHash s x ∈ A w v).dens : ℝ) -
          ∑ w : Fin N, ((A u w).dens : ℝ) * ((A w v).dens : ℝ)| ≤
      (N : ℝ) / √(Fintype.card (BitString b)) := by
  -- Row Cauchy–Schwarz: `∑_v √(dens(A w v)) ≤ √N` since rows sum to `1`.
  have hcs_row (w : Fin N) : ∑ v : Fin N, √((A w v).dens : ℝ) ≤ √(N : ℝ) := by
    have hcs := Real.sum_sqrt_mul_sqrt_le Finset.univ (fun _ : Fin N => zero_le_one)
      (fun v => (by positivity : (0 : ℝ) ≤ ((A w v).dens : ℝ)))
    simpa only [Real.sqrt_one, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, Fintype.card_fin, hAsum w] using hcs
  have hfilt (s : (Fin (b + b - 1) → Bool) × BitString b) (w v : Fin N) :
      (Finset.univ.filter fun x : BitString b => x ∈ A u w ∧ toeplitzHash s x ∈ A w v) =
        (A u w).filter (fun x => toeplitzHash s x ∈ A w v) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  -- Apply triangle inequality, pairwise-independent Toeplitz mixing, and Cauchy–Schwarz twice.
  calc 𝔼 s, ∑ v, |∑ w,
        ((Finset.univ.filter fun x => x ∈ A u w ∧ toeplitzHash s x ∈ A w v).dens : ℝ) -
        ∑ w, ((A u w).dens : ℝ) * ((A w v).dens : ℝ)|
      ≤ 𝔼 s, ∑ v, ∑ w, |(((A u w).filter (fun x => toeplitzHash s x ∈ A w v)).dens : ℝ) -
          ((A u w).dens : ℝ) * ((A w v).dens : ℝ)| := by
        refine Finset.expect_le_expect fun s _ => Finset.sum_le_sum fun v _ => ?_
        rw [← Finset.sum_sub_distrib]
        simp_rw [hfilt s]
        exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ w, ∑ v, 𝔼 s, |(((A u w).filter (fun x => toeplitzHash s x ∈ A w v)).dens : ℝ) -
          ((A u w).dens : ℝ) * ((A w v).dens : ℝ)| := by
        simp only [Finset.expect_sum_comm]
        exact Finset.sum_comm
    _ ≤ ∑ w, ∑ v, √(((A u w).dens : ℝ) * ((A w v).dens : ℝ) / Fintype.card (BitString b)) :=
        Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun v _ =>
          isPairwiseIndependentHash_toeplitzHash_bool.expect_abs_dens_filter_apply_mem_sub_le
            (A u w) (A w v)
    _ = (∑ w, √((A u w).dens : ℝ) * ∑ v, √((A w v).dens : ℝ)) /
          √(Fintype.card (BitString b)) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
    _ ≤ (∑ w, √((A u w).dens : ℝ) * √(N : ℝ)) / √(Fintype.card (BitString b)) := by
        gcongr with w _
        exact hcs_row w
    _ ≤ (√(N : ℝ) * √(N : ℝ)) / √(Fintype.card (BitString b)) := by
        rw [← Finset.sum_mul]
        gcongr
        exact hcs_row u
    _ = (N : ℝ) / √(Fintype.card (BitString b)) := by rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]

/-- `walkOfSeeds` at `(h :: hs)` splits through `toeplitzHash s x` when
`hashSeedOfNat b h 0 = s`. -/
private theorem walkOfSeeds_cons_natOfBits {b : ℕ} (hb : 1 ≤ b)
    (hs : List ℕ) {s : (Fin (b + b - 1) → Bool) × BitString b} {h : ℕ}
    (hh_eq : hashSeedOfNat b h 0 = s) (x : BitString b) (u : Fin N) :
    walkOfSeeds step b (h :: hs) (natOfBits x) u =
      walkOfSeeds step b hs (natOfBits (toeplitzHash s x))
        (walkOfSeeds step b hs (natOfBits x) u) := by
  rw [walkOfSeeds_cons]
  have hlow : ∀ i : Fin b,
      (toeplitzHashNat b h 0 (natOfBits x)).testBit i =
        (natOfBits (toeplitzHash s x)).testBit i := fun i => by
    rw [testBit_toeplitzHashNat, testBit_natOfBits, hh_eq]
    congr 1
    funext j
    exact testBit_natOfBits x j
  have hlow_blk : ∀ (l : List ℕ) (k y₁ y₂ r : ℕ),
      (∀ i : Fin b, y₁.testBit i = y₂.testBit i) →
      ∀ i : Fin b,
        ((seedFold b r l k y₁).2).testBit i = ((seedFold b r l k y₂).2).testBit i := by
    intro l
    induction l with
    | nil =>
      intro _ _ _ _ hy i
      exact hy i
    | cons h' l ih =>
      intro k y₁ y₂ r hy
      simp only [seedFold, List.foldl_cons]
      split_ifs
      · refine ih (k - 1) _ _ r fun i => ?_
        have hbits_eq : (fun j : Fin b => y₁.testBit j) = (fun j : Fin b => y₂.testBit j) :=
          funext hy
        rw [testBit_toeplitzHashNat, testBit_toeplitzHashNat, hbits_eq]
      · exact ih (k - 1) y₁ y₂ r hy
  unfold walkOfSeeds
  exact List.foldl_ext _ _ _ fun q r _ => by
    unfold blockOfSeeds
    rw [hlow_blk hs hs.length _ _ r hlow ⟨0, hb⟩]

/-- **Per-level deterministic hash existence (Nisan 1994)**: for even block width `b = 2 * half`
(`1 ≤ half`), there exists a packed Toeplitz seed `h < 2 ^ (3 * b - 1)` whose exact total `ℓ¹`
squaring discrepancy over all `(u, v) ∈ (Fin N)²` is at most `N² / 2 ^ half`. -/
theorem exists_lt_two_pow_squaringErrNat_le {half : ℕ} (hhalf : 1 ≤ half) (hs : List ℕ) :
    ∃ h < 2 ^ (3 * (2 * half) - 1),
      (squaringErrNat step (2 * half) hs h : ℝ) / ((2 : ℝ) ^ (2 * half)) ^ 2 ≤
        (N : ℝ) ^ 2 / (2 : ℝ) ^ half := by
  set b := 2 * half
  have hb : 1 ≤ b := by omega
  let A (u v : Fin N) : Finset (BitString b) :=
    Finset.univ.filter fun x => walkOfSeeds step b hs (natOfBits x) u = v
  have hAdens (u v : Fin N) : ((A u v).dens : ℝ) = transMat step b hs u v :=
    (transMat_eq_dens step hb hs u v).symm
  have hAsum (u : Fin N) : ∑ w : Fin N, ((A u w).dens : ℝ) = 1 := by
    simp_rw [hAdens]
    exact sum_transMat step hb hs u
  -- Bound the expected total `ℓ¹` squaring discrepancy over uniform Toeplitz seeds.
  let errOfSeed (s : (Fin (b + b - 1) → Bool) × BitString b) : ℝ :=
    ∑ u : Fin N, ∑ v : Fin N,
      |∑ w : Fin N, ((Finset.univ.filter fun x : BitString b =>
          x ∈ A u w ∧ toeplitzHash s x ∈ A w v).dens : ℝ) -
        ∑ w : Fin N, ((A u w).dens : ℝ) * ((A w v).dens : ℝ)|
  have hexp_tot : 𝔼 s : (Fin (b + b - 1) → Bool) × BitString b, errOfSeed s ≤
      (N : ℝ) ^ 2 / (2 : ℝ) ^ half := by
    have hsqrt : √(Fintype.card (BitString b) : ℝ) = (2 : ℝ) ^ half := by
      have hsq : (2 : ℝ) ^ b = ((2 : ℝ) ^ half) ^ 2 := by
        dsimp only [b]
        rw [mul_comm 2 half, pow_mul]
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, hsq]
      exact Real.sqrt_sq (by positivity)
    calc 𝔼 s, errOfSeed s
        = ∑ u : Fin N, 𝔼 s, ∑ v : Fin N,
            |∑ w, ((Finset.univ.filter fun x => x ∈ A u w ∧ toeplitzHash s x ∈ A w v).dens : ℝ) -
              ∑ w, ((A u w).dens : ℝ) * ((A w v).dens : ℝ)| := Finset.expect_sum_comm _ _ _
      _ ≤ ∑ _u : Fin N, (N : ℝ) / √(Fintype.card (BitString b)) :=
          Finset.sum_le_sum fun u _ => expect_squaring_err_row_le A hAsum u
      _ = (N : ℝ) ^ 2 / (2 : ℝ) ^ half := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsqrt, sq,
            mul_div_assoc]
  -- Pick a seed achieving at most the expectation and pack it as a natural `h < 2 ^ (3 * b - 1)`.
  obtain ⟨s, -, hs_le⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty hexp_tot
  obtain ⟨h, hh_lt, hh_eq⟩ := exists_nat_hashSeedOfNat hb s
  refine ⟨h, hh_lt, (le_of_eq ?_).trans hs_le⟩
  have hcons_dens (u v : Fin N) :
      transMat step b (h :: hs) u v =
        ∑ w : Fin N, ((Finset.univ.filter fun x : BitString b =>
          x ∈ A u w ∧ toeplitzHash s x ∈ A w v).dens : ℝ) := by
    rw [transMat_eq_dens step hb]
    simp only [← Fintype.expect_boole]
    rw [← Finset.expect_sum_comm]
    refine Finset.expect_congr rfl fun x _ => ?_
    rw [walkOfSeeds_cons_natOfBits step hb hs hh_eq x u]
    simp [A, ite_and]
  rw [squaringErrNat_div_eq]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [hcons_dens u v]
  simp_rw [hAdens]

/-- Row-`ℓ¹` telescoping for stochastic matrices: squaring doubles the row-`ℓ¹` error. -/
private theorem rowL1_sq_sub_le (A B : Fin N → Fin N → ℝ)
    (hA0 : ∀ u v, 0 ≤ A u v) (hA1 : ∀ u, ∑ v, A u v = 1)
    (hB0 : ∀ u v, 0 ≤ B u v) (hB1 : ∀ u, ∑ v, B u v = 1)
    {δ : ℝ} (hδ : ∀ u, ∑ v, |A u v - B u v| ≤ δ) (u : Fin N) :
    ∑ v, |∑ w, A u w * A w v - ∑ w, B u w * B w v| ≤ 2 * δ := by
  have hsplit (v : Fin N) :
      ∑ w, A u w * A w v - ∑ w, B u w * B w v =
        ∑ w, (A u w - B u w) * A w v + ∑ w, B u w * (A w v - B w v) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  calc ∑ v, |∑ w, A u w * A w v - ∑ w, B u w * B w v|
      ≤ ∑ v, (∑ w, |A u w - B u w| * A w v + ∑ w, B u w * |A w v - B w v|) := by
        refine Finset.sum_le_sum fun v _ => ?_
        rw [hsplit v]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
            (Finset.sum_congr rfl fun w _ => by rw [abs_mul, abs_of_nonneg (hA0 w v)])
        · exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
            (Finset.sum_congr rfl fun w _ => by rw [abs_mul, abs_of_nonneg (hB0 u w)])
    _ = (∑ w, |A u w - B u w| * ∑ v, A w v) + (∑ w, B u w * ∑ v, |A w v - B w v|) := by
        rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (f := fun v w => B u w * _)]
        congr 1
        · exact Finset.sum_congr rfl fun w _ => (Finset.mul_sum ..).symm
        · exact Finset.sum_congr rfl fun w _ => (Finset.mul_sum ..).symm
    _ ≤ δ + δ := by
        refine add_le_add ?_ ?_
        · simp_rw [hA1, mul_one]
          exact hδ u
        · calc ∑ w, B u w * ∑ v, |A w v - B w v|
              ≤ ∑ w, B u w * δ := Finset.sum_le_sum fun w _ =>
                mul_le_mul_of_nonneg_left (hδ w) (hB0 u w)
            _ = δ := by rw [← Finset.sum_mul, hB1 u, one_mul]
    _ = 2 * δ := by ring

/-- Exact `t`-step walk probability matrix `stepMatPow step t u v`. -/
noncomputable def stepMatPow : ℕ → Fin N → Fin N → ℝ
  | 0, u, v => if u = v then 1 else 0
  | t + 1, u, v => ∑ w, stepMatPow t u w * stepMat step w v

private theorem stepMatPow_add (a b : ℕ) (u v : Fin N) :
    stepMatPow step (a + b) u v = ∑ w, stepMatPow step a u w * stepMatPow step b w v := by
  induction b generalizing v with
  | zero => simp [stepMatPow]
  | succ b ih =>
    rw [← Nat.add_assoc, stepMatPow]
    simp_rw [ih, stepMatPow, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z _ => mul_assoc ..

private theorem stepMatPow_nonneg (t : ℕ) (u v : Fin N) :
    0 ≤ stepMatPow step t u v := by
  induction t generalizing v with
  | zero =>
    simp only [stepMatPow]
    positivity
  | succ t ih =>
    exact Finset.sum_nonneg fun w _ => mul_nonneg (ih w) (stepMat_nonneg step w v)

private theorem sum_stepMatPow (t : ℕ) (u : Fin N) :
    ∑ v, stepMatPow step t u v = 1 := by
  induction t with
  | zero => simp [stepMatPow]
  | succ t ih =>
    simp_rw [stepMatPow]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_stepMat, mul_one]
    exact ih

private theorem stepMatPow_one (u v : Fin N) :
    stepMatPow step 1 u v = stepMat step u v := by
  simp [stepMatPow]

/-- Inductive `ℓ¹` telescoping across a sequence of good seeds `hs`. -/
theorem rowL1_transMat_sub_stepMatPow_le {b : ℕ} (hb : 1 ≤ b) {ε : ℝ} :
    ∀ hs : List ℕ,
      (∀ (j : ℕ) (hj : j < hs.length),
        (squaringErrNat step b (hs.drop (j + 1)) hs[j] : ℝ) / ((2 : ℝ) ^ b) ^ 2 ≤ ε) →
      ∀ u : Fin N, ∑ v : Fin N,
        |transMat step b hs u v - stepMatPow step (2 ^ hs.length) u v| ≤
          ((2 : ℝ) ^ hs.length - 1) * ε
  | [], _, u => by
    simp [stepMatPow_one, transMat_nil step hb]
  | h :: hs, hgood, u => by
    -- Extract the induction hypothesis on the tail `hs` and the level-0 squaring error on `h`.
    have htail : ∀ (j : ℕ) (hj : j < hs.length),
        (squaringErrNat step b (hs.drop (j + 1)) hs[j] : ℝ) / ((2 : ℝ) ^ b) ^ 2 ≤ ε := by
      intro j hj
      simpa only [List.drop_succ_cons, List.getElem_cons_succ] using
        hgood (j + 1) (Nat.succ_lt_succ hj)
    have hih := rowL1_transMat_sub_stepMatPow_le hb hs htail
    have hhead : (squaringErrNat step b hs h : ℝ) / ((2 : ℝ) ^ b) ^ 2 ≤ ε := by
      simpa only [List.drop_succ_cons, List.drop_zero, List.getElem_cons_zero] using
        hgood 0 (Nat.succ_pos _)
    have hhead_row : ∑ v : Fin N,
        |transMat step b (h :: hs) u v -
          ∑ w, transMat step b hs u w * transMat step b hs w v| ≤ ε := by
      calc ∑ v, |transMat step b (h :: hs) u v -
              ∑ w, transMat step b hs u w * transMat step b hs w v|
          ≤ ∑ u', ∑ v, |transMat step b (h :: hs) u' v -
              ∑ w, transMat step b hs u' w * transMat step b hs w v| :=
            Finset.single_le_sum
              (f := fun u' => ∑ v, |transMat step b (h :: hs) u' v -
                ∑ w, transMat step b hs u' w * transMat step b hs w v|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ u)
        _ = (squaringErrNat step b hs h : ℝ) / ((2 : ℝ) ^ b) ^ 2 :=
            (squaringErrNat_div_eq step hs h).symm
        _ ≤ ε := hhead
    -- Combine the single-level squaring error with the doubled inductive error.
    have hsq := rowL1_sq_sub_le (transMat step b hs) (stepMatPow step (2 ^ hs.length))
      (transMat_nonneg step b hs) (sum_transMat step hb hs)
      (stepMatPow_nonneg step _) (sum_stepMatPow step _) hih u
    have hpow_nat : 2 ^ (h :: hs).length = 2 ^ hs.length + 2 ^ hs.length := by
      rw [List.length_cons, pow_succ, mul_two]
    rw [hpow_nat]
    calc ∑ v, |transMat step b (h :: hs) u v - stepMatPow step (2 ^ hs.length + 2 ^ hs.length) u v|
        ≤ ∑ v, |transMat step b (h :: hs) u v -
              ∑ w, transMat step b hs u w * transMat step b hs w v| +
          ∑ v, |∑ w, transMat step b hs u w * transMat step b hs w v -
              ∑ w, stepMatPow step (2 ^ hs.length) u w * stepMatPow step (2 ^ hs.length) w v| := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun v _ => ?_
          rw [stepMatPow_add]
          exact abs_sub_le _ _ _
      _ ≤ ε + 2 * (((2 : ℝ) ^ hs.length - 1) * ε) := add_le_add hhead_row hsq
      _ = ((2 : ℝ) ^ (h :: hs).length - 1) * ε := by
          rw [List.length_cons, pow_succ]
          ring

/-- Inductive counting step for `stepMatPow_eq_card_coins` via splitting the last coin. -/
private theorem card_foldl_succ_eq_sum (t : ℕ) (u v : Fin N) :
    (Finset.univ.filter fun cs : Fin (t + 1) → Bool => (List.ofFn cs).foldl step u = v).card =
      ∑ w : Fin N,
        (Finset.univ.filter fun cs : Fin t → Bool => (List.ofFn cs).foldl step u = w).card *
          ((if step w false = v then 1 else 0) + (if step w true = v then 1 else 0)) := by
  have hstep (cs : Fin t → Bool) (b : Bool) :
      (List.ofFn (Fin.snoc cs b)).foldl step u = step ((List.ofFn cs).foldl step u) b := by
    rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append, List.foldl_cons,
      List.foldl_nil, Fin.snoc_last]
    simp only [Fin.snoc_castSucc]
  -- Biject `(t + 1)`-coin strings reaching `v` with pairs `(prefix, lastCoin)`.
  have hbij : (Finset.univ.filter fun cs : Fin (t + 1) → Bool =>
      (List.ofFn cs).foldl step u = v).card =
      ((Finset.univ : Finset (Fin t → Bool)).biUnion fun cs =>
        ((Finset.univ : Finset Bool).filter (fun b => step ((List.ofFn cs).foldl step u) b = v)).map
          ⟨fun b => (cs, b), fun _ _ h => (Prod.mk.inj h).2⟩).card := by
    refine Finset.card_bij (fun cs _ => (Fin.init cs, cs (Fin.last t))) ?_ ?_ ?_
    · intro cs hcs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map] at hcs ⊢
      refine ⟨Fin.init cs, cs (Fin.last t), ?_, rfl⟩
      have := hstep (Fin.init cs) (cs (Fin.last t))
      rw [Fin.snoc_init_self] at this
      rwa [← this]
    · intro a _ b _ h
      have h1 := (Prod.mk.inj h).1
      have h2 := (Prod.mk.inj h).2
      rw [← Fin.snoc_init_self a, ← Fin.snoc_init_self b, h1, h2]
    · rintro ⟨cs, b⟩ hp
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_map, Finset.mem_filter,
        true_and] at hp
      obtain ⟨_, _, hb', rfl, rfl⟩ := hp
      exact ⟨Fin.snoc cs b, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, hstep, hb'],
        Prod.ext (by simp [Fin.init_snoc]) (by simp [Fin.snoc_last])⟩
  -- Group the disjoint union by the intermediate state `w = (List.ofFn cs).foldl step u`.
  rw [hbij, Finset.card_biUnion (fun x _ y _ hxy => Finset.disjoint_left.mpr fun p hx hy => by
    simp only [Finset.mem_map] at hx hy
    obtain ⟨_, _, rfl⟩ := hx
    obtain ⟨_, _, h⟩ := hy
    exact hxy (Prod.mk.inj h).1.symm)]
  simp_rw [Finset.card_map, Finset.card_filter, Fintype.sum_bool,
    add_comm (if step _ true = v then 1 else 0)]
  have hf (cs : Fin t → Bool) :
      ((if step ((List.ofFn cs).foldl step u) false = v then 1 else 0) +
        (if step ((List.ofFn cs).foldl step u) true = v then 1 else 0)) =
      ∑ w : Fin N, if (List.ofFn cs).foldl step u = w then
        ((if step w false = v then 1 else 0) + (if step w true = v then 1 else 0)) else 0 := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp_rw [hf]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Finset.card_filter]

private theorem stepMatPow_eq_card_coins (t : ℕ) (u v : Fin N) :
    stepMatPow step t u v =
      ((Finset.univ.filter fun cs : Fin t → Bool =>
        (List.ofFn cs).foldl step u = v).card : ℝ) / (2 : ℝ) ^ t := by
  induction t generalizing v with
  | zero =>
    simp only [stepMatPow, pow_zero, div_one]
    have hcard : (Finset.univ.filter fun cs : Fin 0 → Bool =>
        (List.ofFn cs).foldl step u = v).card = if u = v then 1 else 0 := by
      simp only [List.ofFn_zero, List.foldl_nil]
      split_ifs with h
      · simp only [h, Finset.filter_true, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          pow_zero]
      · simp only [h, Finset.filter_false, Finset.card_empty]
    rw [hcard]
    split_ifs <;> simp
  | succ t ih =>
    rw [stepMatPow]
    simp_rw [ih, stepMat]
    have hsplit : ((Finset.univ.filter fun cs : Fin (t + 1) → Bool =>
        (List.ofFn cs).foldl step u = v).card : ℝ) =
        ∑ w : Fin N,
          ((Finset.univ.filter fun cs : Fin t → Bool => (List.ofFn cs).foldl step u = w).card : ℝ) *
            ((if step w false = v then (1 : ℝ) else 0) +
              (if step w true = v then (1 : ℝ) else 0)) := by
      exact_mod_cast card_foldl_succ_eq_sum step t u v
    rw [hsplit, pow_succ, Finset.sum_div]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring

end Generator

/-! ### 2. Compact coin successor and acceptance probability equivalence -/

section CoinStep

open MultiTapePTM.ConfigurationGraph

variable {k : ℕ} {State : Type} [Fintype State]

/-- Total 1-step transition on `Fin (vertexBound (radix D w.length))` for input `w`. -/
@[expose] noncomputable def compactCoinStep (M : MultiTapePTM k Bool State) (D : ℕ) (w : List Bool)
    (u : Fin (vertexBound (k := k) (radix D w.length))) (bit : Bool) :
    Fin (vertexBound (k := k) (radix D w.length)) :=
  ⟨coinSuccID M (radix D w.length) w.length u.val
      w[queryIndex (k := k) (radix D w.length) u.val]? bit,
    coinSuccID_lt M (radix_pos D w.length) _ _ _ _⟩

/-- Initial configuration vertex inside `Fin (vertexBound (radix (radixExponent State c) w.length))`
for a space-bounded machine `M`. -/
@[expose] noncomputable def compactStartVertex (M : MultiTapePTM k Bool State) (c : ℕ)
    {w : List Bool} (hs : M.toNTM.RunsInSpace w (c * (Nat.log2 w.length + 1))) :
    Fin (vertexBound (k := k) (radix (radixExponent State c) w.length)) :=
  ⟨startID M.toNTM (radix (radixExponent State c) w.length), by
    rw [← vertexID_init M.toNTM (radix (radixExponent State c) w.length) w]
    exact vertexID_lt (fits_of_runsInSpace c hs .refl)⟩

private theorem foldl_compactCoinStep_eq_vertexID (M : MultiTapePTM k Bool State) (c : ℕ)
    {w : List Bool} (hs : M.toNTM.RunsInSpace w (c * (Nat.log2 w.length + 1)))
    (cs : List Bool) :
    (cs.foldl (compactCoinStep M (radixExponent State c) w) (compactStartVertex M c hs)).val =
      vertexID (radix (radixExponent State c) w.length)
        (cs.foldl M.viewCoinStep (M.toNTM.initView w)) := by
  set D := radixExponent State c
  let B := radix D w.length
  suffices ∀ (l : List Bool) (v : FiniteCfg k Bool State)
      (hreach : Relation.ReflTransGen M.toNTM.ViewStep (M.toNTM.initView w) v),
      (l.foldl (compactCoinStep M D w)
        ⟨vertexID B v, vertexID_lt (fits_of_runsInSpace c hs hreach)⟩).val =
        vertexID B (l.foldl M.viewCoinStep v) by
    have h0 := this cs (M.toNTM.initView w) .refl
    have hu : compactStartVertex M c hs =
        ⟨vertexID B (M.toNTM.initView w), vertexID_lt (fits_of_runsInSpace c hs .refl)⟩ :=
      Fin.ext (vertexID_init M.toNTM B w).symm
    rw [hu]
    exact h0
  intro l
  induction l with
  | nil =>
    intro _ _
    rfl
  | cons bit l ih =>
    intro v hreach
    have hreach' : Relation.ReflTransGen M.toNTM.ViewStep (M.toNTM.initView w)
        (M.viewCoinStep v bit) :=
      hreach.tail (M.viewStep_toNTM_iff.mpr ⟨bit, rfl⟩)
    have hfitA := fits_of_runsInSpace c hs hreach
    have hfitB := fits_of_runsInSpace c hs hreach'
    have hinput : v.input = w := input_of_reachable hreach
    have hstep_eq : compactCoinStep M D w
        ⟨vertexID B v, vertexID_lt hfitA⟩ bit =
        ⟨vertexID B (M.viewCoinStep v bit), vertexID_lt hfitB⟩ := by
      apply Fin.ext
      change coinSuccID M B w.length (vertexID B v)
        w[queryIndex (k := k) B (vertexID B v)]? bit = _
      cases hinput
      exact coinSuccID_vertexID M bit hfitA hfitB
    simp only [List.foldl_cons, hstep_eq]
    exact ih (M.viewCoinStep v bit) hreach'

/-- Fiber-sum identity: summing fiber cardinalities over `P v` counts `x` with `P (f x)`. -/
private theorem sum_filter_eq_card_filter_comp {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (f : α → β) (P : β → Bool) :
    ∑ v : β, (if P v = true then (Finset.univ.filter fun x : α => f x = v).card else 0) =
      (Finset.univ.filter fun x : α => P (f x) = true).card := by
  simp_rw [Finset.card_filter]
  have hite (v : β) :
      (if P v = true then ∑ x : α, if f x = v then 1 else 0 else 0) =
        ∑ x : α, if f x = v ∧ P v = true then 1 else 0 := by
    split_ifs with hb
    · simp only [hb, and_true]
    · simp [hb]
  simp_rw [hite]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [ite_and, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

omit [Fintype State] in
/-- Any coin replay from `initView w` stays reachable under `M.toNTM.ViewStep`. -/
private theorem foldl_viewCoinStep_reachable (M : MultiTapePTM k Bool State) (w l : List Bool) :
    Relation.ReflTransGen M.toNTM.ViewStep (M.toNTM.initView w)
      (l.foldl M.viewCoinStep (M.toNTM.initView w)) := by
  suffices ∀ (l' : List Bool) (v : FiniteCfg k Bool State),
      Relation.ReflTransGen M.toNTM.ViewStep (M.toNTM.initView w) v →
      Relation.ReflTransGen M.toNTM.ViewStep (M.toNTM.initView w) (l'.foldl M.viewCoinStep v) from
    this l _ .refl
  intro l'
  induction l' with
  | nil =>
    intro _ hv
    exact hv
  | cons b' t' iht =>
    intro v hv
    exact iht _ (hv.tail (M.viewStep_toNTM_iff.mpr ⟨b', rfl⟩))

/-- The exact `t`-step Markov probability of landing on an accepting compact vertex equals
`M.acceptCoins w t / 2 ^ t`. -/
theorem sum_bad_stepMatPow_eq_acceptCoins_div (M : MultiTapePTM k Bool State) (c : ℕ)
    {w : List Bool} (hs : M.toNTM.RunsInSpace w (c * (Nat.log2 w.length + 1))) (t : ℕ) :
    ∑ v : Fin (vertexBound (k := k) (radix (radixExponent State c) w.length)),
        (if bad (k := k) (State := State) (radix (radixExponent State c) w.length) w.length v.val =
            true then
          stepMatPow (compactCoinStep M (radixExponent State c) w) t
            (compactStartVertex M c hs) v else 0) =
      (M.acceptCoins w t : ℝ) / (2 : ℝ) ^ t := by
  classical
  set D := radixExponent State c
  let B := radix D w.length
  let u₀ := compactStartVertex M c hs
  simp_rw [stepMatPow_eq_card_coins]
  -- Count accepting `t`-coin strings by grouping them over final compact vertices `v`.
  have hsum_nat :
      ∑ v : Fin (vertexBound (k := k) B),
        (if bad (k := k) (State := State) B w.length v.val = true then
          (Finset.univ.filter fun cs : Fin t → Bool =>
            (List.ofFn cs).foldl (compactCoinStep M D w) u₀ = v).card else 0) =
      M.acceptCoins w t := by
    rw [MultiTapePTM.acceptCoins,
      sum_filter_eq_card_filter_comp (fun cs : Fin t → Bool =>
        (List.ofFn cs).foldl (compactCoinStep M D w) u₀)
        (fun v => bad (k := k) (State := State) B w.length v.val)]
    refine congrArg Finset.card (Finset.filter_congr fun cs _ => ?_)
    rw [foldl_compactCoinStep_eq_vertexID M c hs (List.ofFn cs)]
    have hreach := foldl_viewCoinStep_reachable M w (List.ofFn cs)
    have hfit := fits_of_runsInSpace c hs hreach
    have hlen : ((List.ofFn cs).foldl M.viewCoinStep (M.toNTM.initView w)).input.length =
        w.length := congrArg List.length (input_of_reachable hreach)
    have hbad := bad_vertexID hfit
    rw [hlen] at hbad
    rw [hbad]
    exact (MultiTapePTM.stepCoins_accepts_iff_foldl_viewCoinStep (machine := M)
      (input := w) (coins := List.ofFn cs)).symm
  -- Pull the common denominator `2 ^ t` outside the sum over `v`.
  have hcast :
      (∑ v : Fin (vertexBound (k := k) B),
        (if bad (k := k) (State := State) B w.length v.val = true then
          ((Finset.univ.filter fun cs : Fin t → Bool =>
            (List.ofFn cs).foldl (compactCoinStep M D w) u₀ = v).card : ℝ) / (2 : ℝ) ^ t
        else 0)) =
      ((∑ v : Fin (vertexBound (k := k) B),
        (if bad (k := k) (State := State) B w.length v.val = true then
          (Finset.univ.filter fun cs : Fin t → Bool =>
            (List.ofFn cs).foldl (compactCoinStep M D w) u₀ = v).card else 0) : ℕ) : ℝ) /
        (2 : ℝ) ^ t := by
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
  rw [hcast, hsum_nat]

end CoinStep

end Cslib.Complexity.NisanSC
