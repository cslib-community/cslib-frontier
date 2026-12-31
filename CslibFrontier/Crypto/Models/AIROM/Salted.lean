/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted Random Oracle Preimage and OWF Inversion in `AI-ROM`

This module extends `CslibFrontier.Crypto.Models.AIROM` with salted random-target preimage search
and salted one-way function (OWF) inversion over oracle domain `K x D -> R`, where a salt `k : K`
is sampled uniformly at random online and supplied to the online adversary alongside the challenge
(so offline preprocessing sees the entire oracle `K x D -> R`, while the challenge salt `k` is
unknown during preprocessing).

## Model

* A salted `AI-ROM` adversary `AIROMAdversary (K x D) R S (K x R) D` compresses the full salted
  oracle `H : K x D -> R` into `S` advice bits `sigma`, then receives `(sigma, k, y)` online and
  makes at most `T` queries across all salts `K x D` (cross-salt queries are permitted).
* Against a `P`-bit-fixing oracle `O : BitFixingOracle (K x D) R P`, the slice
  `O.sliceFixed k : Finset D` collects the fixed input coordinates with salt `k`. Because the slices
  partition `O.fixed`, their sizes satisfy `sum_k |O.sliceFixed k| = |O.fixed| <= P`, so the
  average number of fixed points per salt is at most `P / |K|`.

## Main definitions

* `Cslib.Crypto.AIROM.saltedRoPreimageExp`, `Cslib.Crypto.AIROM.saltedRoInvertExp`: salted
  random-target preimage search and salted OWF inversion experiments over `K x D -> R`.
* `Cslib.Crypto.AIROM.saltedRoPreimageGame`, `Cslib.Crypto.AIROM.saltedRoInvertGame`: the
  corresponding `AI-ROM` games.
* `Cslib.Crypto.AIROM.BitFixingOracle.sliceFixed`: fixed domain points inside salt slice `{k} x D`.
* `Cslib.Crypto.AIROM.liftUnitSaltAdversary`: embeds an unsalted `AIROMAdversary` into `K = Unit`.
* `Cslib.Crypto.AIROM.saltedFullTableAdversary`: zero-query full-table salted inverter whenever
  `Fintype.card (K x R -> D) <= 2 ^ S`.

## Main results

* `Cslib.Crypto.AIROM.bfrom_saltedRoPreimage_slice_le`,
  `Cslib.Crypto.AIROM.bfrom_saltedRoPreimage_le`: per-salt and uniform-salt `(P, T)`-`BF-ROM`
  preimage bounds `(|O.sliceFixed k| + T + 1) / |R|` and `(P / |K| + T + 1) / |R|`.
* `Cslib.Crypto.AIROM.bfrom_saltedRoInvert_slice_le`,
  `Cslib.Crypto.AIROM.bfrom_saltedRoInvert_le`: per-salt and uniform-salt `(P, T)`-`BF-ROM` OWF
  inversion bounds `(|O.sliceFixed k| + T + 1) / |D| + (|O.sliceFixed k| + T + 1) / |R|` and
  `(P / |K| + T + 1) / |D| + (P / |K| + T + 1) / |R|`.
* `Cslib.Crypto.AIROM.airom_saltedRoPreimage_le`,
  `Cslib.Crypto.AIROM.airom_saltedRoPreimage_le_two`,
  `Cslib.Crypto.AIROM.airom_saltedRoPreimage_le_defeat`: concrete `(S, T)`-`AI-ROM` salted
  preimage bounds, including the preprocessing-defeat bound `4 * (T + 2) / |R| + 2 ^ (-slack)`
  when `S + slack <= |K|`.
* `Cslib.Crypto.AIROM.airom_saltedRoInvert_le`,
  `Cslib.Crypto.AIROM.airom_saltedRoInvert_le_two`,
  `Cslib.Crypto.AIROM.airom_saltedRoInvert_le_defeat`: concrete `(S, T)`-`AI-ROM` salted OWF
  inversion bounds, including `4 * ((T + 2) / |D| + (T + 2) / |R|) + 2 ^ (-slack)` when
  `S + slack <= |K|`.
* `Cslib.Crypto.AIROM.saltedRoPreimage_bound_lt_unsalted`,
  `Cslib.Crypto.AIROM.saltedRoInvert_bound_lt_unsalted`: strict improvement over the unsalted
  `BF-ROM` bounds whenever `2 <= |K|` and `1 <= P`.
* `Cslib.Crypto.AIROM.negligible_airom_saltedRoPreimage`,
  `Cslib.Crypto.AIROM.negligible_airom_saltedRoInvert`: asymptotic `Negligible` lifts for
  polynomially bounded online query count `T` and salt size `S n + (n + 1) <= |K n|`.
* `Cslib.Crypto.AIROM.saltedRoPreimageGame_liftUnitSalt`,
  `Cslib.Crypto.AIROM.saltedRoInvertGame_liftUnitSalt`,
  `Cslib.Crypto.AIROM.succProbability_saltedRoInvertGame_fullTable`: sharpness witnesses at
  `K = Unit` and at full salted-table advice `|K x R -> D| <= 2 ^ S`.

## References

* [S. Coretti, Y. Dodis, S. Guo, J. P. Steinberger, *Random Oracles and
  Non-Uniformity*][CorettiDodisGuoSteinberger2018] (background on salting defeating preprocessing;
  locator not verified)
-/

public section

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Salted Experiments, Games, and Bit-Fixing Slices -/

/-- Salted random-target preimage search experiment over oracle `K x D -> R`: sample a uniform
salt `k <- $t K` and target `y <- $t R`, run `x' <- B (k, y)`, query `H (k, x')`, and accept
iff `H (k, x') = y`. -/
@[expose] noncomputable def saltedRoPreimageExp {K D R : Type}
    [Fintype K] [Nonempty K] [Fintype R] [Nonempty R] [DecidableEq R]
    (B : K × R → ProbOracleComp (fun _ : K × D => R) D) :
    ProbOracleComp (fun _ : K × D => R) Bool := do
  let k ← ProbOracleComp.sample ($ᵗ K)
  let y ← ProbOracleComp.sample ($ᵗ R)
  let x' ← B (k, y)
  let y' ← ProbOracleComp.query (k, x')
  return decide (y' = y)

/-- Salted random-oracle OWF inversion experiment over oracle `K x D -> R`: sample a uniform salt
`k <- $t K` and input `x <- $t D`, compute `y := H (k, x)`, run `x' <- B (k, y)`, query
`H (k, x')`, and accept iff `H (k, x') = y`. -/
@[expose] noncomputable def saltedRoInvertExp {K D R : Type}
    [Fintype K] [Nonempty K] [Fintype D] [Nonempty D] [DecidableEq R]
    (B : K × R → ProbOracleComp (fun _ : K × D => R) D) :
    ProbOracleComp (fun _ : K × D => R) Bool := do
  let k ← ProbOracleComp.sample ($ᵗ K)
  let x ← ProbOracleComp.sample ($ᵗ D)
  let y ← ProbOracleComp.query (k, x)
  let x' ← B (k, y)
  let y' ← ProbOracleComp.query (k, x')
  return decide (y' = y)

/-- `saltedRoPreimageExp` adds one verification query to a `T`-query inverter. -/
theorem isQueryBounded_saltedRoPreimageExp {K D R : Type}
    [Fintype K] [Nonempty K] [Fintype R] [Nonempty R] [DecidableEq R] {T : ℕ}
    {B : K × R → ProbOracleComp (fun _ : K × D => R) D} (hB : ∀ p, (B p).IsQueryBounded T) :
    (saltedRoPreimageExp B).IsQueryBounded (T + 1) := by
  unfold saltedRoPreimageExp
  simpa using (IsQueryBounded.sample ($ᵗ K)).bind fun k =>
    (IsQueryBounded.sample ($ᵗ R)).bind fun y =>
      (hB (k, y)).bind fun x' => (IsQueryBounded.query (k, x')).bind fun _ => .pure _ 0

/-- `saltedRoInvertExp` adds two verification/evaluation queries to a `T`-query inverter. -/
theorem isQueryBounded_saltedRoInvertExp {K D R : Type}
    [Fintype K] [Nonempty K] [Fintype D] [Nonempty D] [DecidableEq R] {T : ℕ}
    {B : K × R → ProbOracleComp (fun _ : K × D => R) D} (hB : ∀ p, (B p).IsQueryBounded T) :
    (saltedRoInvertExp B).IsQueryBounded (T + 2) := by
  unfold saltedRoInvertExp
  refine ((IsQueryBounded.sample ($ᵗ K)).bind fun k =>
    (IsQueryBounded.sample ($ᵗ D)).bind fun x =>
      (IsQueryBounded.query (k, x)).bind fun y =>
        (hB (k, y)).bind fun x' =>
          (IsQueryBounded.query (k, x')).bind fun _ => .pure _ 0).mono ?_
  simp only [add_zero, zero_add]
  omega

/-- The `AI-ROM` salted random-target preimage search game. -/
@[expose] noncomputable def saltedRoPreimageGame {K D R : Type}
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] [DecidableEq R] {S : ℕ}
    (A : AIROMAdversary (K × D) R S (K × R) D) : Game :=
  airomGame saltedRoPreimageExp A

/-- The `AI-ROM` salted random-oracle OWF inversion game. -/
@[expose] noncomputable def saltedRoInvertGame {K D R : Type}
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype D] [Nonempty D] [DecidableEq D]
    [Fintype R] [Nonempty R] [DecidableEq R] {S : ℕ}
    (A : AIROMAdversary (K × D) R S (K × R) D) : Game :=
  airomGame saltedRoInvertExp A

/-- Unfold `saltedRoPreimageGame` into `airomGame saltedRoPreimageExp`. -/
@[simp, scoped grind =]
theorem saltedRoPreimageGame_eq {K D R : Type}
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] [DecidableEq R] {S : ℕ}
    (A : AIROMAdversary (K × D) R S (K × R) D) :
    saltedRoPreimageGame A = airomGame saltedRoPreimageExp A := rfl

/-- Unfold `saltedRoInvertGame` into `airomGame saltedRoInvertExp`. -/
@[simp, scoped grind =]
theorem saltedRoInvertGame_eq {K D R : Type}
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype D] [Nonempty D] [DecidableEq D]
    [Fintype R] [Nonempty R] [DecidableEq R] {S : ℕ}
    (A : AIROMAdversary (K × D) R S (K × R) D) :
    saltedRoInvertGame A = airomGame saltedRoInvertExp A := rfl

/-- Input coordinates fixed by a bit-fixing oracle `O` on `K x D -> R` inside salt slice `k`. -/
def BitFixingOracle.sliceFixed {K D R : Type} [DecidableEq K] [DecidableEq D] {P : ℕ}
    (O : BitFixingOracle (K × D) R P) (k : K) : Finset D :=
  (O.fixed.filter fun p => p.1 = k).image Prod.snd

/-- Membership in `O.sliceFixed k` corresponds to `(k, x) in O.fixed`. -/
@[simp, scoped grind =]
theorem BitFixingOracle.mem_sliceFixed_iff {K D R : Type} [DecidableEq K] [DecidableEq D] {P : ℕ}
    (O : BitFixingOracle (K × D) R P) (k : K) (x : D) :
    x ∈ O.sliceFixed k ↔ (k, x) ∈ O.fixed := by
  simp only [BitFixingOracle.sliceFixed, Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨k', x', ⟨hmem, rfl⟩, rfl⟩
    exact hmem
  · intro hmem
    exact ⟨k, x, ⟨hmem, rfl⟩, rfl⟩

/-- The cardinalities of all salt slices partition `O.fixed.card`. -/
theorem BitFixingOracle.sum_card_sliceFixed {K D R : Type} [Fintype K] [DecidableEq K]
    [DecidableEq D] {P : ℕ} (O : BitFixingOracle (K × D) R P) :
    ∑ k : K, (O.sliceFixed k).card = O.fixed.card := by
  have hcard (k : K) : (O.sliceFixed k).card = (O.fixed.filter fun p => p.1 = k).card := by
    refine Finset.card_image_of_injOn fun p hp q hq heq => ?_
    have hp1 : p.1 = k := (Finset.mem_filter.mp hp).2
    have hq1 : q.1 = k := (Finset.mem_filter.mp hq).2
    exact Prod.ext (hp1.trans hq1.symm) heq
  simp_rw [hcard]
  exact (Finset.card_eq_sum_card_fiberwise fun p _ => Finset.mem_univ p.1).symm

/-- The total number of fixed coordinates across all salt slices is at most `P`. -/
theorem BitFixingOracle.sum_card_sliceFixed_le {K D R : Type} [Fintype K] [DecidableEq K]
    [DecidableEq D] {P : ℕ} (O : BitFixingOracle (K × D) R P) :
    ∑ k : K, (O.sliceFixed k).card ≤ P :=
  O.sum_card_sliceFixed.trans_le O.card_le

/-! ### Private Averaging Helpers -/

private theorem sum_mul_scalar_sum_comm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (c : ℝ) (f : ι → κ → ℝ) :
    (∑ i : ι, a i * (c * ∑ j : κ, f i j)) = c * ∑ j : κ, ∑ i : ι, a i * f i j := by
  calc (∑ i : ι, a i * (c * ∑ j : κ, f i j))
      = ∑ i : ι, ∑ j : κ, c * (a i * f i j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j : κ, ∑ i : ι, c * (a i * f i j) := Finset.sum_comm
    _ = c * ∑ j : κ, ∑ i : ι, a i * f i j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm

/-- Target-hitting subroutine for slice `k`: execute `p` to obtain `x'`, query `H (k, x')`, and
accept iff `H (k, x') = y`. -/
@[expose] noncomputable def saltedHitTargetProg {K D R : Type} [DecidableEq R] (k : K) (y : R)
    (p : ProbOracleComp (fun _ : K × D => R) D) : ProbOracleComp (fun _ : K × D => R) Bool := do
  let x' ← p
  let y' ← ProbOracleComp.query (k, x')
  return decide (y' = y)

/-! ### `(P, T)`-`BF-ROM` Salted Preimage and OWF Inversion Bounds -/

section SaltedBounds

variable {K D R : Type}
  [Fintype K] [Nonempty K] [DecidableEq K]
  [Fintype D] [DecidableEq D]
  [Fintype R] [Nonempty R] [DecidableEq R]

omit [Nonempty K] in
/-- Zero-query base case for `cylinderAcc_saltedHitTarget_le`: querying `(k, x')` and comparing
against a target `y` missed by both `O.fixed` and `J` on salt slice `k` accepts with cylinder mass
at most `((n + 1) / |R|) * (1 / |R| ^ |J|)`. -/
theorem cylinderAcc_saltedHitTarget_pure {P : ℕ} (O : BitFixingOracle (K × D) R P)
    (k : K) {y : R} (hyI : ∀ x ∈ O.sliceFixed k, O.vals (k, x) ≠ y)
    (x' : D) (n : ℕ) (J : Finset (K × D)) (hJI : Disjoint J O.fixed) (z : K × D → R)
    (hyJ : ∀ p ∈ J, p.1 = k → z p ≠ y) :
    cylinderAcc O.toPMF J z (saltedHitTargetProg k y (pure x')) ≤
      (((n + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) * (1 / (Fintype.card R : ℝ) ^ J.card) := by
  have hR_pos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  change cylinderAcc O.toPMF J z
    (OracleComp.query (Sum.inr (k, x')) >>= fun y' => pure (decide (y' = y))) ≤ _
  by_cases hxI : (k, x') ∈ O.fixed
  · rw [cylinderAcc_query_inr_fixed O.toPMF J z
        (fun H hH => (O.mem_support_toPMF_iff H).mp hH) hxI,
      decide_eq_false (hyI x' ((O.mem_sliceFixed_iff k x').mpr hxI)), cylinderAcc_pure_false]
    positivity
  · by_cases hxJ : (k, x') ∈ J
    · rw [cylinderAcc_query_inr_mem O.toPMF z hxJ, decide_eq_false (hyJ (k, x') hxJ rfl),
        cylinderAcc_pure_false]
      positivity
    · rw [cylinderAcc_split_coord O.toPMF z hxJ, Finset.sum_eq_single y
          (fun r _ hne => by rw [decide_eq_false hne, cylinderAcc_pure_false])
          (fun h => absurd (Finset.mem_univ _) h), decide_eq_true rfl, cylinderAcc_pure_true,
        O.toPMF_cylinder_toReal (Finset.disjoint_insert_left.mpr ⟨hxI, hJI⟩),
        Finset.card_insert_of_notMem hxJ, pow_succ]
      have h1le : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      calc 1 / ((Fintype.card R : ℝ) ^ J.card * (Fintype.card R : ℝ))
          = (1 / (Fintype.card R : ℝ)) * (1 / (Fintype.card R : ℝ) ^ J.card) := by ring
        _ ≤ _ := by gcongr

omit [Nonempty K] in
/-- Fresh-query step for `cylinderAcc_saltedHitTarget_le`: querying a coordinate `q` outside
`O.fixed` and `J` consumes one unit of hit budget if `q.1 = k` and zero hit budget when `q.1 != k`.
-/
theorem cylinderAcc_saltedHitTarget_step_fresh {P : ℕ} (O : BitFixingOracle (K × D) R P)
    (k : K) {y : R} (q : K × D) (n : ℕ)
    (cont : R → ProbOracleComp (fun _ : K × D => R) D)
    (J : Finset (K × D)) (hJI : Disjoint J O.fixed) (z : K × D → R)
    (hyJ : ∀ p ∈ J, p.1 = k → z p ≠ y) (hqI : q ∉ O.fixed) (hqJ : q ∉ J)
    (ih : ∀ r (J' : Finset (K × D)), Disjoint J' O.fixed → ∀ z' : K × D → R,
      (∀ p ∈ J', p.1 = k → z' p ≠ y) →
      cylinderAcc O.toPMF J' z' (saltedHitTargetProg k y (cont r)) ≤
        (((n + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) * (1 / (Fintype.card R : ℝ) ^ J'.card)) :
    cylinderAcc O.toPMF J z
        (OracleComp.query (Sum.inr q) >>= fun r => saltedHitTargetProg k y (cont r)) ≤
      (((n + 2 : ℕ) : ℝ) / (Fintype.card R : ℝ)) * (1 / (Fintype.card R : ℝ) ^ J.card) := by
  have hR_pos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  have hJI' : Disjoint (insert q J) O.fixed := Finset.disjoint_insert_left.mpr ⟨hqI, hJI⟩
  have hcard' : (insert q J).card = J.card + 1 := Finset.card_insert_of_notMem hqJ
  have hstep (r : R) (hr : q.1 = k → r ≠ y) :
      cylinderAcc O.toPMF (insert q J) (Function.update z q r)
        (saltedHitTargetProg k y (cont r)) ≤
        (((n + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) *
          (1 / (Fintype.card R : ℝ) ^ (J.card + 1)) := by
    rw [← hcard']
    refine ih r (insert q J) hJI' (Function.update z q r) fun p hp hp1 => ?_
    rcases Finset.mem_insert.mp hp with rfl | hpJ
    · simp [hr hp1]
    · simp [show p ≠ q from fun h => hqJ (h ▸ hpJ), hyJ p hpJ hp1]
  rw [cylinderAcc_split_coord O.toPMF z hqJ]
  by_cases hk : q.1 = k
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y)]
    have hy_le := cylinderAcc_le_cylinder O.toPMF (insert q J) (Function.update z q y)
      (saltedHitTargetProg k y (cont y))
    rw [O.toPMF_cylinder_toReal hJI', hcard'] at hy_le
    have hrest := (Finset.sum_le_sum (s := Finset.univ.erase y) fun r hr =>
      hstep r fun _ => Finset.ne_of_mem_erase hr).trans
      (Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hrest
    refine (add_le_add hy_le hrest).trans_eq ?_
    rw [pow_succ]
    push_cast
    field_simp [hR_pos.ne']
    ring
  · have hall := Finset.sum_le_sum (s := Finset.univ) fun r _ => hstep r fun h => absurd h hk
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ] at hall
    have heq : (Fintype.card R : ℝ) * ((((n + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) *
        (1 / ((Fintype.card R : ℝ) ^ J.card * (Fintype.card R : ℝ)))) =
        (((n + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) * (1 / (Fintype.card R : ℝ) ^ J.card) := by
      field_simp [hR_pos.ne']
    exact (hall.trans_eq heq).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ (n + 1)) hR_pos.le)
      (by positivity))

omit [Nonempty K] in
/-- Cylinder-acceptance bound for `saltedHitTargetProg k y` against a `P`-bit-fixing oracle `O`
when neither `O.fixed` nor `J` maps any coordinate in salt slice `k` to `y` (queries to other salts
`k' != k` cannot hit `y` in slice `k`). -/
theorem cylinderAcc_saltedHitTarget_le {P : ℕ} (O : BitFixingOracle (K × D) R P)
    (k : K) {y : R} (hyI : ∀ x ∈ O.sliceFixed k, O.vals (k, x) ≠ y)
    {p : ProbOracleComp (fun _ : K × D => R) D} {n : ℕ} (hp : p.IsQueryBounded n) :
    ∀ (J : Finset (K × D)), Disjoint J O.fixed → ∀ (z : K × D → R),
      (∀ q ∈ J, q.1 = k → z q ≠ y) →
      cylinderAcc O.toPMF J z (saltedHitTargetProg k y p) ≤
        (((n + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) * (1 / (Fintype.card R : ℝ) ^ J.card) := by
  have hR_pos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  induction hp with
  | pure x' n => exact cylinderAcc_saltedHitTarget_pure O k hyI x' n
  | liftBind q cont n _ ih =>
    intro J hJI z hyJ
    rw [show saltedHitTargetProg k y (OracleComp.query q >>= cont) =
      OracleComp.query q >>= fun r => saltedHitTargetProg k y (cont r) by
        simp [saltedHitTargetProg, bind_assoc]]
    cases q with
    | inl m =>
      rw [cylinderAcc_query_inl]
      simp only [Sum.elim_inl, add_zero]
      refine (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun a _ => ih a J hJI z hyJ) (by positivity)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (by positivity), one_mul]
    | inr q =>
      simp only [Sum.elim_inr]
      have hmono :
          (((n + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) * (1 / (Fintype.card R : ℝ) ^ J.card) ≤
            (((n + 1 + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) *
              (1 / (Fintype.card R : ℝ) ^ J.card) :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ (n + 1)) hR_pos.le)
          (by positivity)
      by_cases hqI : q ∈ O.fixed
      · rw [cylinderAcc_query_inr_fixed O.toPMF J z
          (fun H hH => (O.mem_support_toPMF_iff H).mp hH) hqI]
        exact (ih (O.vals q) J hJI z hyJ).trans hmono
      · by_cases hqJ : q ∈ J
        · rw [cylinderAcc_query_inr_mem O.toPMF z hqJ]
          exact (ih (z q) J hJI z hyJ).trans hmono
        · exact cylinderAcc_saltedHitTarget_step_fresh O k q n cont J hJI z hyJ hqI hqJ ih

omit [Nonempty K] in
/-- **Per-salt `BF-ROM` Preimage Bound.** For any fixed salt `k : K` and `P`-bit-fixing oracle `O`
on `K x D -> R`, a `T`-query online algorithm finds a preimage of a uniform target `y <- $t R` in
slice `k` with probability at most `(|O.sliceFixed k| + T + 1) / |R|`, even when allowed to query
arbitrary other salts `k' != k`. -/
theorem bfrom_saltedRoPreimage_slice_le {P T : ℕ} (O : BitFixingOracle (K × D) R P) (k : K)
    (B : K × R → ProbOracleComp (fun _ : K × D => R) D) (hB : ∀ p, (B p).IsQueryBounded T) :
    (Fintype.card R : ℝ)⁻¹ *
        ∑ y : R, Pr[evalAgainstOracle O.toPMF (saltedHitTargetProg k y (B (k, y)))] ≤
      (((O.sliceFixed k).card + T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
  have hR_pos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  let img : Finset R := (O.sliceFixed k).image fun x => O.vals (k, x)
  calc _ ≤ (Fintype.card R : ℝ)⁻¹ * ∑ y : R,
          ((if y ∈ img then (1 : ℝ) else 0) + ((T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) := by
        gcongr with y
        by_cases hy : y ∈ img
        · rw [ite_eq_left hy]
          exact (Probability.PMF.toReal_apply_le_one _ _).trans
            (le_add_of_nonneg_right (by positivity))
        · rw [ite_eq_right hy, zero_add]
          simpa only [cylinderAcc_empty, Finset.card_empty, pow_zero, div_one, mul_one] using
            cylinderAcc_saltedHitTarget_le O k
              (fun x hx hEq => hy (Finset.mem_image.mpr ⟨x, hx, hEq⟩))
              (hB (k, y)) ∅ (Finset.disjoint_empty_left _) O.vals
              (fun _ hq => absurd hq (Finset.notMem_empty _))
    _ = ((img.card : ℝ) + ((T + 1 : ℕ) : ℝ)) / (Fintype.card R : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          nsmul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_div_cancel₀ _ hR_pos.ne', inv_mul_eq_div]
    _ ≤ (((O.sliceFixed k).card + T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
        gcongr
        cast_linarith [Finset.card_image_le (s := O.sliceFixed k) (f := fun x => O.vals (k, x))]

private theorem bfrom_saltedRoPreimage_eq_avg {P : ℕ} (O : BitFixingOracle (K × D) R P)
    (B : K × R → ProbOracleComp (fun _ : K × D => R) D) :
    (Game.succProbability (bfromGame O saltedRoPreimageExp B) : ℝ) =
      (Fintype.card K : ℝ)⁻¹ * ∑ k : K, (Fintype.card R : ℝ)⁻¹ *
        ∑ y : R, Pr[evalAgainstOracle O.toPMF (saltedHitTargetProg k y (B (k, y)))] := by
  rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  have hrun (H : K × D → R) :
      Pr[(saltedRoPreimageExp B).run fun q => pure (H q)] =
        (Fintype.card K : ℝ)⁻¹ * ∑ k : K, (Fintype.card R : ℝ)⁻¹ *
          ∑ y : R, Pr[(saltedHitTargetProg k y (B (k, y))).run fun q => pure (H q)] := by
    unfold saltedRoPreimageExp saltedHitTargetProg
    simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum]
  simp_rw [hrun, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  rw [sum_mul_scalar_sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun k _ => sum_mul_scalar_sum_comm _ _ _

/-- **BF-ROM Salted Random-Target Preimage Bound.** Against any `P`-bit-fixing oracle `O` on
`K x D -> R`, every `T`-query online algorithm finds a preimage of a uniform target `y <- $t R`
under a uniform online salt `k <- $t K` with probability at most `(P / |K| + T + 1) / |R|`. -/
theorem bfrom_saltedRoPreimage_le {P T : ℕ} (O : BitFixingOracle (K × D) R P)
    (B : K × R → ProbOracleComp (fun _ : K × D => R) D) (hB : ∀ p, (B p).IsQueryBounded T) :
    (Game.succProbability (bfromGame O saltedRoPreimageExp B) : ℝ) ≤
      ((P : ℝ) / (Fintype.card K : ℝ) + ((T + 1 : ℕ) : ℝ)) / (Fintype.card R : ℝ) := by
  have hK_pos : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  rw [bfrom_saltedRoPreimage_eq_avg]
  calc _ ≤ (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
          (((O.sliceFixed k).card + T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
        gcongr with k
        exact bfrom_saltedRoPreimage_slice_le O k B hB
    _ = ((∑ k : K, ((O.sliceFixed k).card : ℝ)) / (Fintype.card K : ℝ) + ((T + 1 : ℕ) : ℝ)) /
          (Fintype.card R : ℝ) := by
        simp only [← Finset.sum_div, Nat.cast_add, Nat.cast_one, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp [hK_pos.ne']
        ring
    _ ≤ ((P : ℝ) / (Fintype.card K : ℝ) + ((T + 1 : ℕ) : ℝ)) / (Fintype.card R : ℝ) := by
        gcongr
        have hsum : ∑ k : K, ((O.sliceFixed k).card : ℝ) ≤ (P : ℝ) := by
          exact_mod_cast O.sum_card_sliceFixed_le
        exact hsum

omit [Nonempty K] in
private theorem salted_slice_invert_point_le {P : ℕ} (O : BitFixingOracle (K × D) R P)
    (k : K) (x : D) (B : K × R → ProbOracleComp (fun _ : K × D => R) D) :
    (∑ H : K × D → R, (O.toPMF H).toReal *
        Pr[(saltedHitTargetProg k (H (k, x)) (B (k, H (k, x)))).run fun q => pure (H q)]) ≤
      (if x ∈ O.sliceFixed k then (1 : ℝ) else 0) +
        (Fintype.card R : ℝ)⁻¹ * ∑ y : R,
          Pr[evalAgainstOracle O.toPMF (saltedHitTargetProg k y (B (k, y)))] +
        (Fintype.card R : ℝ)⁻¹ * ∑ y : R, ∑ H : K × D → R, (O.toPMF H).toReal *
          |Pr[(saltedHitTargetProg k y (B (k, y))).run fun q =>
                pure (Function.update H (k, x) y q)] -
            Pr[(saltedHitTargetProg k y (B (k, y))).run fun q => pure (H q)]| := by
  by_cases hx : x ∈ O.sliceFixed k
  · rw [ite_eq_left hx]
    have hle1 : (∑ H : K × D → R, (O.toPMF H).toReal *
        Pr[(saltedHitTargetProg k (H (k, x)) (B (k, H (k, x)))).run fun q => pure (H q)]) ≤ 1 :=
      (Probability.PMF.bind_apply_toReal ..).symm.trans_le (Probability.PMF.toReal_apply_le_one _ _)
    have hnn1 : 0 ≤ (Fintype.card R : ℝ)⁻¹ * ∑ y : R,
        Pr[evalAgainstOracle O.toPMF (saltedHitTargetProg k y (B (k, y)))] := by positivity
    have hnn2 : 0 ≤ (Fintype.card R : ℝ)⁻¹ * ∑ y : R, ∑ H : K × D → R, (O.toPMF H).toReal *
        |Pr[(saltedHitTargetProg k y (B (k, y))).run fun q =>
              pure (Function.update H (k, x) y q)] -
          Pr[(saltedHitTargetProg k y (B (k, y))).run fun q => pure (H q)]| := by positivity
    linarith
  · have hx' : (k, x) ∉ O.fixed := fun h => hx ((O.mem_sliceFixed_iff k x).mpr h)
    have hprob := congrArg (fun ν : PMF (K × D → R) =>
      Pr[ν.bind fun H => ProbComp.eval
        ((saltedHitTargetProg k (H (k, x)) (B (k, H (k, x)))).run fun q => pure (H q))])
      (O.toPMF_bind_update_uniform hx').symm
    simp only [pmf_norm, Function.update_self, Probability.PMF.bind_apply_toReal,
      Probability.PMF.uniformOfFintype_apply_toReal] at hprob
    rw [ite_eq_right hx, zero_add, hprob]
    simp_rw [← Finset.mul_sum]
    rw [sum_mul_scalar_sum_comm (fun H => (O.toPMF H).toReal) (Fintype.card R : ℝ)⁻¹ _,
      ← mul_add, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by positivity)
    simp only [evalAgainstOracle, Probability.PMF.bind_apply_toReal, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun H _ => by
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      linarith [le_abs_self
        (Pr[(saltedHitTargetProg k y (B (k, y))).run fun q =>
              pure (Function.update H (k, x) y q)] -
          Pr[(saltedHitTargetProg k y (B (k, y))).run fun q => pure (H q)])]

omit [Nonempty K] in
/-- Expected point-update sensitivity summed across all inputs `x : D` in a fixed salt slice `k`
is bounded by `T + 1` for every `T`-query online algorithm `B` (including cross-salt queries). -/
theorem expected_saltedPointUpdate_sensitivity_le {P T : ℕ} (O : BitFixingOracle (K × D) R P)
    (k : K) (B : K × R → ProbOracleComp (fun _ : K × D => R) D)
    (hB : ∀ p, (B p).IsQueryBounded T) :
    ∑ x : D, (Fintype.card R : ℝ)⁻¹ * ∑ y : R, ∑ H : K × D → R, (O.toPMF H).toReal *
      |Pr[(saltedHitTargetProg k y (B (k, y))).run fun q => pure (Function.update H (k, x) y q)] -
        Pr[(saltedHitTargetProg k y (B (k, y))).run fun q => pure (H q)]| ≤ ((T + 1 : ℕ) : ℝ) := by
  have hR_pos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  rw [← Finset.mul_sum, Finset.sum_comm]
  calc _ = (Fintype.card R : ℝ)⁻¹ * ∑ y : R, ∑ H : K × D → R, (O.toPMF H).toReal *
          ∑ x : D, |Pr[(saltedHitTargetProg k y (B (k, y))).run fun q =>
              pure (Function.update H (k, x) y q)] -
            Pr[(saltedHitTargetProg k y (B (k, y))).run fun q => pure (H q)]| := by
        congr 1
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun H _ => (Finset.mul_sum _ _ _).symm
    _ ≤ (Fintype.card R : ℝ)⁻¹ * ∑ _y : R, ∑ H : K × D → R,
          (O.toPMF H).toReal * ((T + 1 : ℕ) : ℝ) := by
        gcongr with y _ H _
        have hsub : ∑ x : D, |Pr[(saltedHitTargetProg k y (B (k, y))).run fun q =>
              pure (Function.update H (k, x) y q)] -
            Pr[(saltedHitTargetProg k y (B (k, y))).run fun q => pure (H q)]| ≤
            ∑ p : K × D, |Pr[(saltedHitTargetProg k y (B (k, y))).run fun q =>
              pure (Function.update H p y q)] -
            Pr[(saltedHitTargetProg k y (B (k, y))).run fun q => pure (H q)]| :=
          calc _ = ∑ p ∈ Finset.univ.image (Prod.mk k),
                  |Pr[(saltedHitTargetProg k y (B (k, y))).run fun q =>
                    pure (Function.update H p y q)] -
                  Pr[(saltedHitTargetProg k y (B (k, y))).run fun q => pure (H q)]| :=
                (Finset.sum_image fun _ _ _ _ heq => (Prod.mk.inj heq).2).symm
            _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
        exact hsub.trans (pointUpdate_sensitivity_le (by
          unfold saltedHitTargetProg
          simpa using (hB (k, y)).bind fun x' =>
            (IsQueryBounded.query (k, x')).bind fun _ => .pure _ 0) H y)
    _ = ((T + 1 : ℕ) : ℝ) := by
        simp only [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hR_pos.ne', one_mul]

omit [Nonempty K] in
/-- **Per-salt `BF-ROM` OWF Inversion Bound.** For any fixed salt `k : K` and `P`-bit-fixing
oracle `O` on `K x D -> R`, a `T`-query online algorithm inverts `y = H (k, x)` (`x <- $t D`)
with probability at most `(|O.sliceFixed k| + T + 1) / |D| + (|O.sliceFixed k| + T + 1) / |R|`. -/
theorem bfrom_saltedRoInvert_slice_le [Nonempty D] {P T : ℕ} (O : BitFixingOracle (K × D) R P)
    (k : K) (B : K × R → ProbOracleComp (fun _ : K × D => R) D)
    (hB : ∀ p, (B p).IsQueryBounded T) :
    (Fintype.card D : ℝ)⁻¹ * ∑ x : D, ∑ H : K × D → R, (O.toPMF H).toReal *
        Pr[(saltedHitTargetProg k (H (k, x)) (B (k, H (k, x)))).run fun q => pure (H q)] ≤
      (((O.sliceFixed k).card + T + 1 : ℕ) : ℝ) / (Fintype.card D : ℝ) +
        (((O.sliceFixed k).card + T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
  have hD_pos : (0 : ℝ) < Fintype.card D := by exact_mod_cast Fintype.card_pos (α := D)
  have hsens := expected_saltedPointUpdate_sensitivity_le O k B hB
  calc _ ≤ (Fintype.card D : ℝ)⁻¹ * ∑ x : D,
          ((if x ∈ O.sliceFixed k then (1 : ℝ) else 0) +
            (Fintype.card R : ℝ)⁻¹ * ∑ y : R,
              Pr[evalAgainstOracle O.toPMF (saltedHitTargetProg k y (B (k, y)))] +
            (Fintype.card R : ℝ)⁻¹ * ∑ y : R, ∑ H : K × D → R, (O.toPMF H).toReal *
              |Pr[(saltedHitTargetProg k y (B (k, y))).run fun q =>
                    pure (Function.update H (k, x) y q)] -
                Pr[(saltedHitTargetProg k y (B (k, y))).run fun q => pure (H q)]|) := by
        gcongr with x
        exact salted_slice_invert_point_le O k x B
    _ ≤ ((O.sliceFixed k).card : ℝ) / (Fintype.card D : ℝ) +
          (((O.sliceFixed k).card + T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) +
          ((T + 1 : ℕ) : ℝ) / (Fintype.card D : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_add, mul_add, inv_mul_eq_div, ← mul_assoc, inv_mul_cancel₀ hD_pos.ne', one_mul,
          inv_mul_eq_div]
        exact add_le_add
          (add_le_add le_rfl
            (by rw [← inv_mul_eq_div]; exact bfrom_saltedRoPreimage_slice_le O k B hB))
          (by rw [inv_mul_eq_div]; exact div_le_div_of_nonneg_right hsens hD_pos.le)
    _ = (((O.sliceFixed k).card + T + 1 : ℕ) : ℝ) / (Fintype.card D : ℝ) +
          (((O.sliceFixed k).card + T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
        push_cast; ring

/-- **BF-ROM Salted OWF Inversion Bound.** Against any `P`-bit-fixing oracle `O` on `K x D -> R`,
every `T`-query online algorithm inverts `y = H (k, x)` (`k <- $t K`, `x <- $t D`) with
probability at most `(P / |K| + T + 1) / |D| + (P / |K| + T + 1) / |R|`. -/
theorem bfrom_saltedRoInvert_le [Nonempty D] {P T : ℕ} (O : BitFixingOracle (K × D) R P)
    (B : K × R → ProbOracleComp (fun _ : K × D => R) D) (hB : ∀ p, (B p).IsQueryBounded T) :
    (Game.succProbability (bfromGame O saltedRoInvertExp B) : ℝ) ≤
      ((P : ℝ) / (Fintype.card K : ℝ) + ((T + 1 : ℕ) : ℝ)) / (Fintype.card D : ℝ) +
        ((P : ℝ) / (Fintype.card K : ℝ) + ((T + 1 : ℕ) : ℝ)) / (Fintype.card R : ℝ) := by
  have hK_pos : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  have hsplit : (Game.succProbability (bfromGame O saltedRoInvertExp B) : ℝ) =
      (Fintype.card K : ℝ)⁻¹ * ∑ k : K, (Fintype.card D : ℝ)⁻¹ * ∑ x : D,
        ∑ H : K × D → R, (O.toPMF H).toReal *
          Pr[(saltedHitTargetProg k (H (k, x)) (B (k, H (k, x)))).run fun q => pure (H q)] := by
    rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    have hrun (H : K × D → R) :
        Pr[(saltedRoInvertExp B).run fun q => pure (H q)] =
          (Fintype.card K : ℝ)⁻¹ * ∑ k : K, (Fintype.card D : ℝ)⁻¹ * ∑ x : D,
            Pr[(saltedHitTargetProg k (H (k, x)) (B (k, H (k, x)))).run fun q => pure (H q)] := by
      unfold saltedRoInvertExp saltedHitTargetProg
      simp only [run_bind, run_sample, run_query, pure_bind, ProbComp.probability_bind,
        ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum]
    simp_rw [hrun]
    rw [sum_mul_scalar_sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun k _ => sum_mul_scalar_sum_comm _ _ _
  have havg_slice (c : ℝ) (hc : 0 < c) :
      (Fintype.card K : ℝ)⁻¹ * ∑ k : K, (((O.sliceFixed k).card + T + 1 : ℕ) : ℝ) / c ≤
        ((P : ℝ) / (Fintype.card K : ℝ) + ((T + 1 : ℕ) : ℝ)) / c := by
    have heq : (Fintype.card K : ℝ)⁻¹ * ∑ k : K, (((O.sliceFixed k).card + T + 1 : ℕ) : ℝ) / c =
        ((∑ k : K, ((O.sliceFixed k).card : ℝ)) / (Fintype.card K : ℝ) + ((T + 1 : ℕ) : ℝ)) /
          c := by
      simp only [← Finset.sum_div, Nat.cast_add, Nat.cast_one, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hK_pos.ne']
      ring
    rw [heq]
    have hsum : ∑ k : K, ((O.sliceFixed k).card : ℝ) ≤ (P : ℝ) := by
      exact_mod_cast O.sum_card_sliceFixed_le
    gcongr
  rw [hsplit]
  calc _ ≤ (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
          ((((O.sliceFixed k).card + T + 1 : ℕ) : ℝ) / (Fintype.card D : ℝ) +
            (((O.sliceFixed k).card + T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) := by
        gcongr with k
        exact bfrom_saltedRoInvert_slice_le O k B hB
    _ = ((Fintype.card K : ℝ)⁻¹ * ∑ k : K,
            (((O.sliceFixed k).card + T + 1 : ℕ) : ℝ) / (Fintype.card D : ℝ)) +
          ((Fintype.card K : ℝ)⁻¹ * ∑ k : K,
            (((O.sliceFixed k).card + T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ)) := by
        rw [Finset.sum_add_distrib, mul_add]
    _ ≤ _ := add_le_add
        (havg_slice _ (by exact_mod_cast Fintype.card_pos (α := D)))
        (havg_slice _ (by exact_mod_cast Fintype.card_pos (α := R)))

omit [Nonempty K] [DecidableEq K] [DecidableEq R] in
/-- Strict improvement of the salted `BF-ROM` preimage bound over the unsalted `(P + T + 1) / |R|`
bound whenever `2 <= |K|` and `1 <= P`. -/
theorem saltedRoPreimage_bound_lt_unsalted {P T : ℕ} (hK : 2 ≤ Fintype.card K) (hP : 1 ≤ P) :
    ((P : ℝ) / (Fintype.card K : ℝ) + ((T + 1 : ℕ) : ℝ)) / (Fintype.card R : ℝ) <
      ((P + T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
  have hK_gt : (1 : ℝ) < Fintype.card K := by exact_mod_cast (by omega : 1 < Fintype.card K)
  have hP_pos : (0 : ℝ) < P := by exact_mod_cast hP
  have hR_pos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  have hdiv : (P : ℝ) / (Fintype.card K : ℝ) < (P : ℝ) := div_lt_self hP_pos hK_gt
  exact div_lt_div_of_pos_right (by push_cast; linarith) hR_pos

omit [Nonempty K] [DecidableEq K] [DecidableEq D] [DecidableEq R] in
/-- Strict improvement of the salted `BF-ROM` OWF inversion bound over the unsalted
`(P + T + 1) / |D| + (P + T + 1) / |R|` bound whenever `2 <= |K|` and `1 <= P`. -/
theorem saltedRoInvert_bound_lt_unsalted [Nonempty D] {P T : ℕ} (hK : 2 ≤ Fintype.card K)
    (hP : 1 ≤ P) :
    ((P : ℝ) / (Fintype.card K : ℝ) + ((T + 1 : ℕ) : ℝ)) / (Fintype.card D : ℝ) +
        ((P : ℝ) / (Fintype.card K : ℝ) + ((T + 1 : ℕ) : ℝ)) / (Fintype.card R : ℝ) <
      ((P + T + 1 : ℕ) : ℝ) / (Fintype.card D : ℝ) +
        ((P + T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
  have hK_gt : (1 : ℝ) < Fintype.card K := by exact_mod_cast (by omega : 1 < Fintype.card K)
  have hP_pos : (0 : ℝ) < P := by exact_mod_cast hP
  have hD_pos : (0 : ℝ) < Fintype.card D := by exact_mod_cast Fintype.card_pos (α := D)
  have hR_pos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  have hdiv : (P : ℝ) / (Fintype.card K : ℝ) < (P : ℝ) := div_lt_self hP_pos hK_gt
  have h1 := div_lt_div_of_pos_right (show (P : ℝ) / (Fintype.card K : ℝ) + ((T + 1 : ℕ) : ℝ) <
    ((P + T + 1 : ℕ) : ℝ) by push_cast; linarith) hD_pos
  have h2 := div_lt_div_of_pos_right (show (P : ℝ) / (Fintype.card K : ℝ) + ((T + 1 : ℕ) : ℝ) <
    ((P + T + 1 : ℕ) : ℝ) by push_cast; linarith) hR_pos
  linarith

/-! ### `(S, T)`-`AI-ROM` Salted Preimage and OWF Inversion Bounds -/

/-- **AI-ROM Salted Random-Target Preimage Bound.** Every `(S, T)`-`AI-ROM` adversary finds a
preimage of a uniform target `y <- $t R` under a uniform online salt `k <- $t K` with probability
at most `exp(log 2 * (S + slack) * (T + 1) / P) * ((P / |K| + T + 1) / |R|) + 2 ^ (-slack)`. -/
theorem airom_saltedRoPreimage_le {S T P : ℕ}
    (A : AIROMAdversary (K × D) R S (K × R) D) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedRoPreimageGame A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ)) *
          (((P : ℝ) / (Fintype.card K : ℝ) + ((T + 1 : ℕ) : ℝ)) / (Fintype.card R : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  rw [saltedRoPreimageGame_eq]
  exact airom_to_bfrom_search_of_le saltedRoPreimageExp
    (fun _ hB => isQueryBounded_saltedRoPreimageExp hB) A hA hP hslack fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedRoPreimage_le O (A.online σ) (hA.online_bounded σ)

private theorem salted_exp_le_two {S k P : ℕ} (hk : 1 ≤ k) {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * (k : ℝ) ≤ (P : ℝ)) :
    1 ≤ P ∧ Real.exp (Real.log 2 * ((S : ℝ) + slack) * (k : ℝ) / (P : ℝ)) ≤ 2 := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hP_pos : (0 : ℝ) < P := lt_of_lt_of_le (by positivity) hregime
  have hP : 1 ≤ P := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hP_pos
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨hP, (Real.exp_le_exp.mpr ((div_le_iff₀ hP_pos).mpr ?_)).trans_eq (Real.exp_log two_pos)⟩
  nlinarith

private theorem exists_salted_ceil_budget {S k : ℕ} {slack Kcard : ℝ} (hslack : 0 < slack)
    (hK : 1 ≤ Kcard) (hsalt : (S : ℝ) + slack ≤ Kcard) :
    ∃ P : ℕ, ((S : ℝ) + slack) * (k : ℝ) ≤ (P : ℝ) ∧ (P : ℝ) / Kcard ≤ (k : ℝ) + 1 := by
  refine ⟨Nat.ceil (((S : ℝ) + slack) * (k : ℝ)), Nat.le_ceil _, ?_⟩
  have hP_lt : (Nat.ceil (((S : ℝ) + slack) * (k : ℝ)) : ℝ) <
      ((S : ℝ) + slack) * (k : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  rw [div_le_iff₀ (lt_of_lt_of_le zero_lt_one hK)]
  have hmul : ((S : ℝ) + slack) * (k : ℝ) ≤ Kcard * (k : ℝ) :=
    mul_le_mul_of_nonneg_right hsalt (by positivity)
  linarith

/-- **AI-ROM Salted Preimage Bound in the Standard Regime `(S + slack) * (T + 1) <= P`.** -/
theorem airom_saltedRoPreimage_le_two {S T P : ℕ}
    (A : AIROMAdversary (K × D) R S (K × R) D) (hA : A.IsQueryBounded T)
    {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedRoPreimageGame A) : ℝ) ≤
      2 * (((P : ℝ) / (Fintype.card K : ℝ) + ((T + 1 : ℕ) : ℝ)) / (Fintype.card R : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  obtain ⟨hP, hexp⟩ := salted_exp_le_two (Nat.succ_pos T) hslack hregime
  exact (airom_saltedRoPreimage_le A hA hP hslack).trans
    (add_le_add (mul_le_mul_of_nonneg_right hexp (by positivity)) le_rfl)

/-- **Salting Defeats Preprocessing (Preimage Search).** Whenever `S + slack <= |K|`, choosing
`P = ceil ((S + slack) * (T + 1))` eliminates the `S * T` preprocessing blowup and yields
`Pr[saltedRoPreimageGame A] <= 4 * (T + 2) / |R| + 2 ^ (-slack)`. -/
theorem airom_saltedRoPreimage_le_defeat {S T : ℕ}
    (A : AIROMAdversary (K × D) R S (K × R) D) (hA : A.IsQueryBounded T)
    {slack : ℝ} (hslack : 0 < slack)
    (hsalt : (S : ℝ) + slack ≤ (Fintype.card K : ℝ)) :
    (Game.succProbability (saltedRoPreimageGame A) : ℝ) ≤
      4 * ((T + 2 : ℕ) : ℝ) / (Fintype.card R : ℝ) + (2 : ℝ) ^ (-slack) := by
  have hK_ge1 : (1 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  obtain ⟨P, hreg, hP_div⟩ := exists_salted_ceil_budget (k := T + 1) hslack hK_ge1 hsalt
  have hbound := airom_saltedRoPreimage_le_two A hA hslack hreg
  have hnum : (P : ℝ) / (Fintype.card K : ℝ) + ((T + 1 : ℕ) : ℝ) ≤ 2 * ((T + 2 : ℕ) : ℝ) := by
    push_cast at hP_div ⊢
    linarith
  have hfrac : 2 * (((P : ℝ) / (Fintype.card K : ℝ) + ((T + 1 : ℕ) : ℝ)) / (Fintype.card R : ℝ)) ≤
      4 * ((T + 2 : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith

/-- **AI-ROM Salted OWF Inversion Bound.** Every `(S, T)`-`AI-ROM` adversary inverts `y = H (k, x)`
(`k <- $t K`, `x <- $t D`) with probability at most
`exp(log 2 * (S + slack) * (T + 2) / P) * ((P / |K| + T + 1) / |D| + (P / |K| + T + 1) / |R|) +
2 ^ (-slack)`. -/
theorem airom_saltedRoInvert_le [Nonempty D] {S T P : ℕ}
    (A : AIROMAdversary (K × D) R S (K × R) D) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedRoInvertGame A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 2 : ℕ) : ℝ) / (P : ℝ)) *
          (((P : ℝ) / (Fintype.card K : ℝ) + ((T + 1 : ℕ) : ℝ)) / (Fintype.card D : ℝ) +
            ((P : ℝ) / (Fintype.card K : ℝ) + ((T + 1 : ℕ) : ℝ)) / (Fintype.card R : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  rw [saltedRoInvertGame_eq]
  exact airom_to_bfrom_search_of_le saltedRoInvertExp
    (fun _ hB => isQueryBounded_saltedRoInvertExp hB) A hA hP hslack fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedRoInvert_le O (A.online σ) (hA.online_bounded σ)

/-- **AI-ROM Salted OWF Inversion Bound in the Standard Regime `(S + slack) * (T + 2) <= P`.** -/
theorem airom_saltedRoInvert_le_two [Nonempty D] {S T P : ℕ}
    (A : AIROMAdversary (K × D) R S (K × R) D) (hA : A.IsQueryBounded T)
    {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + 2 : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedRoInvertGame A) : ℝ) ≤
      2 * (((P : ℝ) / (Fintype.card K : ℝ) + ((T + 1 : ℕ) : ℝ)) / (Fintype.card D : ℝ) +
            ((P : ℝ) / (Fintype.card K : ℝ) + ((T + 1 : ℕ) : ℝ)) / (Fintype.card R : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  obtain ⟨hP, hexp⟩ := salted_exp_le_two (by omega : 1 ≤ T + 2) hslack hregime
  exact (airom_saltedRoInvert_le A hA hP hslack).trans
    (add_le_add (mul_le_mul_of_nonneg_right hexp (by positivity)) le_rfl)

/-- **Salting Defeats Preprocessing (OWF Inversion).** Whenever `S + slack <= |K|`, choosing
`P = ceil ((S + slack) * (T + 2))` eliminates the `S * T` preprocessing blowup and yields
`Pr[saltedRoInvertGame A] <= 4 * ((T + 2) / |D| + (T + 2) / |R|) + 2 ^ (-slack)`. -/
theorem airom_saltedRoInvert_le_defeat [Nonempty D] {S T : ℕ}
    (A : AIROMAdversary (K × D) R S (K × R) D) (hA : A.IsQueryBounded T)
    {slack : ℝ} (hslack : 0 < slack)
    (hsalt : (S : ℝ) + slack ≤ (Fintype.card K : ℝ)) :
    (Game.succProbability (saltedRoInvertGame A) : ℝ) ≤
      4 * (((T + 2 : ℕ) : ℝ) / (Fintype.card D : ℝ) +
            ((T + 2 : ℕ) : ℝ) / (Fintype.card R : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  have hK_ge1 : (1 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  obtain ⟨P, hreg, hP_div⟩ := exists_salted_ceil_budget (k := T + 2) hslack hK_ge1 hsalt
  have hbound := airom_saltedRoInvert_le_two A hA hslack hreg
  have hnum : (P : ℝ) / (Fintype.card K : ℝ) + ((T + 1 : ℕ) : ℝ) ≤ 2 * ((T + 2 : ℕ) : ℝ) := by
    push_cast at hP_div ⊢
    linarith
  have hD : ((P : ℝ) / (Fintype.card K : ℝ) + ((T + 1 : ℕ) : ℝ)) / (Fintype.card D : ℝ) ≤
      2 * (((T + 2 : ℕ) : ℝ) / (Fintype.card D : ℝ)) := by
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right hnum (by positivity)
  have hR : ((P : ℝ) / (Fintype.card K : ℝ) + ((T + 1 : ℕ) : ℝ)) / (Fintype.card R : ℝ) ≤
      2 * (((T + 2 : ℕ) : ℝ) / (Fintype.card R : ℝ)) := by
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right hnum (by positivity)
  linarith

end SaltedBounds

/-! ### Asymptotic `Negligible` Bridges for Salted `AI-ROM` -/

private theorem negligible_of_salted_dyadic_bound {c : ℕ} {T : ℕ → ℕ}
    (hT : PolynomiallyBounded T) {g : ℕ → Game}
    (hbound : ∀ n, (Game.succProbability (g n) : ℝ) ≤
      (c : ℝ) * (((T n + 2 : ℕ) : ℝ) / (2 : ℝ) ^ n) + (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    Negligible (fun n => Game.succProbability (g n)) := by
  have hle : ∀ n, Game.succProbability (g n) ≤
      (c : ℝ≥0) * (((T n + 2 : ℕ) : ℝ≥0) / ((2 : ℝ≥0) ^ n)) + ((2 : ℝ≥0) ^ (n + 1))⁻¹ := by
    intro n
    rw [← NNReal.coe_le_coe]
    have hb := hbound n
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    simpa using hb
  negligible using hle

/-- **Asymptotic Salted `AI-ROM` Preimage Security.** Any family of `(S n, T n)`-`AI-ROM`
adversaries with polynomially bounded online query count `T` has negligible success probability in
`saltedRoPreimageGame` whenever `S n + (n + 1) <= |K n|` and `2 ^ n <= |R n|` (no polynomial bound
on the advice length `S` is needed once the salt space dominates `S n + n + 1`). -/
theorem negligible_airom_saltedRoPreimage
    {K D R : ℕ → Type}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, DecidableEq (K n)]
    [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)] [∀ n, DecidableEq (R n)]
    {S T : ℕ → ℕ} (hT : PolynomiallyBounded T)
    (hcardK : ∀ n, S n + (n + 1) ≤ Fintype.card (K n))
    (hcardR : ∀ n, 2 ^ n ≤ Fintype.card (R n))
    (A : ∀ n, AIROMAdversary (K n × D n) (R n) (S n) (K n × R n) (D n))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (saltedRoPreimageGame (A n))) := by
  refine negligible_of_salted_dyadic_bound (c := 4) hT fun n => ?_
  have hb := airom_saltedRoPreimage_le_defeat (A n) (hA n) (slack := ((n + 1 : ℕ) : ℝ))
    (by positivity) (by exact_mod_cast hcardK n)
  have hR : (2 : ℝ) ^ n ≤ (Fintype.card (R n) : ℝ) := by exact_mod_cast hcardR n
  refine hb.trans (add_le_add ?_ le_rfl)
  rw [Nat.cast_ofNat, mul_div_assoc]
  gcongr

/-- **Asymptotic Salted `AI-ROM` OWF Inversion Security.** Any family of `(S n, T n)`-`AI-ROM`
adversaries with polynomially bounded online query count `T` has negligible inversion probability in
`saltedRoInvertGame` whenever `S n + (n + 1) <= |K n|`, `2 ^ n <= |D n|`, and `2 ^ n <= |R n|`
(covers polynomial-advice / polynomial-salt families as well as larger advice matched by `K n`). -/
theorem negligible_airom_saltedRoInvert
    {K D R : ℕ → Type}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, DecidableEq (K n)]
    [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)] [∀ n, DecidableEq (D n)]
    [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)] [∀ n, DecidableEq (R n)]
    {S T : ℕ → ℕ} (hT : PolynomiallyBounded T)
    (hcardK : ∀ n, S n + (n + 1) ≤ Fintype.card (K n))
    (hcardD : ∀ n, 2 ^ n ≤ Fintype.card (D n))
    (hcardR : ∀ n, 2 ^ n ≤ Fintype.card (R n))
    (A : ∀ n, AIROMAdversary (K n × D n) (R n) (S n) (K n × R n) (D n))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (saltedRoInvertGame (A n))) := by
  refine negligible_of_salted_dyadic_bound (c := 8) hT fun n => ?_
  have hb := airom_saltedRoInvert_le_defeat (A n) (hA n) (slack := ((n + 1 : ℕ) : ℝ))
    (by positivity) (by exact_mod_cast hcardK n)
  have hD : (2 : ℝ) ^ n ≤ (Fintype.card (D n) : ℝ) := by exact_mod_cast hcardD n
  have hR : (2 : ℝ) ^ n ≤ (Fintype.card (R n) : ℝ) := by exact_mod_cast hcardR n
  have hD' : ((T n + 2 : ℕ) : ℝ) / (Fintype.card (D n) : ℝ) ≤
      ((T n + 2 : ℕ) : ℝ) / (2 : ℝ) ^ n := by gcongr
  have hR' : ((T n + 2 : ℕ) : ℝ) / (Fintype.card (R n) : ℝ) ≤
      ((T n + 2 : ℕ) : ℝ) / (2 : ℝ) ^ n := by gcongr
  rw [Nat.cast_ofNat]
  linarith

/-! ### Sharpness: Trivial Salt (`K = Unit`) and Full Salted-Table Attack -/

/-- Embed an unsalted `AIROMAdversary D R S R D` into the trivial-salt space `K = Unit` by
forwarding every query `q : D` to `((), q)`. -/
@[expose] def liftUnitSaltAdversary {D R : Type} {S : ℕ}
    (A : AIROMAdversary D R S R D) : AIROMAdversary (Unit × D) R S (Unit × R) D where
  preprocess H := A.preprocess fun x => H ((), x)
  online σ p := ProbOracleComp.simulate (fun q => ProbOracleComp.query ((), q)) (A.online σ p.2)

private theorem isQueryBounded_simulate_unit {D R α : Type}
    {prog : ProbOracleComp (fun _ : D => R) α} {n : ℕ} (h : prog.IsQueryBounded n) :
    (ProbOracleComp.simulate (fun q : D => (ProbOracleComp.query ((), q) :
      ProbOracleComp (fun _ : Unit × D => R) R)) prog).IsQueryBounded n := by
  induction h with
  | pure a n => exact .pure a n
  | liftBind q cont n _ ih =>
    cases q with
    | inl m =>
      change (ProbOracleComp.simulate (fun q : D => (ProbOracleComp.query ((), q) :
          ProbOracleComp (fun _ : Unit × D => R) R))
        (ProbOracleComp.sample (ProbComp.unifFin m) >>= cont)).IsQueryBounded n
      rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample]
      exact ((IsQueryBounded.sample (ProbComp.unifFin m)).bind ih).mono (by simp)
    | inr q =>
      change (ProbOracleComp.simulate (fun q : D => (ProbOracleComp.query ((), q) :
          ProbOracleComp (fun _ : Unit × D => R) R))
        (ProbOracleComp.query q >>= cont)).IsQueryBounded (n + 1)
      rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
      exact ((IsQueryBounded.query (spec := fun _ : Unit × D => R) ((), q)).bind ih).mono
        (by simp [add_comm])

/-- `liftUnitSaltAdversary` preserves the online query budget `T`. -/
theorem liftUnitSaltAdversary_isQueryBounded {D R : Type} {S T : ℕ}
    {A : AIROMAdversary D R S R D} (hA : A.IsQueryBounded T) :
    (liftUnitSaltAdversary A).IsQueryBounded T :=
  AIROMAdversary.isQueryBounded_of_forall fun σ p =>
    isQueryBounded_simulate_unit (hA.online_bounded σ p.2)

private theorem run_simulate_unit {D R α : Type} (H : Unit × D → R)
    (prog : ProbOracleComp (fun _ : D => R) α) :
    (ProbOracleComp.simulate (fun q => ProbOracleComp.query ((), q)) prog).run
        (fun q => pure (H q)) =
      prog.run (fun x => pure (H ((), x))) := by
  exact ProbOracleComp.interpret_simulate (fun n => ProbComp.unifFin n)
    (fun q => pure (H q)) (fun q => ProbOracleComp.query ((), q)) prog

private theorem uniformOracle_unit_map_eq {D R : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] :
    (uniformOracle (Unit × D) R).map (fun H : Unit × D → R => fun x : D => H ((), x)) =
      uniformOracle D R := by
  let e : (Unit × D → R) ≃ (D → R) :=
    { toFun := fun H x => H ((), x)
      invFun := fun h p => h p.2
      left_inv := fun H => by funext ⟨⟨⟩, x⟩; rfl
      right_inv := fun _ => rfl }
  ext h
  simp only [uniformOracle, PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype]
  rw [Finset.sum_eq_single (e.symm h)]
  · simp [e, Fintype.card_congr e]
  · intro H _ hne
    have hne' : h ≠ fun x => H ((), x) := fun heq => hne (e.injective (by simpa [e] using heq.symm))
    simp [hne']
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

private theorem uniformOfFintype_unit_eq : PMF.uniformOfFintype Unit = PMF.pure () := by
  ext ⟨⟩
  simp [PMF.uniformOfFintype_apply]

/-- **Trivial-salt preimage equivalence.** At `K = Unit`, lifting an unsalted adversary yields the
exact same game distribution as `roPreimageGame`. -/
theorem saltedRoPreimageGame_liftUnitSalt {D R : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] [DecidableEq R] {S : ℕ} (A : AIROMAdversary D R S R D) :
    saltedRoPreimageGame (liftUnitSaltAdversary A) = roPreimageGame A := by
  rw [saltedRoPreimageGame_eq, roPreimageGame_eq, airomGame, airomGame,
    ← uniformOracle_unit_map_eq (D := D) (R := R), PMF.bind_map]
  refine congrArg ((uniformOracle (Unit × D) R).bind ·) (funext fun H => ?_)
  simp only [Function.comp_def, saltedRoPreimageExp, roPreimageExp, liftUnitSaltAdversary,
    run_bind, run_sample, run_query, run_pure, ProbComp.eval_bind, ProbComp.eval_uniform,
    uniformOfFintype_unit_eq, PMF.pure_bind, pure_bind, run_simulate_unit]

/-- **Trivial-salt OWF inversion equivalence.** At `K = Unit`, lifting an unsalted adversary yields
the exact same game distribution as `roInvertGame`. -/
theorem saltedRoInvertGame_liftUnitSalt {D R : Type} [Fintype D] [Nonempty D] [DecidableEq D]
    [Fintype R] [Nonempty R] [DecidableEq R] {S : ℕ} (A : AIROMAdversary D R S R D) :
    saltedRoInvertGame (liftUnitSaltAdversary A) = roInvertGame A := by
  rw [saltedRoInvertGame_eq, roInvertGame_eq, airomGame, airomGame,
    ← uniformOracle_unit_map_eq (D := D) (R := R), PMF.bind_map]
  refine congrArg ((uniformOracle (Unit × D) R).bind ·) (funext fun H => ?_)
  simp only [Function.comp_def, saltedRoInvertExp, roInvertExp, liftUnitSaltAdversary,
    run_bind, run_sample, run_query, run_pure, ProbComp.eval_bind, ProbComp.eval_uniform,
    uniformOfFintype_unit_eq, PMF.pure_bind, pure_bind, run_simulate_unit]

/-- Zero-query full-table preprocessing adversary for salted OWF inversion: when the advice length
`S` suffices to store a salted preimage lookup table `K x R -> D`, `preprocess H` records a
preimage of `y` in slice `k` for every `(k, y)` (when one exists), and `online` returns it with
zero oracle queries. -/
noncomputable def saltedFullTableAdversary {K D R : Type} [Fintype K] [DecidableEq K]
    [Fintype D] [Nonempty D] [Fintype R] [DecidableEq R] {S : ℕ}
    (hS : Fintype.card (K × R → D) ≤ 2 ^ S) : AIROMAdversary (K × D) R S (K × R) D :=
  open scoped Classical in
  let hcard : Fintype.card (K × R → D) ≤ Fintype.card (BitString S) := by
    simpa [Fintype.card_fun] using hS
  let emb : (K × R → D) ↪ BitString S :=
    Classical.choice (Function.Embedding.nonempty_of_card_le hcard)
  let dec : BitString S → (K × R → D) := Function.invFun emb
  let preimageTable (H : K × D → R) : K × R → D := fun p =>
    Function.extend (fun x => H (p.1, x)) id (fun _ => Classical.choice ‹Nonempty D›) p.2
  { preprocess := fun H => emb (preimageTable H)
    online := fun σ p => pure (dec σ p) }

/-- `saltedFullTableAdversary` makes zero online oracle queries. -/
@[simp]
theorem saltedFullTableAdversary_isQueryBounded {K D R : Type} [Fintype K] [DecidableEq K]
    [Fintype D] [Nonempty D] [Fintype R] [DecidableEq R] {S : ℕ}
    (hS : Fintype.card (K × R → D) ≤ 2 ^ S) :
    (saltedFullTableAdversary hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- **Full salted-table preprocessing break.** Whenever `|K x R -> D| <= 2 ^ S` (advice scaling
linearly with `|K|`), the zero-query `saltedFullTableAdversary` inverts `saltedRoInvertGame` with
probability `1`. -/
theorem succProbability_saltedRoInvertGame_fullTable {K D R : Type}
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype D] [Nonempty D] [DecidableEq D]
    [Fintype R] [Nonempty R] [DecidableEq R] {S : ℕ}
    (hS : Fintype.card (K × R → D) ≤ 2 ^ S) :
    Game.succProbability (saltedRoInvertGame (saltedFullTableAdversary hS)) = 1 := by
  classical
  have hcard : Fintype.card (K × R → D) ≤ Fintype.card (BitString S) := by
    simpa [Fintype.card_fun] using hS
  let emb : (K × R → D) ↪ BitString S :=
    Classical.choice (Function.Embedding.nonempty_of_card_le hcard)
  have hgame : saltedRoInvertGame (saltedFullTableAdversary hS) = PMF.pure true := by
    unfold saltedRoInvertGame airomGame saltedRoInvertExp saltedFullTableAdversary
    simp only [run_bind, run_sample, run_query, run_pure, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun k _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun x _ => ?_).trans
      (PMF.bind_const _ _)
    have hex : ∃ d : D, H (k, d) = H (k, x) := ⟨x, rfl⟩
    have hinv (e : (K × R → D) ↪ BitString S) (f : K × R → D) :
        Function.invFun (⇑e) (e f) = f :=
      Function.leftInverse_invFun e.injective f
    simp only [hinv, Function.extend_def, dite_eq_left hex, id_eq, Classical.choose_spec hex,
      decide_true]
  rw [hgame]
  simp [Game.succProbability]

/-! ### Checked Concrete Non-Vacuity and Sharpness Witnesses -/

/-- Non-vacuity witness for salted `AI-ROM` OWF inversion on `K = BitString 8`, `D = BitString 10`,
`R = BitString 10`: at `(S, T, slack) = (64, 1, 2)`, salting yields inversion probability `< 1 / 2`,
while the unsalted bound `2 * (2 * (P + T + 1) / 2^10) + 2^(-2)` at `P = (S + slack) * (T + 2)`
exceeds `1`. -/
private example
    (A : AIROMAdversary (BitString 8 × BitString 10) (BitString 10) 64
      (BitString 8 × BitString 10) (BitString 10))
    (hA : A.IsQueryBounded 1) :
    (1 : ℝ) < 2 * (((((64 + 2) * 3) + 1 + 1 : ℕ) : ℝ) / ((2 ^ 10 : ℕ) : ℝ) +
        ((((64 + 2) * 3) + 1 + 1 : ℕ) : ℝ) / ((2 ^ 10 : ℕ) : ℝ)) + (2 : ℝ) ^ (-(2 : ℝ)) ∧
    (Game.succProbability (saltedRoInvertGame A) : ℝ) < 1 / 2 := by
  have h2pow : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  refine ⟨by rw [h2pow]; norm_num, ?_⟩
  have hcardK : Fintype.card (BitString 8) = 2 ^ 8 := by simp [BitString]
  have hcardD : Fintype.card (BitString 10) = 2 ^ 10 := by simp [BitString]
  have hsalt : (64 : ℝ) + 2 ≤ (Fintype.card (BitString 8) : ℝ) := by rw [hcardK]; norm_num
  have hbound := airom_saltedRoInvert_le_defeat A hA (slack := 2) (by norm_num) hsalt
  rw [hcardD, h2pow] at hbound
  linarith [show (4 : ℝ) * (((1 + 2 : ℕ) : ℝ) / ((2 ^ 10 : ℕ) : ℝ) +
      ((1 + 2 : ℕ) : ℝ) / ((2 ^ 10 : ℕ) : ℝ)) + 1 / 4 < 1 / 2 by norm_num]

/-- Non-vacuity witness for salted `AI-ROM` preimage search on `K = BitString 8`,
`D = R = BitString 10`: at `(S, T, slack) = (64, 1, 2)`, the salted bound is strictly `< 1 / 2`, and
the `BF-ROM` bound strictly improves on the unsalted bound. -/
private example
    (A : AIROMAdversary (BitString 8 × BitString 10) (BitString 10) 64
      (BitString 8 × BitString 10) (BitString 10))
    (hA : A.IsQueryBounded 1) :
    (((132 : ℝ) / (Fintype.card (BitString 8) : ℝ) + ((1 + 1 : ℕ) : ℝ)) /
        (Fintype.card (BitString 10) : ℝ) <
      ((132 + 1 + 1 : ℕ) : ℝ) / (Fintype.card (BitString 10) : ℝ)) ∧
    (Game.succProbability (saltedRoPreimageGame A) : ℝ) < 1 / 2 := by
  have hcardK : Fintype.card (BitString 8) = 2 ^ 8 := by simp [BitString]
  have hcardR : Fintype.card (BitString 10) = 2 ^ 10 := by simp [BitString]
  refine ⟨saltedRoPreimage_bound_lt_unsalted (by rw [hcardK]; norm_num) (by decide), ?_⟩
  have hsalt : (64 : ℝ) + 2 ≤ (Fintype.card (BitString 8) : ℝ) := by rw [hcardK]; norm_num
  have hbound := airom_saltedRoPreimage_le_defeat A hA (slack := 2) (by norm_num) hsalt
  have h2pow : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [hcardR, h2pow] at hbound
  linarith [show (4 : ℝ) * ((1 + 2 : ℕ) : ℝ) / ((2 ^ 10 : ℕ) : ℝ) + 1 / 4 < 1 / 2 by norm_num]

/-- Concrete trivial-salt witness at `K = Unit`, `D = R = BitString 2`, `S = 8`, `T = 0`: lifting
`fullTableAdversary` recovers inversion probability `1`. -/
private example :
    ∃ (hS : Fintype.card (BitString 2 → BitString 2) ≤ 2 ^ 8),
      (liftUnitSaltAdversary (fullTableAdversary hS)).IsQueryBounded 0 ∧
        Game.succProbability
          (saltedRoInvertGame (liftUnitSaltAdversary (fullTableAdversary hS))) = 1 := by
  have hS : Fintype.card (BitString 2 → BitString 2) ≤ 2 ^ 8 := by simp [BitString]
  refine ⟨hS, liftUnitSaltAdversary_isQueryBounded (fullTableAdversary_isQueryBounded hS), ?_⟩
  rw [saltedRoInvertGame_liftUnitSalt, succProbability_roInvertGame_fullTable hS]

/-- Concrete full salted-table break on `K = BitString 1`, `D = R = BitString 2`: `S = 16` advice
bits suffice for `Fintype.card (BitString 1 x BitString 2 -> BitString 2) <= 2 ^ 16` and achieve
zero-query inversion probability `1`. -/
private example :
    ∃ (hS : Fintype.card (BitString 1 × BitString 2 → BitString 2) ≤ 2 ^ 16),
      (saltedFullTableAdversary hS).IsQueryBounded 0 ∧
        Game.succProbability (saltedRoInvertGame (saltedFullTableAdversary hS)) = 1 := by
  have hS : Fintype.card (BitString 1 × BitString 2 → BitString 2) ≤ 2 ^ 16 := by
    simp [BitString]
  exact ⟨hS, saltedFullTableAdversary_isQueryBounded hS,
    succProbability_saltedRoInvertGame_fullTable hS⟩

/-- Concrete asymptotic witness with logarithmic-bit (polynomial-size) salt
`K n = BitString (Nat.log 2 (n ^ 2 + n + 1) + 1)` defeating quadratic advice `S n = n ^ 2` against
linear online queries `T n = n` on `D n = R n = BitString n`. -/
private example
    (A : ∀ n, AIROMAdversary (BitString (Nat.log 2 (n ^ 2 + n + 1) + 1) × BitString n)
      (BitString n) (n ^ 2)
      (BitString (Nat.log 2 (n ^ 2 + n + 1) + 1) × BitString n) (BitString n))
    (hA : ∀ n, (A n).IsQueryBounded n) :
    Negligible (fun n => Game.succProbability (saltedRoInvertGame (A n))) := by
  refine negligible_airom_saltedRoInvert PolynomiallyBounded.id ?_ ?_ ?_ A hA
  · intro n
    have hlt : n ^ 2 + n + 1 < 2 ^ (Nat.log 2 (n ^ 2 + n + 1) + 1) :=
      Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
    have hle : n ^ 2 + (n + 1) ≤ 2 ^ (Nat.log 2 (n ^ 2 + n + 1) + 1) := by omega
    simpa [BitString] using hle
  · intro n; simp [BitString]
  · intro n; simp [BitString]

end Cslib.Crypto.AIROM
