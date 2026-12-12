/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.NineQuarters
public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.StrassenRank
public import CslibFrontier.Computability.Circuit.Frontier.Compiler
public import CslibFrontier.Computability.Circuit.Frontier.TensorRank.ThreeWayCut
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Indicator
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

/-!
# `3`-tensor CP-rank fan-in-`2` circuit lower bounds (`3.041n`)

Rather than sweeping a circuit graph along a `1`D layout into a read-once branching program (`2`-way
matrix rank), this module cuts `Compiler.graph c` once into three vertex parts `V = V₀ ⊔ V₁ ⊔ V₂`
using `exists_balanced_threeWayCut`:

1. **`3`-way network splicing into rectangular matrix multiplication.** Given a coloring
   `col : Compiler.Vertex c → Fin 3` compatible with an input tripartition `p : Fin n → Fin 3`
   (`Compiler.site c i = some v → p i = col v`), the unique satisfying edge assignment of
   `Compiler.network c I Acc` decomposes into three local validity predicates on `V₀, V₁, V₂`
   communicating solely across the three pairwise cuts `E(V₀, V₁)`, `E(V₁, V₂)`, `E(V₂, V₀)`. Over
   any commutative semiring `K`, `partitionThreeTensor K p S` is therefore a tensor restriction of
   `Tensor.mm (|U| ^ |E₂₀|) (|U| ^ |E₀₁|) (|U| ^ |E₁₂|)`. The square bound uses a common
   upper bound on the three cut sizes.
2. **Degree-`≤ 1` input rebalancing and unread-input rank shortcut.** Every input vertex
   `.signal ⟨.input i, hi⟩` in `Compiler.graph c` has degree at most `1`, so greedy single-input
   moves convert the `o(|V|)`-balanced `3`-way cut into an *exact* `BalancedTripartition` (`≥ ⌊n/3⌋`
   inputs per leg) while perturbing each pairwise cut by `o(|V|)`. If the circuit ignores more than
   `2 δ n` inputs, `partitionThreeTensor` already has trivial CP-rank `|U| ^ ((2 / 3 - o(1)) n)`
   without invoking matrix multiplication; otherwise `β₁ ≤ s - n + 2 δ n + 1`.
3. **Wiring `ω ≤ 9 / 4` (`3.041n`).** Combining `exists_rank_mm_le_rpow` with
   `NineQuarters.omega_le_nine_quarters` (`ω(K) ≤ 9 / 4` over every field) and
   `threeWayCapCoefficient ≤ 21773 / 100000` yields `(3041 / 1000 - ε) n < c.innerSize` for every
   fan-in-`2` circuit deciding a `ThreeTensorHard` set (`innerSize_gt_3041_of_threeTensorHard`),
   together with unconditional finite-counting non-vacuity (`exists_threeTensorHard` over arbitrary
   fields and `exists_set_innerSize_gt_3041`).

## Main definitions

* `Cslib.Circuits.Frontier.TensorRank.BalancedTripartition`: an input `3`-coloring
  `p : Fin n → Fin 3` with at least `n / 3` inputs in each part.
* `Cslib.Circuits.Frontier.TensorRank.mergeTripartition`: reassembles `Fin n → U` from its three
  part restrictions.
* `Cslib.Circuits.Frontier.TensorRank.partitionThreeTensor`: the `0-1` order-three tensor of
  `S ⊆ (Fin n → U)` under an input tripartition `p`.
* `Cslib.Circuits.Frontier.TensorRank.ThreeTensorHard`:
  `¬Tensor.Rank r (partitionThreeTensor K p S)` simultaneously across every
  `BalancedTripartition n p`.

## Main results

* `Cslib.Circuits.Frontier.TensorRank.isRestriction_partitionThreeTensor_mm_rectangular` and
  `Cslib.Circuits.Frontier.TensorRank.exists_balanced_rank_of_rectangular_mm`: original
  rectangular splicing and rank transfer with simultaneous input rebalancing.

* `Cslib.Circuits.Frontier.TensorRank.isRestriction_partitionThreeTensor_mm`: `3`-way network
  splicing of a circuit into `Tensor.mm D D D`.
* `Cslib.Circuits.Frontier.TensorRank.exists_threeTensorHard`: nonconstructive finite-counting
  existence of `ThreeTensorHard` sets over *any* field `K` (including `ZMod 2` and `ℚ`).
* `Cslib.Circuits.Frontier.TensorRank.innerSize_gt_of_threeTensorHard`: parametric fan-in-`2` lower
  bound `(1 + 1 / (omega K * threeWayCapCoefficient) - ε) * n < c.innerSize`.
* `Cslib.Circuits.Frontier.TensorRank.innerSize_gt_3041_of_threeTensorHard`: every circuit deciding
  a `ThreeTensorHard` set satisfies `(3041 / 1000 - ε) * n < c.innerSize`.
* `Cslib.Circuits.Frontier.TensorRank.exists_set_innerSize_gt_3041`: end-to-end unconditional
  existence of `U`-ary functions requiring `> (3.041 - ε) n` inner fan-in-`2` gates.
-/

public section

open Real Set

namespace Cslib.Circuits.Frontier.TensorRank

open Cslib.Circuits Cslib.Circuits.Arithmetic.MatrixMultiplication Cslib.Tensor

/-! ### Balanced input tripartitions and `ThreeTensorHard` predicates -/

/-- An input `3`-coloring `p : Fin n → Fin 3` is *balanced* when each color class has size at least
`n / 3`. -/
def BalancedTripartition (n : ℕ) (p : Fin n → Fin 3) : Prop :=
  ∀ c : Fin 3, n / 3 ≤ {i : Fin n | p i = c}.ncard

/-- Characterization of `BalancedTripartition`: every fiber has size at least `n / 3`. -/
theorem balancedTripartition_iff (n : ℕ) (p : Fin n → Fin 3) :
    BalancedTripartition n p ↔ ∀ c : Fin 3, n / 3 ≤ {i : Fin n | p i = c}.ncard := by
  rfl

/-- Reassemble a full input `Fin n → U` from partial assignments on the three fibers of `p`. -/
def mergeTripartition {n : ℕ} {U : Type*} (p : Fin n → Fin 3)
    (x₀ : {i : Fin n // p i = 0} → U)
    (x₁ : {i : Fin n // p i = 1} → U)
    (x₂ : {i : Fin n // p i = 2} → U) (i : Fin n) : U :=
  if h0 : p i = 0 then x₀ ⟨i, h0⟩
  else if h1 : p i = 1 then x₁ ⟨i, h1⟩
  else x₂ ⟨i, by
    rcases hp : p i with ⟨_ | _ | _ | _, hlt⟩
    · exact absurd hp h0
    · exact absurd hp h1
    · rfl
    · omega⟩

/-- The `0-1` order-three tensor over `K` induced by `S : Set (Fin n → U)` under an input
tripartition `p : Fin n → Fin 3`. -/
noncomputable def partitionThreeTensor (K : Type*) [Zero K] [One K]
    {n : ℕ} {U : Type*} (p : Fin n → Fin 3) (S : Set (Fin n → U)) :
    Tensor K ({i : Fin n // p i = 0} → U) ({i : Fin n // p i = 1} → U)
      ({i : Fin n // p i = 2} → U) :=
  open Classical in
  fun x₀ x₁ x₂ => if mergeTripartition p x₀ x₁ x₂ ∈ S then 1 else 0

/-- Evaluation of `partitionThreeTensor K p S` on partial assignments `(x₀, x₁, x₂)`. -/
theorem partitionThreeTensor_apply (K : Type*) [Zero K] [One K] {n : ℕ} {U : Type*}
    (p : Fin n → Fin 3) (S : Set (Fin n → U))
    (x₀ : {i : Fin n // p i = 0} → U) (x₁ : {i : Fin n // p i = 1} → U)
    (x₂ : {i : Fin n // p i = 2} → U) :
    partitionThreeTensor K p S x₀ x₁ x₂ =
      open Classical in if mergeTripartition p x₀ x₁ x₂ ∈ S then 1 else 0 := by
  rfl

/-- A subset `S ⊆ (Fin n → U)` is *`3`-tensor hard* at CP-rank `r` over `K` if for *every* balanced
input tripartition `p`, `partitionThreeTensor K p S` does not have CP-rank `≤ r`. -/
@[expose] def ThreeTensorHard (K : Type*) [CommSemiring K] {n : ℕ} {U : Type*}
    (r : ℕ) (S : Set (Fin n → U)) : Prop :=
  ∀ p : Fin n → Fin 3, BalancedTripartition n p → ¬Tensor.Rank r (partitionThreeTensor K p S)

/-- `mergeTripartition` reads `x₀` on fiber `0`. -/
@[simp] theorem mergeTripartition_apply_zero {n : ℕ} {U : Type*} (p : Fin n → Fin 3)
    (x₀ : {i : Fin n // p i = 0} → U) (x₁ : {i : Fin n // p i = 1} → U)
    (x₂ : {i : Fin n // p i = 2} → U) {i : Fin n} (h0 : p i = 0) :
    mergeTripartition p x₀ x₁ x₂ i = x₀ ⟨i, h0⟩ := by
  simp [mergeTripartition, h0]

/-- `mergeTripartition` reads `x₁` on fiber `1`. -/
@[simp] theorem mergeTripartition_apply_one {n : ℕ} {U : Type*} (p : Fin n → Fin 3)
    (x₀ : {i : Fin n // p i = 0} → U) (x₁ : {i : Fin n // p i = 1} → U)
    (x₂ : {i : Fin n // p i = 2} → U) {i : Fin n} (h1 : p i = 1) :
    mergeTripartition p x₀ x₁ x₂ i = x₁ ⟨i, h1⟩ := by
  simp [mergeTripartition, h1]

/-- `mergeTripartition` reads `x₂` on fiber `2`. -/
@[simp] theorem mergeTripartition_apply_two {n : ℕ} {U : Type*} (p : Fin n → Fin 3)
    (x₀ : {i : Fin n // p i = 0} → U) (x₁ : {i : Fin n // p i = 1} → U)
    (x₂ : {i : Fin n // p i = 2} → U) {i : Fin n} (h2 : p i = 2) :
    mergeTripartition p x₀ x₁ x₂ i = x₂ ⟨i, h2⟩ := by
  simp [mergeTripartition, h2]

private theorem finThreeCases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  fin_cases k <;> decide

private def mergeTripartitionEquiv {n : ℕ} {U : Type*} (p : Fin n → Fin 3) :
    (({i : Fin n // p i = 0} → U) × ({i : Fin n // p i = 1} → U) ×
      ({i : Fin n // p i = 2} → U)) ≃ (Fin n → U) where
  toFun := fun ⟨x₀, x₁, x₂⟩ => mergeTripartition p x₀ x₁ x₂
  invFun x := (fun i => x i.val, fun i => x i.val, fun i => x i.val)
  left_inv := fun ⟨x₀, x₁, x₂⟩ => by ext ⟨i, hi⟩ <;> simp [hi]
  right_inv x := funext fun i => by rcases finThreeCases (p i) with hp | hp | hp <;> simp [hp]

private theorem ncard_parts_sum {n : ℕ} (p : Fin n → Fin 3) :
    {i : Fin n | p i = 0}.ncard + {i : Fin n | p i = 1}.ncard +
      {i : Fin n | p i = 2}.ncard = n := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (f := p) (s := Finset.univ) (t := Finset.univ)
    fun _ _ => Finset.mem_univ _
  simp only [Finset.card_univ, Fintype.card_fin, Fin.sum_univ_three] at h
  simp only [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  omega

private theorem BalancedTripartition.ncard_le {n : ℕ} {p : Fin n → Fin 3}
    (hp : BalancedTripartition n p) (c : Fin 3) :
    {i : Fin n | p i = c}.ncard ≤ n / 3 + 2 := by
  have hsum := ncard_parts_sum p
  have h0 := hp 0; have h1 := hp 1; have h2 := hp 2
  fin_cases c <;> dsimp only [Fin.reduceFinMk] <;> omega

/-! ### Non-vacuity: counting existence of `ThreeTensorHard` sets over arbitrary fields -/

/-- **Existence of `ThreeTensorHard` sets over any field `K`.** By union-bounding
`card_rank_indicatorThreeTensor_le` over all balanced `p : Fin n → Fin 3` (`≤ 3 ^ n` partitions),
whenever `3 ^ n * (3 * |U| ^ n + 1) ^ (3 * r * |U| ^ (n / 3 + 2)) < 2 ^ (|U| ^ n)`, there exists
`S : Set (Fin n → U)` satisfying `ThreeTensorHard K r S` (nonconstructive finite counting). -/
theorem exists_threeTensorHard (K : Type*) [Field K] {n : ℕ} {U : Type*} [Fintype U]
    (hU : 1 ≤ Fintype.card U) {r : ℕ}
    (hcount :
      3 ^ n * (3 * Fintype.card U ^ n + 1) ^ (3 * r * Fintype.card U ^ (n / 3 + 2)) <
        2 ^ (Fintype.card U ^ n)) :
    ∃ S : Set (Fin n → U), ThreeTensorHard K r S := by
  classical
  set q := Fintype.card U
  let BadP (p : Fin n → Fin 3) : Finset (Finset (Fin n → U)) :=
    Finset.univ.filter fun S => Tensor.Rank r (partitionThreeTensor K p (S : Set (Fin n → U)))
  let BalFin : Finset (Fin n → Fin 3) := Finset.univ.filter (BalancedTripartition n)
  have hBadP_le (p : Fin n → Fin 3) (hp : p ∈ BalFin) :
      (BadP p).card ≤ (3 * q ^ n + 1) ^ (3 * r * q ^ (n / 3 + 2)) := by
    have hbal : BalancedTripartition n p := (Finset.mem_filter.mp hp).2
    let X₀ := {i : Fin n // p i = 0} → U
    let X₁ := {i : Fin n // p i = 1} → U
    let X₂ := {i : Fin n // p i = 2} → U
    let eqv := mergeTripartitionEquiv (U := U) p
    have hbij : (BadP p).card =
        (Finset.univ.filter fun T : Finset (X₀ × X₁ × X₂) =>
          Tensor.Rank r (indicatorThreeTensor K (T : Set (X₀ × X₁ × X₂)))).card := by
      refine Finset.card_equiv (Equiv.finsetCongr eqv).symm fun S => ?_
      have hten : indicatorThreeTensor K (X₀ := X₀) (X₁ := X₁) (X₂ := X₂)
          ↑((Equiv.finsetCongr eqv).symm S) = partitionThreeTensor K (U := U) p ↑S := by
        funext x₀ x₁ x₂
        simp only [indicatorThreeTensor, partitionThreeTensor, Equiv.finsetCongr_symm,
          Equiv.finsetCongr_apply, Finset.mem_coe, Finset.mem_map_equiv, Equiv.symm_symm]
        rfl
      simp only [BadP, Finset.mem_filter, Finset.mem_univ, true_and, hten]
    rw [hbij]
    have hcard_prod : Fintype.card X₀ * Fintype.card X₁ * Fintype.card X₂ = q ^ n := by
      simpa only [X₀, X₁, X₂, q, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
        mul_assoc] using Fintype.card_congr eqv
    have hcard_part (c : Fin 3) : Fintype.card ({i : Fin n // p i = c} → U) ≤ q ^ (n / 3 + 2) := by
      have hsub : Fintype.card {i : Fin n // p i = c} = {i : Fin n | p i = c}.ncard :=
        (Nat.card_eq_fintype_card (α := {i : Fin n // p i = c})).symm.trans
          (Nat.card_coe_set_eq {i : Fin n | p i = c})
      rw [Fintype.card_fun, hsub]
      exact Nat.pow_le_pow_right hU (hbal.ncard_le c)
    refine (card_rank_indicatorThreeTensor_le K X₀ X₁ X₂ r).trans ?_
    rw [hcard_prod]
    exact Nat.pow_le_pow_right (by omega) <| by
      have hsum : Fintype.card X₀ + Fintype.card X₁ + Fintype.card X₂ ≤ 3 * q ^ (n / 3 + 2) := by
        have := hcard_part 0; have := hcard_part 1; have := hcard_part 2
        dsimp only [X₀, X₁, X₂]; omega
      nlinarith only [hsum]
  by_contra! hall
  refine hcount.not_ge ?_
  calc 2 ^ (q ^ n)
      = (Finset.univ : Finset (Finset (Fin n → U))).card := by
        simp [Fintype.card_finset, q]
    _ ≤ (BalFin.biUnion BadP).card := Finset.card_le_card fun S _ => by
        obtain ⟨p, hbal, hrk⟩ : ∃ p, BalancedTripartition n p ∧
            Tensor.Rank r (partitionThreeTensor K p (S : Set (Fin n → U))) := by
          simpa [ThreeTensorHard] using hall S
        exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hbal⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ S, hrk⟩⟩
    _ ≤ ∑ p ∈ BalFin, (BadP p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ BalFin, (3 * q ^ n + 1) ^ (3 * r * q ^ (n / 3 + 2)) := Finset.sum_le_sum hBadP_le
    _ ≤ 3 ^ n * (3 * q ^ n + 1) ^ (3 * r * q ^ (n / 3 + 2)) := by
        simpa using (Finset.card_filter_le _ _).trans (by simp)

/-- **Asymptotic existence of `ThreeTensorHard` sets.** For any field `K`, finite alphabet `U` with
`2 ≤ |U|`, and `δ > 0`, for all sufficiently large `n` there exists `S : Set (Fin n → U)` that is
`ThreeTensorHard` at rank `⌊(|U| : ℝ) ^ ((2 / 3 - δ) * n)⌋₊`. -/
private theorem exists_threeTensorHard_eventually (K : Type*) [Field K] {U : Type*} [Fintype U]
    (hU : 2 ≤ Fintype.card U) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ S : Set (Fin n → U),
        ThreeTensorHard K ⌊(Fintype.card U : ℝ) ^ ((2 / 3 - δ) * (n : ℝ))⌋₊ S := by
  set q : ℕ := Fintype.card U
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  set b : ℝ := (q : ℝ) ^ δ
  have hb_gt1 : 1 < b := Real.one_lt_rpow hq_gt1 hδ
  have hb_pos : 0 < b := by positivity
  have hlim {c t : ℝ} (hc : 1 < c) (ht : 0 < t) :
      ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) / c ^ n < t := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt 1 hc).eventually (gt_mem_nhds ht)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((hlim hq_gt1 (by norm_num : (0 : ℝ) < 1 / 4)).and
      ((hlim hb_gt1 (by positivity : (0 : ℝ) < 1 / (12 * (q : ℝ) ^ 3))).and
        (Filter.eventually_ge_atTop 4)))
  refine ⟨N₀, fun n hn => exists_threeTensorHard K (by omega : 1 ≤ q) ?_⟩
  obtain ⟨hd1, hd2, hn4⟩ := hN₀ n hn
  set r := ⌊(q : ℝ) ^ ((2 / 3 - δ) * (n : ℝ))⌋₊
  set M := 3 * r * q ^ (n / 3 + 2)
  have h3_pow : 3 ^ n ≤ 2 ^ (2 * n) := by rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) n
  have hbase_le : 3 * q ^ n + 1 ≤ 2 ^ (q * (n + 2)) := calc
    3 * q ^ n + 1 ≤ 4 * q ^ n := by have := Nat.one_le_pow n q (by omega); omega
    _ ≤ q ^ 2 * q ^ n := Nat.mul_le_mul_right _ (by nlinarith only [hU])
    _ = q ^ (n + 2) := by rw [← pow_add, add_comm]
    _ ≤ (2 ^ q) ^ (n + 2) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ (q * (n + 2)) := (pow_mul 2 q (n + 2)).symm
  refine (calc 3 ^ n * (3 * q ^ n + 1) ^ M
      ≤ 2 ^ (2 * n) * (2 ^ (q * (n + 2))) ^ M := by gcongr
    _ = 2 ^ (2 * n + q * (n + 2) * M) := by rw [← pow_mul, ← pow_add]).trans_lt
      (Nat.pow_lt_pow_right (by decide : 1 < 2) ?_)
  suffices hreal : ((2 * n + q * (n + 2) * M : ℕ) : ℝ) < ((q ^ n : ℕ) : ℝ) by exact_mod_cast hreal
  push_cast
  have hM_real : (M : ℝ) ≤ 3 * (q : ℝ) ^ 2 * ((q : ℝ) ^ n / b ^ n) := by
    have hr_le : (r : ℝ) ≤ (q : ℝ) ^ ((2 / 3 - δ) * (n : ℝ)) := Nat.floor_le (by positivity)
    have hqn3 : (q : ℝ) ^ (n / 3 + 2 : ℕ) ≤ (q : ℝ) ^ 2 * (q : ℝ) ^ ((n : ℝ) / 3) := by
      have : ((n / 3 : ℕ) : ℝ) ≤ (n : ℝ) / 3 := by exact_mod_cast Nat.cast_div_le
      real_log
    calc (M : ℝ) = 3 * (r : ℝ) * (q : ℝ) ^ (n / 3 + 2 : ℕ) := by dsimp [M]; push_cast; ring
      _ ≤ 3 * (q : ℝ) ^ ((2 / 3 - δ) * (n : ℝ)) * ((q : ℝ) ^ 2 * (q : ℝ) ^ ((n : ℝ) / 3)) := by
          gcongr
      _ = 3 * (q : ℝ) ^ 2 * ((q : ℝ) ^ n / b ^ n) := by real_log [b]
  have hterm1 : 2 * (n : ℝ) < 1 / 2 * (q : ℝ) ^ n := by
    have := (div_lt_iff₀ (pow_pos hq_pos n)).mp hd1; linarith
  have hterm2 : (q : ℝ) * ((n : ℝ) + 2) * (M : ℝ) < 1 / 2 * (q : ℝ) ^ n := by
    have hn_add2 : (n : ℝ) + 2 ≤ 2 * (n : ℝ) := by cast_linarith
    calc (q : ℝ) * ((n : ℝ) + 2) * (M : ℝ)
        ≤ (q : ℝ) * (2 * (n : ℝ)) * (3 * (q : ℝ) ^ 2 * ((q : ℝ) ^ n / b ^ n)) := by gcongr
      _ = 6 * (q : ℝ) ^ 3 * ((n : ℝ) / b ^ n) * (q : ℝ) ^ n := by ring
      _ < 6 * (q : ℝ) ^ 3 * (1 / (12 * (q : ℝ) ^ 3)) * (q : ℝ) ^ n := by gcongr
      _ = 1 / 2 * (q : ℝ) ^ n := by field_simp; ring
  linarith

/-! ### `3`-way network splicing into matrix multiplication -/

private abbrev crossCut {V E : Type*} (G : Multigraph V E) (col : V → Fin 3) (k : Fin 3) : Set E :=
  G.edgeCut {v | col v = k} ∩ G.edgeCut {v | col v = k + 1}

section Splicing

/-- **`3`-way splicing into rectangular matrix multiplication.** Let `c : Circuit σ n 1` be a
circuit over a finite nonempty alphabet `U`, `col : Compiler.Vertex c → Fin 3` a vertex
`3`-coloring, and `p : Fin n → Fin 3` an input `3`-coloring compatible with `Compiler.site c`
(`site c i = some v → p i = col v`). If every pairwise edge cut
`G.edgeCut {v | col v = k} ∩ G.edgeCut {v | col v = k + 1}` has size at most `B k`, then over *any*
commutative semiring `K`, `partitionThreeTensor K p {x | c.eval I x 0 ∈ Acc 0}` is a restriction of
`Tensor.mm (|U| ^ B 2) (|U| ^ B 0) (|U| ^ B 1)`. -/
theorem isRestriction_partitionThreeTensor_mm_rectangular (K : Type*) [CommSemiring K]
    {σ : Signature} {n : ℕ} {U : Type*} [Fintype U] [Nonempty U]
    (c : Circuit σ n 1) (I : Interpretation σ U) (Acc : Fin 1 → Set U)
    (col : Compiler.Vertex c → Fin 3) (p : Fin n → Fin 3)
    (hcompat : ∀ i v, Compiler.site c i = some v → p i = col v) {B : Fin 3 → ℕ}
    (hcut : ∀ k : Fin 3,
      ((Compiler.graph c).edgeCut {v | col v = k} ∩
        (Compiler.graph c).edgeCut {v | col v = k + 1}).ncard ≤ B k) :
    Tensor.IsRestriction
      (partitionThreeTensor K p {x | c.eval I x 0 ∈ Acc 0})
      (Tensor.mm (Fintype.card U ^ B 2) (Fintype.card U ^ B 0) (Fintype.card U ^ B 1) :
        Tensor K _ _ _) := by
  classical
  set G := Compiler.graph c
  set N_net := Compiler.network c I Acc
  set S_acc : Set (Fin n → U) := {x | c.eval I x 0 ∈ Acc 0}
  obtain ⟨u₀⟩ := ‹Nonempty U›
  have : Fintype (Compiler.Edge c) := Fintype.ofFinite _
  let CutE (k : Fin 3) := {e : Compiler.Edge c // e ∈ crossCut G col k}
  -- Extend a single fiber with `u₀` elsewhere; color-`k` constraints only read fiber `k`.
  let extendInput (k : Fin 3) (xk : {i : Fin n // p i = k} → U) (i : Fin n) : U :=
    if h : p i = k then xk ⟨i, h⟩ else u₀
  -- Local validity on color `k`: some edge assignment satisfies every color-`k` vertex and matches
  -- the boundary values on the two incident cuts `k + 2` and `k`.
  let Valid (k : Fin 3) (xk : {i : Fin n // p i = k} → U)
      (a_prev : CutE (k + 2) → U) (a_curr : CutE k → U) : Prop :=
    ∃ β : Compiler.Edge c → U,
      (∀ v, col v = k → N_net.Constraint v (extendInput k xk) β) ∧
      (∀ e, β e.val = a_prev e) ∧ (∀ e, β e.val = a_curr e)
  have mem_crossCut {m : Fin 3} {e : Compiler.Edge c}
      (h : (col (G.src e) = m ∧ col (G.tgt e) = m + 1) ∨
        (col (G.src e) = m + 1 ∧ col (G.tgt e) = m)) : e ∈ crossCut G col m := by
    have hne : m ≠ m + 1 := by fin_cases m <;> decide
    rcases h with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;>
      exact ⟨by simp [Multigraph.mem_edgeCut, hs, ht, hne.symm],
             by simp [Multigraph.mem_edgeCut, hs, ht, hne]⟩
  -- Global splicing: local validity on all three colors iff `x ∈ S_acc` and cuts match `trace`.
  have valid_iff (x : Fin n → U) (a : ∀ k : Fin 3, CutE k → U) :
      (∀ k, Valid k (fun i => x i.val) (a (k + 2)) (a k)) ↔
        x ∈ S_acc ∧ ∀ k e, a k e = c.program.trace I x e.val.signal.val := by
    constructor
    · intro h
      choose β hC hprev hcurr using h
      have hprev' (k : Fin 3) (e : CutE k) : β (k + 1) e.val = a k e := by
        rcases finThreeCases k with rfl | rfl | rfl; exacts [hprev 1 e, hprev 2 e, hprev 0 e]
      let β' (e : Compiler.Edge c) : U := β (col (G.src e)) e
      have hagree (k : Fin 3) {e : Compiler.Edge c}
          (he : col (G.src e) = k ∨ col (G.tgt e) = k) : β' e = β k e := by
        rcases eq_or_ne (col (G.src e)) k with hj | hjk
        · simp [β', hj]
        · have ht : col (G.tgt e) = k := he.resolve_left hjk
          have hstep : ∀ a b : Fin 3, a ≠ b → b = a + 1 ∨ a = b + 1 := by decide
          rcases hstep (col (G.src e)) k hjk with rfl | hj
          · have hec := mem_crossCut (m := col (G.src e)) (Or.inl ⟨rfl, ht⟩)
            exact (hcurr _ ⟨e, hec⟩).trans (hprev' _ ⟨e, hec⟩).symm
          · have hec := mem_crossCut (m := k) (Or.inr ⟨hj, ht⟩)
            simp only [β', hj]
            exact (hprev' k ⟨e, hec⟩).trans (hcurr k ⟨e, hec⟩).symm
      have hsat : N_net.Satisfies x β' := fun v =>
        N_net.constraint_congr v _ x _ _
          (fun i hi => by simp [extendInput, hcompat i v hi])
          (fun e he => (hagree (col v) (he.imp (congrArg col) (congrArg col))).symm)
          (hC (col v) v rfl)
      obtain ⟨hacc, htr⟩ := Compiler.satisfies_iff.mp hsat
      refine ⟨hacc 0, fun k e => ?_⟩
      have hinc : col (G.src e.val) = k ∨ col (G.tgt e.val) = k := by
        have h := e.property.1; simp only [Multigraph.mem_edgeCut, mem_ofPred_eq] at h; tauto
      exact (hcurr k e).symm.trans ((hagree k hinc).symm.trans (congrFun htr e.val))
    · rintro ⟨hx, ha⟩ k
      exact ⟨fun e => c.program.trace I x e.signal.val, fun v hv =>
        N_net.constraint_congr v x _ _ _
          (fun i hi => by simp [extendInput, (hcompat i v hi).trans hv]) (fun _ _ => rfl)
          (Compiler.satisfies_trace (fun o => Subsingleton.elim (0 : Fin 1) o ▸ hx) v),
        fun e => (ha _ e).symm, fun e => (ha _ e).symm⟩
  -- Each cut has its own alphabet of boundary assignments.
  let D (k : Fin 3) := Fintype.card U ^ B k
  have emb (k : Fin 3) : (CutE k → U) ↪ Fin (D k) := Classical.choice <|
    Function.Embedding.nonempty_of_card_le <| by
      rw [Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card (α := CutE k),
        Nat.card_coe_set_eq]
      exact Nat.pow_le_pow_right Fintype.card_pos (hcut k)
  let enc (k : Fin 3) (xk : {i : Fin n // p i = k} → U)
      (i_prev : Fin (D (k + 2))) (i_curr : Fin (D k)) : K :=
    if ∃ a_prev a_curr, emb (k + 2) a_prev = i_prev ∧ emb k a_curr = i_curr ∧
      Valid k xk a_prev a_curr then 1 else 0
  refine ⟨Matrix.of fun ij x₀ => enc 0 x₀ ij.1 ij.2,
    Matrix.of fun jk x₁ => enc 1 x₁ jk.1 jk.2, Matrix.of fun x₂ ik => enc 2 x₂ ik.2 ik.1, ?_⟩
  funext x₀ x₁ x₂
  obtain ⟨x, hx⟩ := (mergeTripartitionEquiv (U := U) p).symm.surjective (x₀, x₁, x₂)
  cases hx
  have hmerge : mergeTripartition p (fun i => x i.val) (fun i => x i.val) (fun i => x i.val) = x :=
    (mergeTripartitionEquiv p).right_inv x
  let tr (k : Fin 3) : CutE k → U := fun e => c.program.trace I x e.val.signal.val
  have hall_iff (i₂ : Fin (D 2)) (i₀ : Fin (D 0)) (i₁ : Fin (D 1)) :
      ((∃ a₂ a₀, emb 2 a₂ = i₂ ∧ emb 0 a₀ = i₀ ∧ Valid 0 (fun i => x i.val) a₂ a₀) ∧
        (∃ a₀ a₁, emb 0 a₀ = i₀ ∧ emb 1 a₁ = i₁ ∧ Valid 1 (fun i => x i.val) a₀ a₁) ∧
        (∃ a₁ a₂, emb 1 a₁ = i₁ ∧ emb 2 a₂ = i₂ ∧ Valid 2 (fun i => x i.val) a₁ a₂)) ↔
        x ∈ S_acc ∧ i₂ = emb 2 (tr 2) ∧ i₀ = emb 0 (tr 0) ∧ i₁ = emb 1 (tr 1) := by
    constructor
    · rintro ⟨⟨a₂, a₀, rfl, rfl, hv0⟩, ⟨a₀', a₁, he0, rfl, hv1⟩, ⟨a₁', a₂', he1, he2, hv2⟩⟩
      obtain ⟨rfl, rfl, rfl⟩ : a₀ = a₀' ∧ a₂ = a₂' ∧ a₁ = a₁' :=
        ⟨(emb 0).injective he0.symm, (emb 2).injective he2.symm, (emb 1).injective he1.symm⟩
      let a : ∀ k : Fin 3, CutE k → U := Fin.cons a₀ (Fin.cons a₁ (Fin.cons a₂ finZeroElim))
      obtain ⟨hx, htr⟩ := (valid_iff x a).mp fun k => by
        rcases finThreeCases k with rfl | rfl | rfl; exacts [hv0, hv1, hv2]
      exact ⟨hx, congrArg (emb 2) (funext (htr 2)), congrArg (emb 0) (funext (htr 0)),
        congrArg (emb 1) (funext (htr 1))⟩
    · rintro ⟨hx, rfl, rfl, rfl⟩
      have hv := (valid_iff x tr).mpr ⟨hx, fun _ _ => rfl⟩
      exact ⟨⟨_, _, rfl, rfl, hv 0⟩, ⟨_, _, rfl, rfl, hv 1⟩, ⟨_, _, rfl, rfl, hv 2⟩⟩
  simp only [Tensor.restrict, Tensor.mm_apply, partitionThreeTensor, hmerge, Fintype.sum_prod_type,
    ite_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [Matrix.of_apply, enc, Fin.reduceAdd, ite_zero_mul_ite_zero, mul_one, and_assoc,
    hall_iff]
  by_cases hx : x ∈ S_acc
  · simp [hx, ite_and]
  · simp [hx]

/-- **`3`-way circuit splicing into square matrix multiplication.** Let `c : Circuit σ n 1` be a
circuit over a finite nonempty alphabet `U`, `col : Compiler.Vertex c → Fin 3` a vertex
`3`-coloring, and `p : Fin n → Fin 3` an input `3`-coloring compatible with `Compiler.site c`
(`site c i = some v → p i = col v`). If every pairwise edge cut
`G.edgeCut {v | col v = k} ∩ G.edgeCut {v | col v = k + 1}` has size at most `B`, then over *any*
commutative semiring `K`, `partitionThreeTensor K p {x | c.eval I x 0 ∈ Acc 0}` is a restriction of
`Tensor.mm (|U| ^ B) (|U| ^ B) (|U| ^ B)`. -/
theorem isRestriction_partitionThreeTensor_mm (K : Type*) [CommSemiring K]
    {σ : Signature} {n : ℕ} {U : Type*} [Fintype U] [Nonempty U]
    (c : Circuit σ n 1) (I : Interpretation σ U) (Acc : Fin 1 → Set U)
    (col : Compiler.Vertex c → Fin 3) (p : Fin n → Fin 3)
    (hcompat : ∀ i v, Compiler.site c i = some v → p i = col v) {B : ℕ}
    (hcut : ∀ k : Fin 3,
      ((Compiler.graph c).edgeCut {v | col v = k} ∩
        (Compiler.graph c).edgeCut {v | col v = k + 1}).ncard ≤ B) :
    Tensor.IsRestriction
      (partitionThreeTensor K p {x | c.eval I x 0 ∈ Acc 0})
      (Tensor.mm (Fintype.card U ^ B) (Fintype.card U ^ B) (Fintype.card U ^ B) :
        Tensor K _ _ _) :=
  isRestriction_partitionThreeTensor_mm_rectangular K c I Acc col p hcompat
    (B := fun _ => B) hcut

end Splicing

/-! ### Degree-`≤ 1` input-vertex rebalancing and unread-input rank shortcut -/

section Rebalancing

/-- Recoloring a single vertex `v₀` of degree at most `1` increases any pairwise cut
`crossCut G col k` by at most `1`. -/
private theorem ncard_crossCut_update_le {V E : Type*} [Finite E] [DecidableEq V]
    (G : Multigraph V E) (col : V → Fin 3) {v₀ : V} (hdeg1 : (G.incidenceSet v₀).ncard ≤ 1)
    (c_new k : Fin 3) :
    (crossCut G (Function.update col v₀ c_new) k).ncard ≤ (crossCut G col k).ncard + 1 := by
  have hsub : crossCut G (Function.update col v₀ c_new) k ⊆
      crossCut G col k ∪ G.incidenceSet v₀ := by
    intro e he
    by_cases hinc : e ∈ G.incidenceSet v₀
    · exact Or.inr hinc
    · left
      rw [Multigraph.mem_incidenceSet, not_or] at hinc
      simp only [crossCut, mem_inter_iff, Multigraph.mem_edgeCut, mem_ofPred_eq,
        Function.update_of_ne hinc.1, Function.update_of_ne hinc.2] at he ⊢
      exact he
  exact ((ncard_le_ncard hsub (toFinite _)).trans (ncard_union_le _ _)).trans
    (Nat.add_le_add_left hdeg1 _)

/-- Moving the point `i₀` of a finite domain to the fiber over `a` changes the size of the fiber
over `k` by the indicator of entering it minus the indicator of leaving it. -/
private theorem ncard_update_fiber {α β : Type*} [Finite α] [DecidableEq α] [DecidableEq β]
    (p : α → β) (i₀ : α) (a k : β) :
    {i | Function.update p i₀ a i = k}.ncard + (if p i₀ = k then 1 else 0) =
      {i | p i = k}.ncard + (if a = k then 1 else 0) := by
  have key (f : α → β) :
      {i | f i = k}.ncard = ({i | f i = k} \ {i₀}).ncard + if f i₀ = k then 1 else 0 := by
    split_ifs with h
    · exact (ncard_sdiff_singleton_add_one h).symm
    · rw [sdiff_singleton_eq_self (show i₀ ∉ {i | f i = k} from h), add_zero]
  have hdiff : {i | Function.update p i₀ a i = k} \ {i₀} = {i | p i = k} \ {i₀} := by
    ext i; by_cases hi : i = i₀ <;> simp [hi]
  rw [key (Function.update p i₀ a), key p, hdiff, Function.update_self]
  ring

/-- **Greedy single-input rebalancing.** Any `(p, col)` compatible with `Compiler.site c` can be
adjusted in at most `∑ k, (n / 3 - #{i | p i = k})` single-input moves to satisfy
`BalancedTripartition n p'`, increasing each pairwise edge cut by at most that deficit. -/
private theorem exists_rebalanced_coloring {σ : Signature} {n : ℕ} (c : Circuit σ n 1) :
    ∀ (fuel : ℕ) (p : Fin n → Fin 3) (col : Compiler.Vertex c → Fin 3),
      (∀ i v, Compiler.site c i = some v → p i = col v) →
      (∑ k : Fin 3, (n / 3 - {i : Fin n | p i = k}.ncard)) ≤ fuel →
      ∃ (p' : Fin n → Fin 3) (col' : Compiler.Vertex c → Fin 3),
        BalancedTripartition n p' ∧
        (∀ i v, Compiler.site c i = some v → p' i = col' v) ∧
        (∀ k : Fin 3,
          (crossCut (Compiler.graph c) col' k).ncard ≤
            (crossCut (Compiler.graph c) col k).ncard + fuel)
  | 0, p, col, hcompat, hfuel => by
      refine ⟨p, col, fun k => ?_, hcompat, fun k => by simp⟩
      rw [Fin.sum_univ_three] at hfuel
      fin_cases k <;> dsimp only [Fin.reduceFinMk] <;> omega
  | fuel + 1, p, col, hcompat, hfuel => by
      classical
      by_cases hbal : BalancedTripartition n p
      · exact ⟨p, col, hbal, hcompat, fun _ => Nat.le_add_right _ _⟩
      · obtain ⟨k_lo, hk_lo⟩ : ∃ k, {i : Fin n | p i = k}.ncard < n / 3 := by
          simpa [BalancedTripartition] using hbal
        -- Since the three parts sum to `n ≥ 3 * (n / 3)`, some `k_hi` has size `≥ n / 3 + 1`.
        obtain ⟨k_hi, hk_hi⟩ : ∃ k_hi : Fin 3, n / 3 + 1 ≤ {i : Fin n | p i = k_hi}.ncard := by
          by_contra! hall
          have := ncard_parts_sum p
          have := hall 0; have := hall 1; have := hall 2
          fin_cases k_lo <;> dsimp only [Fin.reduceFinMk] at hk_lo <;> omega
        have hlo_ne_hi : k_lo ≠ k_hi := fun h => by subst h; omega
        obtain ⟨i₀, hi₀⟩ :=
          (ncard_pos (toFinite _)).mp (by omega : 0 < {i : Fin n | p i = k_hi}.ncard)
        let p₁ := Function.update p i₀ k_lo
        let col₁ : Compiler.Vertex c → Fin 3 :=
          match Compiler.site c i₀ with
          | none => col
          | some v₀ => Function.update col v₀ k_lo
        have hcompat₁ : ∀ i v, Compiler.site c i = some v → p₁ i = col₁ v := by
          intro i v hsite
          rcases eq_or_ne i i₀ with rfl | hii₀
          · simp [p₁, col₁, hsite]
          · simp only [p₁, Function.update_of_ne hii₀]
            rcases hs₀ : Compiler.site c i₀ with _ | v₀
            · simpa [col₁, hs₀] using hcompat i v hsite
            · have hv_ne : v ≠ v₀ := by
                obtain ⟨_, rfl⟩ := Compiler.site_eq_some hsite
                obtain ⟨_, rfl⟩ := Compiler.site_eq_some hs₀
                simpa using hii₀
              simpa [col₁, hs₀, Function.update_of_ne hv_ne] using hcompat i v hsite
        -- Moving `i₀` from part `k_hi` to part `k_lo` lowers the deficit by `1`.
        have hfib (k : Fin 3) : {i : Fin n | p₁ i = k}.ncard + (if k_hi = k then 1 else 0) =
            {i : Fin n | p i = k}.ncard + (if k_lo = k then 1 else 0) :=
          (mem_ofPred_eq.mp hi₀) ▸ ncard_update_fiber p i₀ k_lo k
        have hdef_step :
            (∑ k : Fin 3, (n / 3 - {i : Fin n | p₁ i = k}.ncard)) + 1 =
              ∑ k : Fin 3, (n / 3 - {i : Fin n | p i = k}.ncard) := by
          have h0 := hfib 0; have h1 := hfib 1; have h2 := hfib 2
          rw [Fin.sum_univ_three, Fin.sum_univ_three]
          fin_cases k_lo <;> fin_cases k_hi <;> simp at hlo_ne_hi hk_lo hk_hi h0 h1 h2 ⊢ <;> omega
        have hcut_step (k : Fin 3) :
            (crossCut (Compiler.graph c) col₁ k).ncard ≤
              (crossCut (Compiler.graph c) col k).ncard + 1 := by
          dsimp only [col₁]
          rcases hs₀ : Compiler.site c i₀ with _ | v₀
          · exact Nat.le_add_right _ _
          · exact ncard_crossCut_update_le (Compiler.graph c) col
              (Compiler.ncard_incidenceSet_site_le_one hs₀) k_lo k
        obtain ⟨p', col', hbal', hcompat', hcut'⟩ :=
          exists_rebalanced_coloring c fuel p₁ col₁ hcompat₁ (by omega)
        exact ⟨p', col', hbal', hcompat', fun k => (hcut' k).trans (by have := hcut_step k; omega)⟩

/-- Transfer a rectangular multiplication rank bound to a balanced tripartition. Each of
the three supplied cut budgets is increased by the total input deficit. The multiplication
dimensions follow the cyclic order `20, 01, 12`, since the first factor sees cuts `20` and `01`.
Already balanced input legs incur no increase. -/
theorem exists_balanced_rank_of_rectangular_mm (K : Type*) [CommSemiring K]
    {σ : Signature} {n : ℕ} {U : Type*} [Fintype U] [Nonempty U]
    (c : Circuit σ n 1) (I : Interpretation σ U) (Acc : Fin 1 → Set U)
    (col : Compiler.Vertex c → Fin 3) (p : Fin n → Fin 3)
    (hcompat : ∀ i v, Compiler.site c i = some v → p i = col v) {B : Fin 3 → ℕ}
    (hcut : ∀ k : Fin 3,
      ((Compiler.graph c).edgeCut {v | col v = k} ∩
        (Compiler.graph c).edgeCut {v | col v = k + 1}).ncard ≤ B k) (r : ℕ) :
    let deficit := ∑ k : Fin 3, (n / 3 - {i : Fin n | p i = k}.ncard)
    let D := fun k => Fintype.card U ^ (B k + deficit)
    Tensor.Rank r (Tensor.mm (D 2) (D 0) (D 1) : Tensor K _ _ _) →
      ∃ p' : Fin n → Fin 3, BalancedTripartition n p' ∧
        Tensor.Rank r (partitionThreeTensor K p' {x | c.eval I x 0 ∈ Acc 0}) := by
  intro deficit D hmm
  obtain ⟨p', col', hbal, hcompat', hcuts⟩ :=
    exists_rebalanced_coloring c deficit p col hcompat le_rfl
  refine ⟨p', hbal, Tensor.Rank.of_isRestriction
    (isRestriction_partitionThreeTensor_mm_rectangular K c I Acc col' p' hcompat'
      (B := fun k => B k + deficit) ?_) hmm⟩
  exact fun k => (hcuts k).trans (Nat.add_le_add_right (hcut k) _)

/-- **Low-read-count rank shortcut.** If a circuit `c : Circuit σ n 1` reads only `m` of its `n`
inputs, there exists a `BalancedTripartition n p` under which
`partitionThreeTensor K p {x | c.eval I x 0 ∈ Acc 0}` has CP-rank at most
`|U| ^ (2 * (m / 3 + 1))`. -/
private theorem exists_balanced_rank_of_read_ncard (K : Type*) [CommSemiring K]
    {σ : Signature} {n : ℕ} {U : Type*} [Fintype U] [Nonempty U]
    (c : Circuit σ n 1) (I : Interpretation σ U) (Acc : Fin 1 → Set U) :
    ∃ p : Fin n → Fin 3, BalancedTripartition n p ∧
      Tensor.Rank (Fintype.card U ^ (2 * ((Compiler.network c I Acc).read.ncard / 3 + 1)))
        (partitionThreeTensor K p {x | c.eval I x 0 ∈ Acc 0}) := by
  classical
  set R_set := (Compiler.network c I Acc).read
  set m := R_set.ncard
  -- Order `Fin n` with `R_set` first, then assign `idx i % 3`.
  let R_fin := R_set.toFinset
  have hcard_R : R_fin.card = m := (Set.ncard_eq_toFinset_card' R_set).symm
  let eqvIdx : Fin n ≃ Fin n :=
    ((Equiv.sumCompl (· ∈ R_fin)).symm.trans
      ((R_fin.equivFin.sumCongr (Fintype.equivFin _)).trans finSumFinEquiv)).trans
      (finCongr (by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
        have := R_fin.card_le_univ; simp only [Fintype.card_fin] at this; omega))
  have hidx_lt {i : Fin n} (hi : i ∈ R_fin) : (eqvIdx i).val < m := by
    simp only [eqvIdx, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hi,
      Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left, finCongr_apply,
      Fin.val_cast, Fin.val_castAdd]
    exact hcard_R ▸ Fin.isLt _
  let p (i : Fin n) : Fin 3 := ⟨(eqvIdx i).val % 3, Nat.mod_lt _ (by norm_num)⟩
  -- 1. `p` is a `BalancedTripartition`: each mod-`3` class in `Fin n` has size `≥ n / 3`.
  have hbal : BalancedTripartition n p := fun c => by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    let f : Fin (n / 3) → {i : Fin n | p i = c} := fun t =>
      ⟨eqvIdx.symm ⟨3 * t.val + c.val, by omega⟩, by simp [p, Fin.ext_iff]⟩
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f fun t₁ t₂ h => by
      have := congrArg (fun x => (eqvIdx x.val).val) h
      simp only [f, Equiv.apply_symm_apply] at this
      exact Fin.ext (by omega)
  -- 2. On `R_set`, each mod-`3` class has size `≤ m / 3 + 1`.
  have hread_part_le (c : Fin 3) : Fintype.card {i : Fin n // p i = c ∧ i ∈ R_set} ≤ m / 3 + 1 := by
    let toQuot (x : {i : Fin n // p i = c ∧ i ∈ R_set}) : Fin (m / 3 + 1) :=
      ⟨(eqvIdx x.val).val / 3, by have := hidx_lt (Set.mem_toFinset.mpr x.property.2); omega⟩
    simpa using Fintype.card_le_of_injective toQuot fun x₁ x₂ hq => by
      have hdiv : (eqvIdx x₁.val).val / 3 = (eqvIdx x₂.val).val / 3 := congrArg Fin.val hq
      have hmod1 : (eqvIdx x₁.val).val % 3 = c.val := congrArg Fin.val x₁.property.1
      have hmod2 : (eqvIdx x₂.val).val % 3 = c.val := congrArg Fin.val x₂.property.1
      exact Subtype.ext (eqvIdx.injective (Fin.ext (by omega)))
  -- 3. `partitionThreeTensor K p S` factors through the read coordinates of fibers `0` and `1`.
  refine ⟨p, hbal, ?_⟩
  obtain ⟨u_def⟩ := ‹Nonempty U›
  let proj (k : Fin 3) (xk : {i : Fin n // p i = k} → U) : {i : Fin n // p i = k ∧ i ∈ R_set} → U :=
    fun j => xk ⟨j.val, j.property.1⟩
  let lift (k : Fin 3) (yk : {i : Fin n // p i = k ∧ i ∈ R_set} → U) : {i : Fin n // p i = k} → U :=
    fun i => if hi : i.val ∈ R_set then yk ⟨i.val, i.property, hi⟩ else u_def
  have hten_eq : partitionThreeTensor K p {x | c.eval I x 0 ∈ Acc 0} =
      fun x₀ x₁ x₂ => partitionThreeTensor K p {x | c.eval I x 0 ∈ Acc 0}
        (lift 0 (proj 0 x₀)) (lift 1 (proj 1 x₁)) x₂ := by
    funext x₀ x₁ x₂
    have hacc_eq : {x : Fin n → U | c.eval I x 0 ∈ Acc 0} =
        (Compiler.network c I Acc).accepted := by
      rw [Compiler.accepted_network]; ext x; simp [Fin.forall_fin_one]
    have hmem : (mergeTripartition p x₀ x₁ x₂ ∈ {x | c.eval I x 0 ∈ Acc 0}) =
        (mergeTripartition p (lift 0 (proj 0 x₀)) (lift 1 (proj 1 x₁)) x₂ ∈
          {x | c.eval I x 0 ∈ Acc 0}) := by
      rw [hacc_eq]
      refine (Compiler.network c I Acc).dependsOn_read fun i (hi : i ∈ R_set) => ?_
      rcases finThreeCases (p i) with hp | hp | hp <;> simp [hp, lift, proj, hi]
    simp only [partitionThreeTensor, hmem]
  rw [hten_eq]
  refine (rank_of_factors_left_mid (K := K) (proj 0) (proj 1)
    fun y₀ y₁ x₂ => partitionThreeTensor K p _ (lift 0 y₀) (lift 1 y₁) x₂).mono ?_
  simp only [Fintype.card_fun, ← pow_add]
  exact Nat.pow_le_pow_right Fintype.card_pos
    (by have := hread_part_le 0; have := hread_part_le 1; omega)

end Rebalancing

/-! ### Fan-in-`2` circuit lower bounds (`innerSize_gt_of_threeTensorHard` & `3.041n`) -/

/-- **Parametric fan-in-`2` circuit lower bound from `ThreeTensorHard`.** Over any
field `K`, for every `ε > 0` there is `δ > 0` and `N₀ : ℕ` (depending only on
`K`, `|U|`, and `ε`) such that for all `n ≥ N₀`, every fan-in-`2` circuit deciding a
`ThreeTensorHard` set at CP-rank `⌊|U| ^ ((2 / 3 - δ) * n)⌋₊` has strictly more than
`(1 + 1 / (omega K * threeWayCapCoefficient) - ε) * n` inner gates.

Each of the three pairwise edge cuts has size `B ≈ (2 / 3) · threeWayCapCoefficient · (s - n)`, so
`Tensor.mm (|U| ^ B) (|U| ^ B) (|U| ^ B)` has rank `|U| ^ ((2 / 3) · omega K ·
threeWayCapCoefficient · (s - n) + o(n))`. Requiring this exponent to reach `(2 / 3) n` cancels the
factor of `2 / 3` and gives `s ≥ (1 + 1 / (omega K * threeWayCapCoefficient) - o(1)) n`. -/
theorem innerSize_gt_of_threeTensorHard (K : Type*) [Field K]
    {U : Type*} [Fintype U] (hU : 2 ≤ Fintype.card U) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ {σ : Signature} {n : ℕ}, N₀ ≤ n →
      ∀ {S : Set (Fin n → U)},
        ThreeTensorHard K ⌊(Fintype.card U : ℝ) ^ ((2 / 3 - δ) * (n : ℝ))⌋₊ S →
        ∀ (c : Circuit σ n 1) (I : Interpretation σ U) (Acc : Fin 1 → Set U),
          c.FanInAtMost 2 → (∀ x, c.eval I x 0 ∈ Acc 0 ↔ x ∈ S) →
          (1 + 1 / (omega K * threeWayCapCoefficient) - ε) * (n : ℝ) < (c.innerSize : ℝ) := by
  have : Nonempty U := Fintype.card_pos_iff.mp (by omega)
  set q : ℕ := Fintype.card U
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq_gt1
  have hω_ge2 : (2 : ℝ) ≤ omega K := two_le_omega K
  have hω_pos : 0 < omega K := by linarith only [hω_ge2]
  have hcap_pos : 0 < threeWayCapCoefficient := threeWayCapCoefficient_pos
  set L_coef : ℝ := 1 + 1 / (omega K * threeWayCapCoefficient)
  set gap : ℝ := 2 / 3 * omega K * threeWayCapCoefficient * ε
  have hgap_pos : 0 < gap := by positivity
  set δ : ℝ := min (gap / (7 * omega K + 4)) (1 / 12)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  set τ : ℝ := omega K + δ
  obtain ⟨c_mm, hc_mm_pos, h_mm⟩ := exists_rank_mm_le_rpow K (τ := τ) (by dsimp [τ]; linarith)
  set ξ : ℝ := δ / (16 * (L_coef + 1))
  have hξ_pos : 0 < ξ := by positivity
  obtain ⟨C₀, hcut3⟩ := exists_balanced_threeWayCut hξ_pos
  set K_const : ℝ := τ * (4 * (C₀ : ℝ) + 1) + |Real.log c_mm| / Real.log (q : ℝ) + 2
  set N₀ : ℕ := max ⌈K_const / δ⌉₊ 3
  refine ⟨δ, hδ_pos, N₀, fun {σ n} hn {S} hHard c I Acc hfan hdec => ?_⟩
  have hn3 : 3 ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_K : K_const ≤ δ * (n : ℝ) := by
    have h1 : K_const / δ ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ _).trans hn))
    linarith only [(div_le_iff₀ hδ_pos).mp h1]
  have hS_eq : {x : Fin n → U | c.eval I x 0 ∈ Acc 0} = S := Set.ext hdec
  by_contra! hs_le
  set m := (Compiler.network c I Acc).read.ncard
  -- Case split on whether `m < (1 - 3 * δ) * n` (low-read shortcut) or not.
  by_cases hm_low : (m : ℝ) < (1 - 3 * δ) * (n : ℝ)
  · obtain ⟨p, hbal, hrk⟩ := exists_balanced_rank_of_read_ncard K c I Acc
    rw [hS_eq] at hrk
    refine hHard p hbal (hrk.mono (Nat.le_floor ?_))
    rw [Nat.cast_pow, ← Real.rpow_natCast (q : ℝ)]
    refine Real.rpow_le_rpow_of_exponent_le hq_gt1.le ?_
    have hdiv3 : ((m / 3 : ℕ) : ℝ) ≤ (m : ℝ) / 3 := by exact_mod_cast Nat.cast_div_le
    have hrem : 0 ≤ τ * (4 * (C₀ : ℝ) + 1) + |Real.log c_mm| / Real.log (q : ℝ) := by positivity
    cast_linarith [hm_low, hdiv3, hn_K, hrem]
  · -- High-read case: `(1 - 3 * δ) * n ≤ m`.
    push Not at hm_low
    set G := Compiler.graph c
    -- Balance the sites `A_in` of read inputs by `exists_balanced_threeWayCut`.
    let v_in (i : Fin n) : Compiler.Vertex c := (Compiler.site c i).getD (.output 0)
    let A_in : Set (Compiler.Vertex c) := v_in '' (Compiler.network c I Acc).read
    have hA_in_card : A_in.ncard = m := InjOn.ncard_image fun i hi j hj h => by
      rw [Compiler.read_network] at hi hj
      simpa [v_in, Compiler.site_of_reach hi, Compiler.site_of_reach hj] using h
    obtain ⟨col₀, hbal₀, hcut₀⟩ :=
      hcut3 G Compiler.loopless (Compiler.connected c) (Compiler.maxDegreeLE le_rfl hfan) A_in
    let p₀ (i : Fin n) : Fin 3 := col₀ (v_in i)
    have hcompat₀ : ∀ i v, Compiler.site c i = some v → p₀ i = col₀ v :=
      fun i v hs => by simp [p₀, v_in, hs]
    -- Bound the rebalancing deficit `fuel := ∑ k, (n / 3 - #{i | p₀ i = k})`.
    set V_card : ℝ := (Nat.card (Compiler.Vertex c) : ℝ)
    set fuel : ℕ := ∑ k : Fin 3, (n / 3 - {i : Fin n | p₀ i = k}.ncard)
    have hdef_part (k : Fin 3) :
        ((n / 3 - {i : Fin n | p₀ i = k}.ncard : ℕ) : ℝ) ≤
          δ * (n : ℝ) + ξ * V_card + (C₀ : ℝ) := by
      have hpart : (A_in ∩ {v | col₀ v = k}).ncard ≤ {i : Fin n | p₀ i = k}.ncard :=
        (ncard_le_ncard (by rintro _ ⟨⟨i, -, rfl⟩, hk⟩; exact ⟨i, hk, rfl⟩)
          (toFinite _)).trans ncard_image_le
      have hb_abs := hA_in_card ▸ neg_le_of_abs_le (hbal₀ k)
      by_cases hab : {i : Fin n | p₀ i = k}.ncard ≤ n / 3
      · rw [Nat.cast_sub hab]
        cast_linarith [hb_abs, hpart, hm_low, Nat.div_mul_le_self n 3]
      · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]; positivity
    have hfuel_le : (fuel : ℝ) ≤ 3 * δ * (n : ℝ) + 3 * ξ * V_card + 3 * (C₀ : ℝ) := by
      simp only [fuel, Fin.sum_univ_three, Nat.cast_add]
      linarith only [hdef_part 0, hdef_part 1, hdef_part 2]
    -- Rebalance `p₀` to an exact `BalancedTripartition n p'` and splice into `Tensor.mm`.
    obtain ⟨p', col', hbal', hcompat', hcut'⟩ :=
      exists_rebalanced_coloring c fuel p₀ col₀ hcompat₀ le_rfl
    let c_sz (k : Fin 3) : ℕ := (crossCut G col' k).ncard
    set B : ℕ := Finset.univ.sup c_sz
    have hrestr : IsRestriction (partitionThreeTensor K p' S)
        (Tensor.mm (q ^ B) (q ^ B) (q ^ B)) :=
      hS_eq ▸ isRestriction_partitionThreeTensor_mm K c I Acc col' p' hcompat' fun k =>
        Finset.le_sup (f := c_sz) (Finset.mem_univ k)
    -- Bound `(B : ℝ)` in terms of `n`, multiply by `τ = omega K + δ`, and apply `h_mm (q ^ B)`.
    have h4ξV : 4 * ξ * V_card ≤ δ * (n : ℝ) := by
      have hV_real : V_card ≤ 4 * (L_coef + 1) * (n : ℝ) := by
        dsimp only [V_card]
        cast_nlinarith [Compiler.card_vertex_le (c := c) hfan, hs_le, hε, hn_pos]
      calc 4 * ξ * V_card ≤ 4 * ξ * (4 * (L_coef + 1) * (n : ℝ)) := by gcongr
        _ = δ * (n : ℝ) := by dsimp only [ξ, L_coef]; field_simp; ring
    set α : ℝ := 2 / 3 * threeWayCapCoefficient * (L_coef - 1 - ε)
    have hB_real : (B : ℝ) ≤ (α + 7 * δ) * (n : ℝ) + (4 * (C₀ : ℝ) + 1) := by
      have hcyc : (G.cycleRank : ℝ) ≤ (L_coef - 1 - ε) * (n : ℝ) + (3 * δ * (n : ℝ) + 1) := by
        dsimp only [G, m]
        cast_linarith [Compiler.cycleRank_add_ncard_read_le I Acc hfan (Compiler.connected c),
          hs_le, hm_low]
      obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty c_sz
      rw [show B = c_sz k from hk]
      dsimp only [α, c_sz]
      cast_linarith [hcut' k, hcut₀ k, hfuel_le, h4ξV,
        mul_le_of_le_one_left (by positivity : 0 ≤ 3 * δ * (n : ℝ) + 1)
          (by linarith only [threeWayCapCoefficient_le_21773] : 2 / 3 * threeWayCapCoefficient ≤ 1),
        mul_le_mul_of_nonneg_left hcyc (by positivity : 0 ≤ 2 / 3 * threeWayCapCoefficient)]
    have hωα : omega K * α = 2 / 3 - gap := by dsimp only [α, L_coef, gap]; field_simp; ring
    have hτ_slope : τ * (α + 7 * δ) ≤ 2 / 3 - 2 * δ := by
      have hα_le1 : α ≤ 1 := by nlinarith only [hωα, hω_ge2, hgap_pos]
      have hδ_mul : (7 * omega K + 4) * δ ≤ gap :=
        (le_div_iff₀' (by positivity)).mp (min_le_left _ _)
      have hcoef : 7 * omega K + α + 7 * δ + 2 ≤ 7 * omega K + 4 := by
        linarith only [hα_le1, min_le_right (gap / (7 * omega K + 4)) (1 / 12)]
      dsimp only [τ]
      linarith only [hωα, hδ_mul, mul_le_mul_of_nonneg_left hcoef hδ_pos.le]
    have hexp_tot :
        Real.log c_mm / Real.log (q : ℝ) + (B : ℝ) * τ ≤ (2 / 3 - δ) * (n : ℝ) := by
      dsimp only [K_const] at hn_K
      linarith only [mul_le_mul_of_nonneg_right hB_real (by positivity : 0 ≤ τ),
        mul_le_mul_of_nonneg_right hτ_slope hn_pos.le,
        div_le_div_of_nonneg_right (le_abs_self (Real.log c_mm)) hlog_pos.le, hn_K]
    obtain ⟨r_mm, hr_mm_le, hrank_mm⟩ := h_mm (q ^ B) (Nat.one_le_pow B q (by omega))
    refine hHard p' hbal'
      ((Rank.of_isRestriction hrestr hrank_mm).mono (Nat.le_floor (hr_mm_le.trans ?_)))
    real_log [hexp_tot]

/-- **A `3.041n` fan-in-`2` circuit lower bound for sets satisfying `ThreeTensorHard`.** Combining
`omega_le_nine_quarters` (`ω(K) ≤ 9 / 4` over any field `K`) and
`circuitThreshold_gt_3041` (`3041 / 1000 < 1 + 4 / (9 * threeWayCapCoefficient)`) into
`innerSize_gt_of_threeTensorHard` yields `(3041 / 1000 - ε) * n < c.innerSize`. -/
theorem innerSize_gt_3041_of_threeTensorHard (K : Type*) [Field K]
    {U : Type*} [Fintype U] (hU : 2 ≤ Fintype.card U) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ {σ : Signature} {n : ℕ}, N₀ ≤ n →
      ∀ {S : Set (Fin n → U)},
        ThreeTensorHard K ⌊(Fintype.card U : ℝ) ^ ((2 / 3 - δ) * (n : ℝ))⌋₊ S →
        ∀ (c : Circuit σ n 1) (I : Interpretation σ U) (Acc : Fin 1 → Set U),
          c.FanInAtMost 2 → (∀ x, c.eval I x 0 ∈ Acc 0 ↔ x ∈ S) →
          (3041 / 1000 - ε) * (n : ℝ) < (c.innerSize : ℝ) := by
  obtain ⟨δ, hδ, N₀, hlb⟩ := innerSize_gt_of_threeTensorHard K hU hε
  have hcoef : 3041 / 1000 ≤ 1 + 1 / (omega K * threeWayCapCoefficient) := by
    have hdiv : 4 / (9 * threeWayCapCoefficient) ≤ 1 / (omega K * threeWayCapCoefficient) := by
      have hω_pos : 0 < omega K := by linarith only [two_le_omega K]
      have hcap_pos := threeWayCapCoefficient_pos
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [omega_le_nine_quarters K, hcap_pos]
    linarith only [circuitThreshold_gt_3041, hdiv]
  refine ⟨δ, hδ, N₀, fun {σ n} hn {S} hHard c I Acc hfan hdec => ?_⟩
  exact (mul_le_mul_of_nonneg_right (by linarith only [hcoef]) (Nat.cast_nonneg n)).trans_lt
    (hlb hn hHard c I Acc hfan hdec)

/-- **End-to-end unconditional existence of `U`-ary functions requiring `> (3.041 - ε) n` inner
fan-in-`2` gates.** Instantiates `innerSize_gt_3041_of_threeTensorHard` over `ℚ` together with the
finite-counting witness `exists_threeTensorHard_eventually ℚ`. Note that `S` is a nonconstructive
counting witness (independent of the circuit signature `σ`, interpretation `I`, and acceptance set
`Acc`), not a polynomial-time explicit function family. -/
theorem exists_set_innerSize_gt_3041 {U : Type*} [Fintype U] (hU : 2 ≤ Fintype.card U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ S : Set (Fin n → U),
        ∀ {σ : Signature} (c : Circuit σ n 1) (I : Interpretation σ U) (Acc : Fin 1 → Set U),
          c.FanInAtMost 2 → (∀ x, c.eval I x 0 ∈ Acc 0 ↔ x ∈ S) →
          (3041 / 1000 - ε) * (n : ℝ) < (c.innerSize : ℝ) := by
  obtain ⟨δ, hδ, N₁, hlb⟩ := innerSize_gt_3041_of_threeTensorHard ℚ hU hε
  obtain ⟨N₂, hex⟩ := exists_threeTensorHard_eventually ℚ hU hδ
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  obtain ⟨S, hHard⟩ := hex n ((le_max_right N₁ N₂).trans hn)
  exact ⟨S, fun c I Acc hfan hdec => hlb ((le_max_left N₁ N₂).trans hn) hHard c I Acc hfan hdec⟩

end Cslib.Circuits.Frontier.TensorRank
