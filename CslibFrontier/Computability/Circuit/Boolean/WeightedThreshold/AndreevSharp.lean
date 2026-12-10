/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Andreev
public import CslibFrontier.Foundations.BooleanAnalysis.OddForm
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.LinearCombination

/-!
# Sharp `(5/16 + o(1)) n^2` and two-blocks depth-two threshold circuits for Andreev's function

This module proves the score identity and constructs explicit depth-two weighted threshold circuits
in the `depthTwoInputs` model computing Andreev's function `andreev b m` [Andreev1987] exactly:

1. **Sharper score identity**: `andreevSharpScore` and its closed form `andreevSharpScore_eq` and
   sign margin `andreevSharpScore_margin`, proved via character sums over odd-parity forms in
   `Foundations.BooleanAnalysis.OddForm`.
2. **Exact `(5/16 + o(1)) n^2` circuit**: `andreevSharpCircuit b m` computes `andreev b m`
   (`computes_andreevSharpCircuit`) with `N (N - 1) / 2 + b N (m + α) / 2 + 2 (N - 1) + 2 α b +
   3 b m + ⌈b m / 2⌉` sign-coherent integer-weight bottom gates (`size_andreevSharpCircuit`,
   `size_andreevSharpCircuit_of_balanced`, `isSignCoherent_andreevSharpBottomOp`) and explicit
   polynomial weight bounds (`abs_weight_andreevSharpCircuit_le`).
3. **Two address blocks**: `andreevTwoBlocksCircuit m` computes `andreev 2 m`
   (`computes_andreevTwoBlocksCircuit`) with `4 ⌈m / 2⌉ + m` sign-coherent integer-weight bottom
   gates (`size_andreevTwoBlocksCircuit`, `isSignCoherent_andreevTwoBlocksBottomOp`).

The mathematics is original, AI-assisted work under #4640, following C. Reitwiessner's unpublished
draft *Depth-Two Threshold Circuits for Andreev's Function* (Theorem 5, Appendix A, and Remark
"Two address blocks", not publicly accessible; correspondence is not verifiable by third parties).

## Main definitions

* `Cslib.Circuits.Boolean.WeightedThreshold.andreevSharpScore`,
  `Cslib.Circuits.Boolean.WeightedThreshold.andreevSharpAmp`,
  `Cslib.Circuits.Boolean.WeightedThreshold.andreevSharpMult`,
  `Cslib.Circuits.Boolean.WeightedThreshold.andreevSharpW`,
  `Cslib.Circuits.Boolean.WeightedThreshold.andreevSharpLoad`,
  `Cslib.Circuits.Boolean.WeightedThreshold.andreevSharpRange`,
  `Cslib.Circuits.Boolean.WeightedThreshold.andreevSharpKappa`,
  `Cslib.Circuits.Boolean.WeightedThreshold.andreevRidge`,
  `Cslib.Circuits.Boolean.WeightedThreshold.blockParities`: sharper score ingredients.
* `Cslib.Circuits.Boolean.WeightedThreshold.AndreevSharpIndex`,
  `Cslib.Circuits.Boolean.WeightedThreshold.andreevSharpCircuit`: `(5/16 + o(1)) n^2` circuit.
* `Cslib.Circuits.Boolean.WeightedThreshold.AndreevTwoBlocksIndex`,
  `Cslib.Circuits.Boolean.WeightedThreshold.andreevTwoBlocksCircuit`: two-blocks circuit.

## Main results

* `Cslib.Circuits.Boolean.WeightedThreshold.andreevSharpScore_eq`,
  `Cslib.Circuits.Boolean.WeightedThreshold.andreevSharpScore_margin`: closed form and margin.
* `Cslib.Circuits.Boolean.WeightedThreshold.computes_andreevSharpCircuit`,
  `Cslib.Circuits.Boolean.WeightedThreshold.size_andreevSharpCircuit`,
  `Cslib.Circuits.Boolean.WeightedThreshold.size_andreevSharpCircuit_of_balanced`,
  `Cslib.Circuits.Boolean.WeightedThreshold.size_andreevSharpCircuit_floor_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.isSignCoherent_andreevSharpBottomOp`,
  `Cslib.Circuits.Boolean.WeightedThreshold.abs_weight_andreevSharpCircuit_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.abs_threshold_andreevSharpCircuit_le`:
  exactness, gate count, sign coherence, and weight bounds for `andreevSharpCircuit`.
* `Cslib.Circuits.Boolean.WeightedThreshold.computes_andreevTwoBlocksCircuit`,
  `Cslib.Circuits.Boolean.WeightedThreshold.size_andreevTwoBlocksCircuit`,
  `Cslib.Circuits.Boolean.WeightedThreshold.isSignCoherent_andreevTwoBlocksBottomOp`:
  exactness, gate count, and sign coherence for `andreevTwoBlocksCircuit`.

## References

* [A. E. Andreev, *On a method for obtaining more than quadratic effective lower bounds for the
  complexity of π-schemes*][Andreev1987]
* [cslib-frontier#4640](https://github.com/cslib-community/cslib-frontier/issues/4640):
  original AI-assisted work, following C. Reitwiessner, *Depth-Two Threshold Circuits for
  Andreev's Function* (unpublished draft, not publicly accessible), Theorem 5, Appendix A, and
  Remark "Two address blocks".
-/

/-! ## The sharper score for Andreev's function -/

@[expose] public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open BitString Finset

/-! ### The sharper score -/

section Score

variable (b m : ℕ)

/-- The amplification `α = ⌊(m - 1) / 2⌋` (with `α = 0` for `m = 0`). -/
def andreevSharpAmp (m : ℕ) : ℕ :=
  (m - 1) / 2

/-- The table multiplier `μ_c`: `0` at the zero address, `1 + α` at weight-one addresses and `1`
elsewhere. -/
def andreevSharpMult (c : BitString b) : ℕ :=
  if c = 0 then 0 else if IsSingle c then 1 + andreevSharpAmp m else 1

/-- `W_S = ∑_{c : S · c odd} μ_c x_c`, the amplified count of table ones at odd addresses. -/
def andreevSharpW (x : BitString b → Bool) (S : Finset (Fin b)) : ℕ :=
  ∑ c, andreevSharpMult b m c * (x c).toNat * (parityOn S c).toNat

/-- The global load `w = 2 ∑_c μ_c x_c + ∑_i s_i`, which equals `2 z + 2 α E + σ`. -/
def andreevSharpLoad (x : BitString b → Bool) (s : Fin b → ℕ) : ℕ :=
  2 * (∑ c, andreevSharpMult b m c * (x c).toNat) + ∑ i, s i

/-- The range `R = 2 (2 ^ b - 1) + 2 α b + b m` of the load. -/
def andreevSharpRange : ℕ :=
  2 * (2 ^ b - 1) + 2 * andreevSharpAmp m * b + b * m

/-- The coefficient shift `κ_S = -4 (2 α + 1) (b - 2 |S|)`. -/
def andreevSharpKappa (S : Finset (Fin b)) : ℤ :=
  -4 * (2 * andreevSharpAmp m + 1) * (b - 2 * #S)

/-- The ridge function `r_κ(u) = -8 ⌈u / 2⌉ ^ 2 + κ ⌈u / 2⌉`. -/
def andreevRidge (κ u : ℤ) : ℤ :=
  -8 * ((u + 1) / 2) ^ 2 + κ * ((u + 1) / 2)

/-- The parity vector of block counts. -/
def blockParities (s : Fin b → ℕ) : BitString b :=
  fun i => decide (s i % 2 = 1)

variable {b} in
/-- A truth-table bit as a real number. -/
abbrev tableVal (x : BitString b → Bool) (c : BitString b) : ℝ :=
  (x c).toNat

/-- **The sharper score** (preprint, Appendix A, equation `eq:bestscore`): for table bits `x` and
block counts `s`,
`P = 2N + ∑_S r_S(2 W_S + t_S) + (N / 2)(w² + ∑ s_i²) + 4 N z - 2 N (α² + 1) E - 2 α N σ
  + 2 N (1 + α) ∑_i x_{e_i} s_i - N (R + 4) x_0 [b = 0]`.
The sum runs over all `S`; the empty set contributes `r(0) = 0`. -/
noncomputable def andreevSharpScore (x : BitString b → Bool) (s : Fin b → ℕ) : ℝ :=
  let N : ℝ := 2 ^ b
  let α : ℝ := andreevSharpAmp m
  2 * N + (∑ S, (andreevRidge (andreevSharpKappa b m S)
      (2 * andreevSharpW b m x S + ∑ i ∈ S, s i) : ℝ)) +
    N / 2 * ((andreevSharpLoad b m x s : ℝ) ^ 2 + ∑ i, (s i : ℝ) ^ 2) +
    4 * N * (∑ c, if c = 0 then 0 else tableVal x c) -
    2 * N * (α ^ 2 + 1) * (∑ i, tableVal x (Pi.single i true)) - 2 * α * N * (∑ i, (s i : ℝ)) +
    2 * N * (1 + α) * (∑ i, tableVal x (Pi.single i true) * s i) -
    N * (andreevSharpRange b m + 4) * tableVal x 0 *
      (if blockParities b s = 0 then 1 else 0)

end Score

/-! ### Closed form of the score -/

section ClosedForm

variable {b m : ℕ}

/-- `4 r_κ(u) = -8 G ^ 2 + 2 κ G` with `G = u + (u mod 2) = 2 ⌈u / 2⌉`. -/
theorem four_mul_andreevRidge (κ : ℤ) (u : ℕ) :
    4 * andreevRidge κ u = -8 * ((u + u % 2 : ℕ) : ℤ) ^ 2 + 2 * κ * (u + u % 2 : ℕ) := by
  have h : ((u + u % 2 : ℕ) : ℤ) = 2 * (((u : ℤ) + 1) / 2) := by push_cast; omega
  rw [h, andreevRidge]; ring

/-- The parity of a block sum is the parity of the block parities. -/
theorem sum_mod_two_eq_toNat_parityOn (s : Fin b → ℕ) (S : Finset (Fin b)) :
    (∑ i ∈ S, s i) % 2 = (parityOn S (blockParities b s)).toNat := by
  induction S using Finset.induction_on with
  | empty => simp [parityOn]
  | insert i S hi ih =>
    rw [sum_insert hi, parityOn_insert hi, Nat.add_mod, ih]
    simp only [blockParities]
    rcases Nat.mod_two_eq_zero_or_one (s i) with h | h <;>
      cases parityOn S (blockParities b s) <;> simp [h]

/-- The real multiplier: `μ_c = [c ≠ 0] + α [c has weight one]`. -/
theorem cast_andreevSharpMult (c : BitString b) :
    (andreevSharpMult b m c : ℝ) =
      (if c = 0 then 0 else 1) + andreevSharpAmp m * onSingles 1 c := by
  rw [← ite_isSingle_eq_onSingles, andreevSharpMult]
  rcases eq_or_ne c 0 with rfl | h0
  · simp [not_isSingle_zero]
  · by_cases hu : IsSingle c <;> simp [h0, hu]

/-- The squared multiplier: `μ_c ^ 2 = [c ≠ 0] + (2 α + α ^ 2) [c has weight one]`, from
`cast_andreevSharpMult` since both indicators are idempotent and the second implies the first. -/
theorem cast_andreevSharpMult_sq (c : BitString b) :
    (andreevSharpMult b m c : ℝ) ^ 2 =
      (if c = 0 then 0 else 1) +
        (2 * andreevSharpAmp m + andreevSharpAmp m ^ 2) * onSingles 1 c := by
  rw [cast_andreevSharpMult, ← ite_isSingle_eq_onSingles]
  rcases eq_or_ne c 0 with rfl | hz
  · simp [not_isSingle_zero]
  · by_cases hs : IsSingle c <;>
      simp only [hz, hs, ↓reduceIte, mul_one, mul_zero, add_zero, one_pow]
    ring

@[simp]
private theorem andreevSharpMult_single (i : Fin b) :
    andreevSharpMult b m (Pi.single i true) = 1 + andreevSharpAmp m := by
  have : IsSingle (Pi.single i true) := ⟨i, rfl⟩
  simp [andreevSharpMult, this]

private theorem tableVal_sq (x : BitString b → Bool) (c : BitString b) :
    tableVal x c ^ 2 = tableVal x c := by
  cases h : x c <;> simp [tableVal, h]

/-- **Closed form of the sharper score** (preprint, Appendix A, equation `eq:bestclosed`, in a
uniform shape): with `p` the block parities, `I₀ = [p = 0]` and `μ_p` the multiplier,
`P = 2N + N w I₀ - N (1 - I₀) - 2 N μ_p x_p - N s̃_p + (2α + 1) N [p has weight one]
  - N (R + 4) x_0 I₀`,
where `s̃_p` is `s_i` if `p = e_i` and `0` otherwise. -/
theorem andreevSharpScore_eq (x : BitString b → Bool) (s : Fin b → ℕ) :
    andreevSharpScore b m x s =
      2 * 2 ^ b + 2 ^ b * andreevSharpLoad b m x s *
          (if blockParities b s = 0 then 1 else 0) -
        2 ^ b * (1 - if blockParities b s = 0 then 1 else 0) -
        2 * 2 ^ b * andreevSharpMult b m (blockParities b s) * tableVal x (blockParities b s) -
        2 ^ b * onSingles (fun i => (s i : ℝ)) (blockParities b s) +
        (2 * andreevSharpAmp m + 1) * 2 ^ b * onSingles 1 (blockParities b s) -
        2 ^ b * (andreevSharpRange b m + 4) * tableVal x 0 *
          (if blockParities b s = 0 then 1 else 0) := by
  set p := blockParities b s with hp
  set N : ℝ := 2 ^ b with hN
  set α : ℝ := (andreevSharpAmp m : ℝ) with hα
  set X := tableVal x with hX
  set a : BitString b → ℝ := fun c => (andreevSharpMult b m c : ℝ) * X c with ha
  set st : BitString b → ℝ := onSingles fun i => (s i : ℝ) with hst
  set ε : BitString b → ℝ := onSingles 1 with hε
  set δ : BitString b → ℝ := fun c => if c = p then 1 else 0 with hδ
  set g : BitString b → ℝ := fun c => 2 * a c + st c + δ c with hg
  set z : ℝ := ∑ c, if c = 0 then 0 else X c with hz
  set E : ℝ := ∑ i, X (Pi.single i true) with hE
  set σ : ℝ := ∑ i, (s i : ℝ) with hσ
  set I0 : ℝ := if p = 0 then 1 else 0 with hI0
  -- the per-set ridge terms as odd-parity forms
  have hG (S : Finset (Fin b)) :
      ((2 * andreevSharpW b m x S + ∑ i ∈ S, s i +
        (2 * andreevSharpW b m x S + ∑ i ∈ S, s i) % 2 : ℕ) : ℝ) = oddForm g S := by
    rw [Nat.mul_add_mod_self_left, sum_mod_two_eq_toNat_parityOn, ← hp]
    have hW : (andreevSharpW b m x S : ℝ) = ∑ c, a c * (parityOn S c).toNat := by
      simp only [andreevSharpW, ha, hX, tableVal, Nat.cast_sum, Nat.cast_mul]
    have ht : ((∑ i ∈ S, s i : ℕ) : ℝ) = ∑ c, st c * (parityOn S c).toNat := by
      simpa [hst, oddForm] using (oddForm_onSingles (fun i => (s i : ℝ)) S).symm
    simp only [oddForm, hg, add_mul, sum_add_distrib, hδ, ite_mul, one_mul, zero_mul,
      sum_ite_eq', mem_univ, ite_true]
    push_cast
    rw [hW, ← ht]
    push_cast
    simp only [mul_sum, mul_assoc]
  have hcard (S : Finset (Fin b)) : (#S : ℝ) = oddForm ε S := by
    simp [hε, oddForm_onSingles]
  have hkappa (S : Finset (Fin b)) : (andreevSharpKappa b m S : ℝ) =
      -4 * (2 * α + 1) * b + 8 * (2 * α + 1) * oddForm ε S := by
    push_cast [andreevSharpKappa, ← hcard]; ring
  have hridge : 4 * ∑ S, (andreevRidge (andreevSharpKappa b m S)
      (2 * andreevSharpW b m x S + ∑ i ∈ S, s i) : ℝ) =
      -2 * (4 * ∑ S, oddForm g S * oddForm g S) - 4 * (2 * α + 1) * b * (2 * ∑ S, oddForm g S) +
        4 * (2 * α + 1) * (4 * ∑ S, oddForm ε S * oddForm g S) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun S _ => ?_
    set u := 2 * andreevSharpW b m x S + ∑ i ∈ S, s i with hu'
    have hu : (2 * (andreevSharpW b m x S : ℤ) + ((∑ i ∈ S, s i : ℕ) : ℤ)) = (u : ℤ) := by
      push_cast [hu']; ring
    have h4 := congrArg (Int.cast (R := ℝ)) (four_mul_andreevRidge (andreevSharpKappa b m S) u)
    simp only [Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_neg, Int.cast_ofNat,
      Int.cast_natCast] at h4
    rw [hu, h4, hG S, hkappa]; ring
  rw [two_mul_sum_oddForm, four_mul_sum_oddForm_mul_oddForm,
    four_mul_sum_oddForm_mul_oddForm] at hridge
  simp only [Fintype.card_fin] at hridge
  -- basic inner products
  have ha0 : a 0 = 0 := by simp [ha, andreevSharpMult]
  have hst0 : st 0 = 0 := onSingles_zero _
  have hε0 : ε 0 = 0 := onSingles_zero _
  have hδ0 : δ 0 = I0 := by simp only [hδ, hI0, eq_comm]
  have weighted_sum (κ : ℝ) :
      (∑ c, ((if c = 0 then 0 else 1) + κ * ε c) * X c) = z + κ * E := by
    simp only [hε, add_mul, sum_add_distrib, ite_mul, zero_mul, one_mul,
      mul_assoc, ← mul_sum, sum_onSingles_mul, Pi.one_apply, hz, hE]
  have hsa : ∑ c, a c = z + α * E := by
    simpa only [ha, cast_andreevSharpMult, hα, hε] using weighted_sum α
  have hsaa : ∑ c, a c * a c = z + (2 * α + α ^ 2) * E := by
    simpa only [ha, ← sq, mul_pow, hX, tableVal_sq, cast_andreevSharpMult_sq, hα, hε]
      using weighted_sum (2 * α + α ^ 2)
  have hsast : ∑ c, a c * st c = (1 + α) * ∑ i, X (Pi.single i true) * s i := by
    simp_rw [hst, mul_comm (a _), sum_onSingles_mul, ha, andreevSharpMult_single]
    sum_ring [Nat.cast_add, Nat.cast_one]
  have hsum_δ (F : BitString b → ℝ) : ∑ c, F c * δ c = F p := by
    simp [hδ]
  have hsst : ∑ c, st c = σ := by
    simpa [hst, hσ] using sum_onSingles_mul (fun i => (s i : ℝ)) fun _ => 1
  have hsstst : ∑ c, st c * st c = ∑ i, (s i : ℝ) ^ 2 := by
    simp [hst, sum_onSingles_mul, sq]
  have hsδ : ∑ c, δ c = 1 := by simp [hδ]
  have hsε : ∑ c, ε c = b := by
    simpa [hε] using sum_onSingles_mul (1 : Fin b → ℝ) fun _ => 1
  have hsεa : ∑ c, ε c * a c = (1 + α) * E := by
    simp [hε, sum_onSingles_mul, ha, hE, mul_sum, hα]
  have hsεst : ∑ c, ε c * st c = σ := by simp [hε, sum_onSingles_mul, hst, hσ]
  have hsg : ∑ c, g c = 2 * (z + α * E) + σ + 1 := by
    simp only [hg, sum_add_distrib, ← mul_sum, hsa, hsst, hsδ]
  have hg0 : g 0 = I0 := by simp only [hg, ha0, hst0, hδ0]; ring
  have hsgg : ∑ c, g c * g c = 4 * (z + (2 * α + α ^ 2) * E) + ∑ i, (s i : ℝ) ^ 2 + 1 +
      4 * ((1 + α) * ∑ i, X (Pi.single i true) * s i) + 4 * a p + 2 * st p := by
    have hδδ : ∑ c, δ c * δ c = 1 := by rw [hsum_δ]; simp [hδ]
    rw [← hsaa, ← hsstst, ← hsast, ← hδδ, ← hsum_δ a, ← hsum_δ st]
    sum_ring [hg, mul_add, add_mul]
  have hsεg : ∑ c, ε c * g c = 2 * ((1 + α) * E) + σ + ε p := by
    rw [← hsεa, ← hsεst, ← hsum_δ ε]
    sum_ring [hg, mul_add]
  rw [hsg, hg0, hsgg, hsε, hε0, hsεg] at hridge
  -- the load
  have hload : (andreevSharpLoad b m x s : ℝ) = 2 * (z + α * E) + σ := by
    simp [andreevSharpLoad, ← hsa, ha, hX, hσ]
  -- assemble
  rw [mul_comm] at hridge
  rw [andreevSharpScore, eq_div_of_mul_eq four_ne_zero hridge, hload]
  simp only [← hN, ← hα, ← hσ, ← hp, ha, hI0]
  split_ifs <;> ring

/-- The load is at most the range: `w ≤ R`. -/
theorem andreevSharpLoad_le (x : BitString b → Bool) (s : Fin b → ℕ) (hs : ∀ i, s i ≤ m) :
    andreevSharpLoad b m x s ≤ andreevSharpRange b m := by
  have hμ : ∑ c, andreevSharpMult b m c * (x c).toNat ≤ ∑ c, andreevSharpMult b m c :=
    sum_le_sum fun c _ => by cases x c <;> simp
  have hμN : ∑ c, andreevSharpMult b m c = (2 ^ b - 1) + andreevSharpAmp m * b := by
    suffices ((∑ c, andreevSharpMult b m c : ℕ) : ℝ) =
        (((2 ^ b - 1) + andreevSharpAmp m * b : ℕ) : ℝ) from mod_cast this
    have h1 : (∑ c : BitString b, onSingles (1 : Fin b → ℝ) c) = b := by
      simpa using sum_onSingles_mul (1 : Fin b → ℝ) fun _ => 1
    have h0 (c : BitString b) : (if c = 0 then (0 : ℝ) else 1) = 1 - if c = 0 then 1 else 0 := by
      split_ifs <;> norm_num
    push_cast [Nat.cast_sub Nat.one_le_two_pow]
    simp [cast_andreevSharpMult, sum_add_distrib, ← mul_sum, h1, h0, sum_sub_distrib]
  have hσ : ∑ i, s i ≤ b * m := (sum_le_sum fun i _ => hs i).trans (by simp)
  rw [andreevSharpLoad, andreevSharpRange]
  linarith [hμ.trans hμN.le]

/-- The real load is `2 (z + α E) + σ`. -/
theorem cast_andreevSharpLoad (x : BitString b → Bool) (s : Fin b → ℕ) :
    (andreevSharpLoad b m x s : ℝ) = 2 * ((∑ c, if c = 0 then 0 else tableVal x c) +
      andreevSharpAmp m * ∑ i, tableVal x (Pi.single i true)) + ∑ i, (s i : ℝ) := by
  push_cast [andreevSharpLoad]
  simp only [cast_andreevSharpMult, add_mul, sum_add_distrib, ite_mul, zero_mul, one_mul,
    mul_assoc, ← mul_sum, sum_onSingles_mul, Pi.one_apply]

/-- **The score has margin `N`** (preprint, Appendix A): if every block count is at most `m`,
the score is at least `2 ^ b` when the selected table bit is `false` and at most `-2 ^ b` when it
is `true`. -/
theorem andreevSharpScore_margin (x : BitString b → Bool) (s : Fin b → ℕ)
    (hs : ∀ i, s i ≤ m) :
    (x (blockParities b s) = false → (2 : ℝ) ^ b ≤ andreevSharpScore b m x s) ∧
      (x (blockParities b s) = true → andreevSharpScore b m x s ≤ -(2 : ℝ) ^ b) := by
  rw [andreevSharpScore_eq]
  set p := blockParities b s with hp
  have hN : (0 : ℝ) < 2 ^ b := by positivity
  by_cases hp0 : p = 0
  · have hw := andreevSharpLoad_le x s hs
    have hw0 : (0 : ℝ) ≤ andreevSharpLoad b m x s := Nat.cast_nonneg _
    simp only [hp0, ↓reduceIte, onSingles_zero, andreevSharpMult, mul_one, sub_self, mul_zero,
      Nat.cast_zero, sub_zero, add_zero]
    constructor <;> intro hx <;> simp only [tableVal, hx, Bool.toNat_false, Bool.toNat_true,
      Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, sub_zero] <;> cast_nlinarith [hw]
  · simp only [hp0, ↓reduceIte, mul_zero, sub_zero, add_zero]
    by_cases hu : IsSingle p
    · obtain ⟨i, hi⟩ := hu
      have hsi : s i % 2 = 1 := by simpa [hp, blockParities] using congrFun hi i
      have hsim := hs i
      have hα : s i ≤ 2 * andreevSharpAmp m + 1 := by simp only [andreevSharpAmp]; omega
      rw [hi, onSingles_single, onSingles_single, andreevSharpMult_single]
      push_cast
      have h1 := mul_le_mul_of_nonneg_left
        (mod_cast hα : (s i : ℝ) ≤ 2 * andreevSharpAmp m + 1) hN.le
      have h2 := mul_le_mul_of_nonneg_left (mod_cast (show 1 ≤ s i by omega) : (1 : ℝ) ≤ s i) hN.le
      constructor <;> intro hx <;> simp only [tableVal, hx, Bool.toNat_false,
        Bool.toNat_true, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, sub_zero,
        Pi.one_apply] <;> nlinarith
    · simp only [onSingles_of_not_isSingle _ hu, andreevSharpMult, hp0, hu, ↓reduceIte,
        Nat.cast_one]
      constructor <;> intro hx <;> simp only [tableVal, hx, Bool.toNat_false, Bool.toNat_true,
        Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, sub_zero] <;> nlinarith

end ClosedForm

end Cslib.Circuits.Boolean.WeightedThreshold

end

/-! ## Exact `(5/16 + o(1)) n^2` depth-two threshold circuits -/

@[expose] public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open BitString Finset

variable {b m : ℕ}

/-! ### Linear forms on Andreev inputs that read blocks through their sums -/

/-- The block counts `s_j = |a_j|` of an Andreev input. -/
def andreevBlockCount (b m : ℕ) (w : BitString (2 ^ b + b * m)) (j : Fin b) : ℕ :=
  ∑ t : Fin m, (w (andreevBlockVar b m j t)).toNat

/-- The block parities of an Andreev input are the parities of its block counts. -/
theorem andreevParities_eq_blockParities (w : BitString (2 ^ b + b * m)) :
    andreevParities b m w = blockParities b (andreevBlockCount b m w) := by
  funext j
  have h : #{t ∈ univ | w (andreevBlockVar b m j t) = true} = andreevBlockCount b m w j := by
    rw [card_filter, andreevBlockCount]
    exact sum_congr rfl fun t _ => by cases w (andreevBlockVar b m j t) <;> rfl
  simp only [andreevParities, parity, parityOn, blockParities, h]

/-- Andreev's function reads the table at the parities of the block counts. -/
theorem andreev_eq_andreevTable (w : BitString (2 ^ b + b * m)) :
    andreev b m w = andreevTable b m w (blockParities b (andreevBlockCount b m w)) := by
  rw [andreev_eq_table_parities, andreevParities_eq_blockParities]

/-- Every block count is at most `m`. -/
theorem andreevBlockCount_le (w : BitString (2 ^ b + b * m)) (j : Fin b) :
    andreevBlockCount b m w j ≤ m :=
  (sum_le_sum (g := fun _ => 1) fun t _ => Bool.toNat_le _).trans (by simp)

/-- The integer weight vector on Andreev inputs with coefficient `a c` on table bit `c` and
coefficient `β j` on every bit of block `j`. -/
def andreevFormWeight (b m : ℕ) (a : BitString b → ℤ) (β : Fin b → ℤ) :
    Fin (2 ^ b + b * m) → ℤ :=
  Fin.addCases (fun idx => a ((BitString.equivFin b).symm idx))
    (fun u => β (finProdFinEquiv.symm u).1)

/-- The weight `andreevFormWeight` on a block bit is the block coefficient. -/
@[simp]
theorem andreevFormWeight_blockVar (a : BitString b → ℤ) (β : Fin b → ℤ) (j : Fin b)
    (t : Fin m) : andreevFormWeight b m a β (andreevBlockVar b m j t) = β j := by
  simp only [andreevFormWeight, andreevBlockVar, Fin.addCases_right, Equiv.symm_apply_apply]

/-- **The form of `andreevFormWeight`**: `∑_c a c x_c + ∑_j β j s_j`. -/
theorem sum_andreevFormWeight_mul (a : BitString b → ℤ) (β : Fin b → ℤ)
    (w : BitString (2 ^ b + b * m)) :
    ∑ i, andreevFormWeight b m a β i * (w i).toNat =
      ∑ c, a c * (andreevTable b m w c).toNat + ∑ j, β j * andreevBlockCount b m w j := by
  rw [Fin.sum_univ_add, ← (BitString.equivFin b).sum_comp, ← finProdFinEquiv.sum_comp,
    Fintype.sum_prod_type]
  congr 1
  · simp [andreevFormWeight, andreevTable, andreevTableIndex]
  · simp only [andreevFormWeight, Fin.addCases_right, Equiv.symm_apply_apply,
      andreevBlockCount, Nat.cast_sum, mul_sum]
    rfl

/-- `andreevFormWeight` is sign-coherent for Andreev's blocks when every block coefficient is
`0` or `1`. -/
theorem isSignCoherent_andreevFormWeight (a : BitString b → ℤ) (β : Fin b → ℤ)
    (hβ : ∀ j, β j = 0 ∨ β j = 1) :
    IsSignCoherent (andreevBlockVar b m) fun i => (andreevFormWeight b m a β i : ℝ) :=
  IsSignCoherent.of_mem_zero_one fun j _ => by rcases hβ j with h | h <;> simp [h]

/-- **Gates on integer forms**: the gate with weights `andreevFormWeight b m a β` and threshold
`θ`, reading the inputs in order, compares `θ` with `∑_c a c x_c + ∑_j β j s_j`. -/
theorem interpretation_andreevFormWeight (a : BitString b → ℤ) (β : Fin b → ℤ) (θ : ℤ)
    (w : BitString (2 ^ b + b * m)) :
    interpretation (⟨2 ^ b + b * m, fun i => (andreevFormWeight b m a β i : ℝ), (θ : ℝ)⟩ : Op)
        (fun i => w (id i)) =
      decide (θ ≤ ∑ c, a c * (andreevTable b m w c).toNat +
        ∑ j, β j * andreevBlockCount b m w j) := by
  unfold interpretation
  rw [← sum_andreevFormWeight_mul (a := a) (β := β) w]
  exact decide_eq_decide.mpr (by rw [← @Int.cast_le ℝ]; push_cast; rfl)

/-! ### Staircases -/

/-- Unit staircase: `∑_{j < L} [j + 1 ≤ q] = q` for `q ≤ L`. -/
theorem sum_decide_succ_le {q L : ℕ} (h : q ≤ L) :
    ∑ j : Fin L, ((decide ((j : ℤ) + 1 ≤ q)).toNat : ℤ) = q := by
  simpa using sum_sub_mul_decide_le (fun v : ℤ => v) (ℓ := 0) (u := q) (L := L) (by positivity)
    (by simpa using h)

/-- Unit staircase with natural-number guards. -/
theorem sum_decide_succ_le_nat {q L : ℕ} (h : q ≤ L) :
    ∑ j : Fin L, (decide (j.val + 1 ≤ q)).toNat = q := by
  exact_mod_cast (show (∑ j : Fin L, ((decide (j.val + 1 ≤ q)).toNat : ℤ)) =
      ∑ j : Fin L, ((decide ((j : ℤ) + 1 ≤ q)).toNat : ℤ) from
    sum_congr rfl fun j _ => by
      rw [decide_eq_decide.mpr (by omega : j.val + 1 ≤ q ↔ (j : ℤ) + 1 ≤ q)]).trans
    (sum_decide_succ_le h)

/-- Square staircase: `∑_{j < L} (2 j + 1) [j + 1 ≤ u] = u ^ 2` for `u ≤ L`. -/
theorem sum_square_steps {u L : ℕ} (h : u ≤ L) :
    ∑ j : Fin L, (2 * (j : ℤ) + 1) * (decide ((j : ℤ) + 1 ≤ u)).toNat = (u : ℤ) ^ 2 := by
  have h0 := sum_sub_mul_decide_le (fun v : ℤ => v ^ 2) (ℓ := 0) (u := u) (L := L)
    (by positivity) (by simpa using h)
  rw [← show ∑ j : Fin L, (((j : ℤ) + 1) ^ 2 - (j : ℤ) ^ 2) * (decide ((j : ℤ) + 1 ≤ u)).toNat =
      (u : ℤ) ^ 2 by simpa using h0]
  exact sum_congr rfl fun _ _ => by ring

/-- **Odd-threshold ridge staircase** (preprint, Appendix A): if `⌈u / 2⌉ ≤ L`, then
`r_κ(u) = ∑_{j < L} (κ - 8 (2 j + 1)) [2 j + 1 ≤ u]`; the ridge only changes at odd
thresholds. -/
theorem sum_ridge_steps (κ : ℤ) {u L : ℕ} (h : (u + 1) / 2 ≤ L) :
    ∑ j : Fin L, (κ - 8 * (2 * (j : ℤ) + 1)) *
      (decide (2 * (j : ℤ) + 1 ≤ u)).toNat = andreevRidge κ u := by
  have h1 := sum_sub_mul_decide_le (fun v : ℤ => -8 * v ^ 2 + κ * v)
    (by omega : (0 : ℤ) ≤ ((u : ℤ) + 1) / 2) (by omega : ((u : ℤ) + 1) / 2 ≤ 0 + (L : ℤ))
  simp only [zero_add, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero] at h1
  rw [andreevRidge, ← h1]
  refine sum_congr rfl fun j _ => ?_
  rw [decide_eq_decide.mpr (by omega : (j : ℤ) + 1 ≤ ((u : ℤ) + 1) / 2 ↔ 2 * (j : ℤ) + 1 ≤ u)]
  ring

/-- **Gated staircase count.** Let `t < B` and `q ≤ L`, and let the levels `lev j ≥ 1` satisfy
`lev j ≤ t ↔ j + 1 ≤ q`. Then the gates `[B + lev j ≤ t + B x]`, `j < L`, count `x · q`: they are
all off when `x = false`, and when `x = true` exactly the first `q` of them are on. -/
theorem sum_decide_big_le_add_mul {B t : ℤ} (x : Bool) {q L : ℕ} (lev : ℕ → ℤ)
    (hlev : ∀ j, 1 ≤ lev j) (htB : t < B) (hq : q ≤ L) (hiff : ∀ j, lev j ≤ t ↔ j + 1 ≤ q) :
    ∑ j : Fin L, ((decide (B + lev j ≤ t + B * x.toNat)).toNat : ℝ) = x.toNat * q := by
  cases x
  · simp [show ∀ j : Fin L, ¬ B + lev j ≤ t from fun j => by linarith [hlev j]]
  · simp only [Bool.toNat_true, Nat.cast_one, mul_one, one_mul]
    exact_mod_cast (sum_congr rfl fun j _ =>
      congrArg Bool.toNat (decide_eq_decide.mpr (by have := hiff j; omega))).trans
      (sum_decide_succ_le_nat hq)

/-! ### The bottom gates -/

section Gates

variable (b m : ℕ)

/-- The number of odd thresholds of the ridge staircase of a nonempty `S`:
`⌈(N + 2 α |S| + |S| m) / 2⌉`, and `0` for `S = ∅`. -/
def andreevSharpRidgeLen (S : Finset (Fin b)) : ℕ :=
  if S = ∅ then 0 else (2 ^ b + (2 * andreevSharpAmp m + m) * #S + 1) / 2

/-- Index type of the bottom gates of the sharper circuit, in six families:
the odd-threshold ridge gates `[2 W_S + t_S ≥ 2 j + 1]`; the load gates `[w ≥ θ]`; the block
square gates `[s_i ≥ ℓ]`; the product gates `[s_i + B x_{e_i} ≥ B + ℓ]`; the odd zero-address
gates `[σ + B x_0 ≥ B + 2 j + 1]`; and the half gates `[t_S + B x_0 ≥ B + 2 j]`, whose instances
for `S = univ` are also the even zero-address gates. -/
abbrev AndreevSharpIndex : Type :=
  (Σ S : Finset (Fin b), Fin (andreevSharpRidgeLen b m S)) ⊕
    (Fin (andreevSharpRange b m) ⊕ ((Fin b × Fin m) ⊕ ((Fin b × Fin m) ⊕
      (Fin ((b * m + 1) / 2) ⊕ (Σ S : Finset (Fin b), Fin (#S * m / 2))))))

/-- The large weight `B = n + 2` switching gates on the table bits `x_0` and `x_{e_i}`. -/
def andreevSharpBig : ℤ :=
  2 ^ b + b * m + 2

/-- Table coefficients of the bottom gates. -/
def andreevSharpTable : AndreevSharpIndex b m → BitString b → ℤ
  | .inl ⟨S, _⟩ => fun c => 2 * andreevSharpMult b m c * (parityOn S c).toNat
  | .inr (.inl _) => fun c => 2 * andreevSharpMult b m c
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr (.inl (i, _)))) => fun c =>
    if c = Pi.single i true then andreevSharpBig b m else 0
  | .inr (.inr (.inr (.inr _))) => fun c => if c = 0 then andreevSharpBig b m else 0

/-- Block coefficients of the bottom gates; all lie in `{0, 1}`. -/
def andreevSharpBlock : AndreevSharpIndex b m → Fin b → ℤ
  | .inl ⟨S, _⟩ => fun j => if j ∈ S then 1 else 0
  | .inr (.inl _) => 1
  | .inr (.inr (.inl (i, _))) => fun j => if j = i then 1 else 0
  | .inr (.inr (.inr (.inl (i, _)))) => fun j => if j = i then 1 else 0
  | .inr (.inr (.inr (.inr (.inl _)))) => 1
  | .inr (.inr (.inr (.inr (.inr ⟨S, _⟩)))) => fun j => if j ∈ S then 1 else 0

/-- Thresholds of the bottom gates. -/
def andreevSharpThreshold : AndreevSharpIndex b m → ℤ
  | .inl ⟨_, j⟩ => 2 * j + 1
  | .inr (.inl θ) => θ + 1
  | .inr (.inr (.inl (_, ℓ))) => ℓ + 1
  | .inr (.inr (.inr (.inl (_, ℓ)))) => andreevSharpBig b m + ℓ + 1
  | .inr (.inr (.inr (.inr (.inl j)))) => andreevSharpBig b m + 2 * j + 1
  | .inr (.inr (.inr (.inr (.inr ⟨_, j⟩)))) => andreevSharpBig b m + 2 * (j + 1)

/-- Top weights on the bottom gates: minus the coefficients of the gates in the score. -/
def andreevSharpTopWeight : AndreevSharpIndex b m → ℤ
  | .inl ⟨S, j⟩ => 8 * (2 * j + 1) - andreevSharpKappa b m S
  | .inr (.inl θ) => -(2 ^ (b - 1) * (2 * θ + 1))
  | .inr (.inr (.inl (_, ℓ))) => -(2 ^ (b - 1) * (2 * ℓ + 1))
  | .inr (.inr (.inr (.inl _))) => -(2 * 2 ^ b * (1 + andreevSharpAmp m))
  | .inr (.inr (.inr (.inr (.inl _)))) => -((andreevSharpRange b m + 4) * 2 ^ b)
  | .inr (.inr (.inr (.inr (.inr ⟨S, _⟩)))) =>
    4 * (andreevSharpRange b m + 4) - if S = univ then (andreevSharpRange b m + 4) * 2 ^ b else 0

/-- Top table coefficients: minus the affine table part `4 N z - 2 N (α² + 1) E - N (R + 4) x_0`
of the score. -/
def andreevSharpTopTable (c : BitString b) : ℤ :=
  (if c = 0 then ((andreevSharpRange b m : ℤ) + 4) * 2 ^ b else -(4 * 2 ^ b)) +
    if IsSingle c then 2 * 2 ^ b * ((andreevSharpAmp m : ℤ) ^ 2 + 1) else 0

/-- Top block coefficient: minus the affine block part `-2 α N σ` of the score. -/
def andreevSharpTopBlock : ℤ :=
  2 * (andreevSharpAmp m : ℤ) * 2 ^ b

variable {b m}

/-- The integer form read by a bottom gate. -/
def andreevSharpForm (idx : AndreevSharpIndex b m) (x : BitString b → Bool) (s : Fin b → ℕ) :
    ℤ :=
  ∑ c, andreevSharpTable b m idx c * (x c).toNat + ∑ j, andreevSharpBlock b m idx j * s j

/-- The value of a bottom gate. -/
def andreevSharpGate (idx : AndreevSharpIndex b m) (x : BitString b → Bool) (s : Fin b → ℕ) :
    Bool :=
  decide (andreevSharpThreshold b m idx ≤ andreevSharpForm idx x s)

variable (b m) in
/-- The weighted sum read by the top gate. -/
noncomputable def andreevSharpTopSum (x : BitString b → Bool) (s : Fin b → ℕ) : ℝ :=
  ∑ idx, (andreevSharpTopWeight b m idx : ℝ) * (andreevSharpGate idx x s).toNat +
    ((∑ c, andreevSharpTopTable b m c * (x c).toNat +
      ∑ j, andreevSharpTopBlock b m * s j : ℤ) : ℝ)

end Gates

/-! ### Values of the bottom forms -/

section Forms

variable {b m : ℕ} (x : BitString b → Bool) (s : Fin b → ℕ)

private theorem sum_ite_mem_mul (S : Finset (Fin b)) :
    ∑ j, (if j ∈ S then (1 : ℤ) else 0) * s j = ∑ j ∈ S, (s j : ℤ) := by
  simp [sum_ite_mem]

theorem andreevSharpForm_ridge (S : Finset (Fin b)) (j : Fin (andreevSharpRidgeLen b m S)) :
    andreevSharpForm (.inl ⟨S, j⟩) x s =
      ((2 * andreevSharpW b m x S + ∑ i ∈ S, s i : ℕ) : ℤ) := by
  sum_ring [andreevSharpForm, andreevSharpTable, andreevSharpBlock, sum_ite_mem_mul,
    andreevSharpW, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]

theorem andreevSharpForm_load (θ : Fin (andreevSharpRange b m)) :
    andreevSharpForm (m := m) (.inr (.inl θ)) x s = andreevSharpLoad b m x s := by
  sum_ring [andreevSharpForm, andreevSharpTable, andreevSharpBlock, andreevSharpLoad,
    Pi.one_apply, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]

theorem andreevSharpForm_square (i : Fin b) (ℓ : Fin m) :
    andreevSharpForm (.inr (.inr (.inl (i, ℓ)))) x s = s i := by
  simp [andreevSharpForm, andreevSharpTable, andreevSharpBlock]

theorem andreevSharpForm_product (i : Fin b) (ℓ : Fin m) :
    andreevSharpForm (.inr (.inr (.inr (.inl (i, ℓ))))) x s =
      s i + andreevSharpBig b m * (x (Pi.single i true)).toNat := by
  simp only [andreevSharpForm, andreevSharpTable, andreevSharpBlock, ite_mul,
    zero_mul, one_mul, sum_ite_eq', mem_univ, ite_true]
  ring

theorem andreevSharpForm_zero (j : Fin ((b * m + 1) / 2)) :
    andreevSharpForm (.inr (.inr (.inr (.inr (.inl j))))) x s =
      ∑ i, (s i : ℤ) + andreevSharpBig b m * (x 0).toNat := by
  simp only [andreevSharpForm, andreevSharpTable, andreevSharpBlock, Pi.one_apply, one_mul,
    ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  ring

theorem andreevSharpForm_half (S : Finset (Fin b)) (j : Fin (#S * m / 2)) :
    andreevSharpForm (.inr (.inr (.inr (.inr (.inr ⟨S, j⟩))))) x s =
      ∑ i ∈ S, (s i : ℤ) + andreevSharpBig b m * (x 0).toNat := by
  simp only [andreevSharpForm, andreevSharpTable, andreevSharpBlock, ite_mul,
    zero_mul, one_mul, sum_ite_eq', mem_univ, ite_true, sum_ite_mem, univ_inter]
  ring

end Forms

/-! ### The top sum equals `2 N - P` -/

section TopSum

variable {b m : ℕ}

/-- For nonempty `S`, `2 W_S ≤ N + 2 α |S|`: half of the nonzero addresses have `S · c` odd. -/
theorem two_mul_andreevSharpW_le (x : BitString b → Bool) {S : Finset (Fin b)} (hS : S ≠ ∅) :
    2 * andreevSharpW b m x S ≤ 2 ^ b + 2 * andreevSharpAmp m * #S := by
  have hpar : 2 * ∑ c : BitString b, ((parityOn S c).toNat : ℝ) = 2 ^ b := by
    simp [mul_sum, two_mul_toNat_parityOn, sum_sub_distrib, sum_chi, hS]
  have h1 : andreevSharpW b m x S ≤ ∑ c, andreevSharpMult b m c * (parityOn S c).toNat :=
    sum_le_sum fun c _ => by cases x c <;> simp
  have h0 : ∑ c : BitString b, (if c = 0 then (0 : ℝ) else (parityOn S c).toNat) =
      ∑ c : BitString b, ((parityOn S c).toNat : ℝ) :=
    sum_congr rfl fun c _ => by split_ifs with hc <;> simp [hc, parityOn]
  have h2 : ∑ c, (andreevSharpMult b m c : ℝ) * (parityOn S c).toNat =
      ∑ c : BitString b, ((parityOn S c).toNat : ℝ) + andreevSharpAmp m * #S := by
    have hε := oddForm_onSingles (1 : Fin b → ℝ) S
    simp only [oddForm, Pi.one_apply, sum_const, nsmul_eq_mul, mul_one] at hε
    simp only [cast_andreevSharpMult, add_mul, sum_add_distrib, ite_mul, zero_mul, one_mul,
      mul_assoc, ← mul_sum, h0, hε]
  exact_mod_cast
    (by cast_linarith [h1] : (2 * andreevSharpW b m x S : ℝ) ≤ 2 ^ b + 2 * andreevSharpAmp m * #S)

/-- The ridge family sums to `-∑_S r_S(2 W_S + t_S)`. -/
theorem sum_topWeight_ridge (x : BitString b → Bool) (s : Fin b → ℕ) (hs : ∀ i, s i ≤ m) :
    ∑ S, ∑ j : Fin (andreevSharpRidgeLen b m S),
      (andreevSharpTopWeight b m (.inl ⟨S, j⟩) : ℝ) * (andreevSharpGate (.inl ⟨S, j⟩) x s).toNat =
      -∑ S, (andreevRidge (andreevSharpKappa b m S)
        (2 * andreevSharpW b m x S + ∑ i ∈ S, s i) : ℝ) := by
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun S _ => ?_
  set u := 2 * andreevSharpW b m x S + ∑ i ∈ S, s i
  have hlen : (u + 1) / 2 ≤ andreevSharpRidgeLen b m S := by
    rw [andreevSharpRidgeLen]
    split_ifs with hS
    · subst hS
      simp [u, andreevSharpW, parityOn]
    · have := two_mul_andreevSharpW_le (m := m) x hS
      have : ∑ i ∈ S, s i ≤ #S * m := (sum_le_sum fun i _ => hs i).trans (by simp)
      have : (2 * andreevSharpAmp m + m) * #S = 2 * andreevSharpAmp m * #S + #S * m := by ring
      omega
  rw [show ((2 * andreevSharpW b m x S : ℤ) + ((∑ i ∈ S, s i : ℕ) : ℤ)) = (u : ℤ) from by
      push_cast [u]; ring, ← sum_ridge_steps (andreevSharpKappa b m S) hlen]
  simp only [andreevSharpTopWeight, andreevSharpGate, andreevSharpThreshold, andreevSharpForm_ridge]
  push_cast [u]
  sum_ring

private theorem sum_neg_pow_square {b u L : ℕ} (h : u ≤ L) :
    ∑ j : Fin L, ((-(2 ^ (b - 1) * (2 * (j : ℤ) + 1)) : ℤ) : ℝ) *
      (decide ((j : ℤ) + 1 ≤ u)).toNat = -(2 ^ (b - 1) * (u : ℝ) ^ 2) := by
  rw [← show (∑ j : Fin L, ((2 * (j : ℤ) + 1) * (decide ((j : ℤ) + 1 ≤ u)).toNat : ℝ)) =
      (u : ℝ) ^ 2 by exact_mod_cast sum_square_steps h, mul_sum, ← sum_neg_distrib]
  exact sum_congr rfl fun _ _ => by push_cast; ring

/-- The load family sums to `-2 ^ (b - 1) w ^ 2`. -/
theorem sum_topWeight_load (x : BitString b → Bool) (s : Fin b → ℕ) (hs : ∀ i, s i ≤ m) :
    ∑ θ : Fin (andreevSharpRange b m),
      (andreevSharpTopWeight b m (.inr (.inl θ)) : ℝ) *
        (andreevSharpGate (.inr (.inl θ)) x s).toNat =
      -(2 ^ (b - 1) * (andreevSharpLoad b m x s : ℝ) ^ 2) := by
  simpa [andreevSharpTopWeight, andreevSharpGate, andreevSharpThreshold, andreevSharpForm_load]
    using sum_neg_pow_square (b := b) (andreevSharpLoad_le x s hs)

/-- The square family sums to `-2 ^ (b - 1) ∑_i s_i ^ 2`. -/
theorem sum_topWeight_square (x : BitString b → Bool) (s : Fin b → ℕ) (hs : ∀ i, s i ≤ m) :
    ∑ p : Fin b × Fin m,
      (andreevSharpTopWeight b m (.inr (.inr (.inl p))) : ℝ) *
        (andreevSharpGate (.inr (.inr (.inl p))) x s).toNat =
      -(2 ^ (b - 1) * ∑ i, (s i : ℝ) ^ 2) := by
  rw [Fintype.sum_prod_type, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  simpa [andreevSharpTopWeight, andreevSharpGate, andreevSharpThreshold, andreevSharpForm_square]
    using sum_neg_pow_square (b := b) (hs i)

private theorem big_gt (s : Fin b → ℕ) (hs : ∀ i, s i ≤ m) (S : Finset (Fin b)) :
    ∑ i ∈ S, (s i : ℤ) < andreevSharpBig b m := by
  have h : ∑ i ∈ S, s i ≤ b * m :=
    (sum_le_sum_of_subset (subset_univ S)).trans ((sum_le_sum fun i _ => hs i).trans (by simp))
  have : (0 : ℤ) < 2 ^ b := by positivity
  rw [andreevSharpBig, ← Nat.cast_sum]
  linarith [show ((∑ i ∈ S, s i : ℕ) : ℤ) ≤ b * m by exact_mod_cast h]

private theorem sum_const_mul_gated {L : ℕ} (w : ℝ) (gate : Fin L → Bool) (B t : ℤ)
    (x : Bool) (q : ℕ) (lev : ℕ → ℤ)
    (hgate : ∀ j : Fin L, gate j = decide (B + lev j ≤ t + B * x.toNat))
    (hlev : ∀ j, 1 ≤ lev j) (htB : t < B) (hq : q ≤ L)
    (hiff : ∀ j, lev j ≤ t ↔ j + 1 ≤ q) :
    ∑ j : Fin L, w * (gate j).toNat = w * (x.toNat * q) := by
  rw [← mul_sum, show (∑ j : Fin L, ((gate j).toNat : ℝ)) = x.toNat * q from by
    simp_rw [hgate]; exact sum_decide_big_le_add_mul x lev hlev htB hq hiff]

/-- The product family sums to `-2 N (1 + α) ∑_i x_{e_i} s_i`. -/
theorem sum_topWeight_product (x : BitString b → Bool) (s : Fin b → ℕ) (hs : ∀ i, s i ≤ m) :
    ∑ p : Fin b × Fin m,
      (andreevSharpTopWeight b m (.inr (.inr (.inr (.inl p)))) : ℝ) *
        (andreevSharpGate (.inr (.inr (.inr (.inl p)))) x s).toNat =
      -(2 * 2 ^ b * (1 + andreevSharpAmp m) *
        ∑ i, ((x (Pi.single i true)).toNat : ℝ) * s i) := by
  rw [Fintype.sum_prod_type, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  simpa only [andreevSharpTopWeight, Int.cast_neg, Int.cast_mul, Int.cast_ofNat, Int.cast_pow,
    Int.cast_add, Int.cast_one, Int.cast_natCast, neg_mul] using
    (sum_const_mul_gated (-(2 * 2 ^ b * (1 + (andreevSharpAmp m : ℝ))))
      (fun ℓ : Fin m => andreevSharpGate (.inr (.inr (.inr (.inl (i, ℓ))))) x s)
      (andreevSharpBig b m) (s i) (x (Pi.single i true)) (s i) (fun j => (j : ℤ) + 1)
      (fun _ => by simp only [andreevSharpGate, andreevSharpThreshold, andreevSharpForm_product,
        add_assoc])
      (fun _ => by omega) (by simpa using big_gt s hs {i}) (hs i) fun _ => by omega).trans (by ring)

/-- The odd zero-address family sums to `-(R + 4) N x_0 ⌈σ / 2⌉`. -/
theorem sum_topWeight_zero (x : BitString b → Bool) (s : Fin b → ℕ) (hs : ∀ i, s i ≤ m) :
    ∑ j : Fin ((b * m + 1) / 2),
      (andreevSharpTopWeight b m (.inr (.inr (.inr (.inr (.inl j))))) : ℝ) *
        (andreevSharpGate (.inr (.inr (.inr (.inr (.inl j))))) x s).toNat =
      -((andreevSharpRange b m + 4) * 2 ^ b * ((x 0).toNat : ℝ) *
        (((∑ i, s i) + 1) / 2 : ℕ)) := by
  have hσ : ∑ i, s i ≤ b * m := (sum_le_sum fun i _ => hs i).trans (by simp)
  simpa only [andreevSharpTopWeight, Int.cast_neg, Int.cast_mul, Int.cast_add, Int.cast_natCast,
    Int.cast_ofNat, Int.cast_pow, neg_mul] using
    (sum_const_mul_gated (-(((andreevSharpRange b m : ℝ) + 4) * 2 ^ b))
      (fun j : Fin ((b * m + 1) / 2) =>
        andreevSharpGate (.inr (.inr (.inr (.inr (.inl j))))) x s)
      (andreevSharpBig b m) ((∑ i, s i : ℕ) : ℤ) (x 0) (((∑ i, s i) + 1) / 2)
      (fun j => 2 * (j : ℤ) + 1)
      (fun _ => by simp only [andreevSharpGate, andreevSharpThreshold, andreevSharpForm_zero,
        add_assoc, Nat.cast_sum])
      (fun _ => by omega) (by simpa using big_gt s hs univ)
      (Nat.div_le_div_right (by omega)) fun _ => by omega).trans (by ring)

/-- The half family sums to `∑_S (4 (R + 4) - [S = univ] (R + 4) N) x_0 ⌊t_S / 2⌋`. -/
theorem sum_topWeight_half (x : BitString b → Bool) (s : Fin b → ℕ) (hs : ∀ i, s i ≤ m) :
    ∑ S, ∑ j : Fin (#S * m / 2),
      (andreevSharpTopWeight b m (.inr (.inr (.inr (.inr (.inr ⟨S, j⟩))))) : ℝ) *
        (andreevSharpGate (.inr (.inr (.inr (.inr (.inr ⟨S, j⟩))))) x s).toNat =
      ∑ S, (4 * ((andreevSharpRange b m : ℝ) + 4) -
        if S = univ then ((andreevSharpRange b m : ℝ) + 4) * 2 ^ b else 0) *
          ((x 0).toNat : ℝ) * ((∑ i ∈ S, s i) / 2 : ℕ) := by
  refine sum_congr rfl fun S _ => ?_
  have ht : ∑ i ∈ S, s i ≤ #S * m := (sum_le_sum fun i _ => hs i).trans (by simp)
  simpa only [andreevSharpTopWeight, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast,
    Int.cast_ofNat, mul_assoc] using
    (sum_const_mul_gated
      (4 * ((andreevSharpRange b m : ℝ) + 4) -
        ((if S = univ then (andreevSharpRange b m + 4) * 2 ^ b else 0 : ℕ) : ℝ))
      (fun j : Fin (#S * m / 2) =>
        andreevSharpGate (.inr (.inr (.inr (.inr (.inr ⟨S, j⟩))))) x s)
      (andreevSharpBig b m) ((∑ i ∈ S, s i : ℕ) : ℤ) (x 0) ((∑ i ∈ S, s i) / 2)
      (fun j => 2 * ((j : ℤ) + 1))
      (fun _ => by simp only [andreevSharpGate, andreevSharpThreshold, andreevSharpForm_half,
        Nat.cast_sum])
      (fun _ => by omega) (by simpa using big_gt s hs S) (Nat.div_le_div_right ht)
      (fun _ => by omega)).trans
      (by by_cases hS : S = univ <;> simp [hS])

/-- **Half counts**: `4 ∑_S ⌊t_S / 2⌋ = N σ - N [p ≠ 0]`, the identity behind
`x_0 [p = 0] = x_0 - x_0 σ + (4 / N) ∑_S x_0 ⌊t_S / 2⌋` (preprint, Appendix A). -/
theorem four_mul_sum_half (s : Fin b → ℕ) :
    4 * ∑ S : Finset (Fin b), (((∑ i ∈ S, s i) / 2 : ℕ) : ℝ) =
      2 ^ b * ∑ i, (s i : ℝ) - 2 ^ b * (1 - if blockParities b s = 0 then 1 else 0) := by
  have hdiv (S : Finset (Fin b)) : 2 * (((∑ i ∈ S, s i) / 2 : ℕ) : ℝ) =
      oddForm (onSingles fun i => (s i : ℝ)) S -
        oddForm (fun c => if c = blockParities b s then 1 else 0) S := by
    rw [oddForm_onSingles, show oddForm (fun c => if c = blockParities b s then (1 : ℝ) else 0) S =
        (parityOn S (blockParities b s)).toNat by simp [oddForm],
      ← sum_mod_two_eq_toNat_parityOn, ← Nat.cast_sum]
    linarith [show 2 * (((∑ i ∈ S, s i) / 2 : ℕ) : ℝ) + (((∑ i ∈ S, s i) % 2 : ℕ) : ℝ) =
      ((∑ i ∈ S, s i : ℕ) : ℝ) by exact_mod_cast Nat.div_add_mod (∑ i ∈ S, s i) 2]
  have h4 : 4 * ∑ S : Finset (Fin b), (((∑ i ∈ S, s i) / 2 : ℕ) : ℝ) =
      2 * ∑ S, oddForm (onSingles fun i => (s i : ℝ)) S -
        2 * ∑ S, oddForm (fun c => if c = blockParities b s then 1 else 0) S := by
    rw [← mul_sub, ← sum_sub_distrib, show (4 : ℝ) = 2 * 2 by norm_num, mul_assoc, mul_sum]
    simp_rw [hdiv]
  rw [h4, two_mul_sum_oddForm, two_mul_sum_oddForm, Fintype.card_fin, onSingles_zero,
    show ∑ c, onSingles (fun i => (s i : ℝ)) c = ∑ i, (s i : ℝ) from by
      simpa using sum_onSingles_mul (fun i => (s i : ℝ)) fun _ => 1]
  simp [eq_comm (a := (0 : BitString b))]

/-- The affine part of the top sum. -/
theorem cast_andreevSharpTopAffine (x : BitString b → Bool) (s : Fin b → ℕ) :
    ((∑ c, andreevSharpTopTable b m c * (x c).toNat +
      ∑ j, andreevSharpTopBlock b m * s j : ℤ) : ℝ) =
      (andreevSharpRange b m + 4) * 2 ^ b * tableVal x 0 -
        4 * 2 ^ b * (∑ c, if c = 0 then 0 else tableVal x c) +
        2 * 2 ^ b * ((andreevSharpAmp m : ℝ) ^ 2 + 1) * (∑ i, tableVal x (Pi.single i true)) +
        2 * andreevSharpAmp m * 2 ^ b * ∑ i, (s i : ℝ) := by
  have hE : ∑ c, (if IsSingle c then (1 : ℝ) else 0) * tableVal x c =
      ∑ i, tableVal x (Pi.single i true) := by
    simp_rw [ite_isSingle_eq_onSingles]
    simp [sum_onSingles_mul]
  have htab (c : BitString b) : (andreevSharpTopTable b m c : ℝ) * (x c).toNat =
      ((if c = 0 then ((andreevSharpRange b m : ℝ) + 4) * 2 ^ b * tableVal x c else 0) -
        4 * 2 ^ b * (if c = 0 then 0 else tableVal x c)) +
        2 * 2 ^ b * ((andreevSharpAmp m : ℝ) ^ 2 + 1) *
          ((if IsSingle c then (1 : ℝ) else 0) * tableVal x c) := by
    simp only [andreevSharpTopTable, Int.cast_add, Int.cast_ite, Int.cast_mul, Int.cast_natCast,
      Int.cast_ofNat, Int.cast_pow, Int.cast_neg, Int.cast_one]
    by_cases h0 : c = 0
    · simp [h0, not_isSingle_zero, tableVal]
    · by_cases hu : IsSingle c
      · simp [h0, hu, tableVal]; ring
      · simp [h0, hu, tableVal]
  push_cast
  simp only [htab, sum_add_distrib, sum_sub_distrib, ← mul_sum, hE, sum_ite_eq', mem_univ,
    ite_true, andreevSharpTopBlock]
  push_cast; ring

/-- **The top sum is `2 N - P`**: on block counts at most `m`, the weighted sum read by the top
gate equals `2 · 2 ^ b` minus the sharper score. -/
theorem andreevSharpTopSum_eq (x : BitString b → Bool) (s : Fin b → ℕ) (hs : ∀ i, s i ≤ m) :
    andreevSharpTopSum b m x s = 2 * 2 ^ b - andreevSharpScore b m x s := by
  rw [andreevSharpTopSum, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma,
    sum_topWeight_ridge x s hs, sum_topWeight_load x s hs, sum_topWeight_square x s hs,
    sum_topWeight_product x s hs, sum_topWeight_zero x s hs, sum_topWeight_half x s hs,
    cast_andreevSharpTopAffine]
  have hsplit : ∑ S : Finset (Fin b), (4 * ((andreevSharpRange b m : ℝ) + 4) -
      if S = univ then ((andreevSharpRange b m : ℝ) + 4) * 2 ^ b else 0) *
        ((x 0).toNat : ℝ) * (((∑ i ∈ S, s i) / 2 : ℕ) : ℝ) =
      ((andreevSharpRange b m : ℝ) + 4) * ((x 0).toNat : ℝ) *
          (4 * ∑ S : Finset (Fin b), (((∑ i ∈ S, s i) / 2 : ℕ) : ℝ)) -
        ((andreevSharpRange b m : ℝ) + 4) * 2 ^ b * ((x 0).toNat : ℝ) *
          (((∑ i, s i) / 2 : ℕ) : ℝ) := by
    sum_ring [sub_mul, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  have hpow (X : ℝ) (h0 : b = 0 → X = 0) : (2 : ℝ) ^ (b - 1) * X = 2 ^ b / 2 * X := by
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp [h0 rfl]
    · have h2 : (2 : ℝ) ^ (b - 1) = 2 ^ b / 2 := by
        rw [eq_div_iff two_ne_zero, ← pow_succ, Nat.sub_add_cancel hb]
      rw [h2]
  have hp1 := hpow ((andreevSharpLoad b m x s : ℝ) ^ 2) fun hb => by
    subst hb
    have : andreevSharpLoad 0 m x s = 0 := by
      simpa [andreevSharpRange] using andreevSharpLoad_le x s hs
    simp [this]
  have hp2 := hpow (∑ i, (s i : ℝ) ^ 2) fun hb => by
    subst hb
    simp
  rw [hsplit, hp1, hp2, four_mul_sum_half s, andreevSharpScore]
  simp only [tableVal]
  linear_combination -((andreevSharpRange b m : ℝ) + 4) * 2 ^ b * ((x 0).toNat : ℝ) *
    (by exact_mod_cast (by omega : ((∑ i, s i) + 1) / 2 + (∑ i, s i) / 2 = ∑ i, s i) :
      ((((∑ i, s i) + 1) / 2 : ℕ) : ℝ) + (((∑ i, s i) / 2 : ℕ) : ℝ) = ∑ i, (s i : ℝ))

end TopSum

/-! ### The explicit circuit -/

section Circuit

variable (b m : ℕ)

/-- The bottom gate with index `idx`: integer weights `andreevFormWeight` on all inputs and an
integer threshold. -/
noncomputable abbrev andreevSharpBottomOp (idx : AndreevSharpIndex b m) : Op :=
  ⟨2 ^ b + b * m,
    fun i => (andreevFormWeight b m (andreevSharpTable b m idx) (andreevSharpBlock b m idx) i : ℝ),
    (andreevSharpThreshold b m idx : ℝ)⟩

/-- The integer input weights of the top gate. -/
def andreevSharpTopInput : Fin (2 ^ b + b * m) → ℤ :=
  andreevFormWeight b m (andreevSharpTopTable b m) fun _ => andreevSharpTopBlock b m

/-- **The sharper depth-two circuit for Andreev's function** (preprint, Theorem 5): bottom gates
indexed by `AndreevSharpIndex b m`, and a top gate reading the bottom gates and the inputs with
threshold `2 N`. -/
noncomputable def andreevSharpCircuit : Circuit signature (2 ^ b + b * m) 1 :=
  depthTwoInputs (fun j => andreevSharpBottomOp b m ((Fintype.equivFin _).symm j)) (fun _ => id)
    (fun j => (andreevSharpTopWeight b m ((Fintype.equivFin _).symm j) : ℝ))
    (fun i => (andreevSharpTopInput b m i : ℝ)) (2 * 2 ^ b)

variable {b m}

/-- A bottom gate of the circuit evaluates as `andreevSharpGate` on the table bits and block
counts. -/
theorem interpretation_andreevSharpBottomOp (idx : AndreevSharpIndex b m)
    (w : BitString (2 ^ b + b * m)) :
    interpretation (andreevSharpBottomOp b m idx) (fun a => w (id a)) =
      andreevSharpGate idx (andreevTable b m w) (andreevBlockCount b m w) :=
  interpretation_andreevFormWeight _ _ _ w

/-- The circuit compares `2 N` with the top sum on the table bits and block counts. -/
theorem eval_andreevSharpCircuit (w : BitString (2 ^ b + b * m)) (o : Fin 1) :
    (andreevSharpCircuit b m).eval interpretation w o =
      decide (2 * 2 ^ b ≤
        andreevSharpTopSum b m (andreevTable b m w) (andreevBlockCount b m w)) := by
  rw [andreevSharpCircuit, eval_depthTwoInputs]
  simp only [interpretation_andreevSharpBottomOp]
  refine congrArg (decide <| 2 * 2 ^ b ≤ ·) ?_
  rw [andreevSharpTopSum, ← (Fintype.equivFin (AndreevSharpIndex b m)).symm.sum_comp]
  refine congrArg (_ + ·) ?_
  unfold andreevSharpTopInput
  exact_mod_cast sum_andreevFormWeight_mul (andreevSharpTopTable b m)
    (fun _ => andreevSharpTopBlock b m) w

/-- **`andreevSharpCircuit b m` computes Andreev's function** on every input (preprint,
Theorem 5). -/
theorem computes_andreevSharpCircuit (b m : ℕ) :
    (andreevSharpCircuit b m).Computes interpretation (single (andreev b m)) := by
  intro w; funext o
  rw [eval_andreevSharpCircuit, single_apply, andreevSharpTopSum_eq _ _ (andreevBlockCount_le w),
    andreev_eq_andreevTable]
  have hm := andreevSharpScore_margin (andreevTable b m w) (andreevBlockCount b m w)
    (andreevBlockCount_le w)
  have : (0 : ℝ) < 2 ^ b := by positivity
  cases hx : andreevTable b m w (blockParities b (andreevBlockCount b m w))
  · simp; linarith [hm.1 hx]
  · simp; linarith [hm.2 hx]

/-- The circuit has depth at most `2`. -/
theorem depth_andreevSharpCircuit_le (b m : ℕ) : (andreevSharpCircuit b m).depth ≤ 2 :=
  depth_depthTwoInputs_le ..

/-- The circuit has `|AndreevSharpIndex b m|` bottom gates and one top gate. -/
theorem size_andreevSharpCircuit_eq_card (b m : ℕ) :
    (andreevSharpCircuit b m).size = Fintype.card (AndreevSharpIndex b m) + 1 :=
  size_depthTwoInputs ..

end Circuit

/-! ### The exact gate count -/

section Count

private theorem two_mul_ridgeLen_add_half (b m : ℕ) (S : Finset (Fin b)) :
    2 * (andreevSharpRidgeLen b m S + #S * m / 2) =
      (if S = ∅ then 0 else 2 ^ b) + 2 * (andreevSharpAmp m + m) * #S := by
  rw [andreevSharpRidgeLen]
  split_ifs with hS
  · subst hS; simp
  · obtain ⟨i, -⟩ := ne_empty_iff_nonempty.mp hS
    rw [show 2 ^ b = 2 * 2 ^ (b - 1) by rw [← pow_succ', Nat.sub_add_cancel i.pos],
      show (2 * andreevSharpAmp m + m) * #S = 2 * (andreevSharpAmp m * #S) + #S * m by ring,
      show 2 * (andreevSharpAmp m + m) * #S = 2 * (andreevSharpAmp m * #S) + 2 * (#S * m) by ring]
    omega

/-- The two halved terms of the gate count are even. -/
private theorem andreevSharp_count_even (b m : ℕ) :
    2 ^ b * (2 ^ b - 1) % 2 = 0 ∧ b * 2 ^ b * (m + andreevSharpAmp m) % 2 = 0 :=
  ⟨Nat.even_iff.mp (Nat.even_mul_pred_self _), by
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    · exact Nat.even_iff.mp (((Nat.even_pow.mpr ⟨even_two, hb.ne'⟩).mul_left b).mul_right _)⟩

/-- **Exact gate count** (preprint, Theorem 5, equation `eq:bestcount`): with `N = 2 ^ b` and
`α = ⌊(m - 1) / 2⌋`, the circuit has
`N (N - 1) / 2 + b N (m + α) / 2 + 2 (N - 1) + 2 α b + 3 b m + ⌈b m / 2⌉` bottom gates. -/
theorem card_andreevSharpIndex (b m : ℕ) :
    Fintype.card (AndreevSharpIndex b m) =
      2 ^ b * (2 ^ b - 1) / 2 + b * 2 ^ b * (m + andreevSharpAmp m) / 2 + 2 * (2 ^ b - 1) +
        2 * andreevSharpAmp m * b + 3 * (b * m) + (b * m + 1) / 2 := by
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Fintype.card_prod]
  have hsum : 2 * ∑ S : Finset (Fin b), (andreevSharpRidgeLen b m S + #S * m / 2) =
      2 ^ b * (2 ^ b - 1) + b * 2 ^ b * (m + andreevSharpAmp m) := by
    rw [mul_sum, sum_congr rfl fun S _ => two_mul_ridgeLen_add_half b m S, sum_add_distrib,
      sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul, filter_ne',
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_finset, Fintype.card_fin,
      ← mul_sum, mul_right_comm 2 (andreevSharpAmp m + m), two_mul_sum_card_finset]
    ring
  have := @Nat.one_le_two_pow b
  obtain ⟨heven1, heven2⟩ := andreevSharp_count_even b m
  rw [sum_add_distrib] at hsum
  rw [andreevSharpRange]
  omega

/-- **Size of the sharper circuit**: the bottom gates of `card_andreevSharpIndex` and one top
gate. -/
theorem size_andreevSharpCircuit (b m : ℕ) :
    (andreevSharpCircuit b m).size =
      2 ^ b * (2 ^ b - 1) / 2 + b * 2 ^ b * (m + andreevSharpAmp m) / 2 + 2 * (2 ^ b - 1) +
        2 * andreevSharpAmp m * b + 3 * (b * m) + (b * m + 1) / 2 + 1 := by
  rw [size_andreevSharpCircuit_eq_card, card_andreevSharpIndex]

end Count

/-! ### Weights -/

section Weights

variable {b m : ℕ}

/-- Every block coefficient of a bottom gate is `0` or `1`. -/
theorem andreevSharpBlock_eq_zero_or_one (idx : AndreevSharpIndex b m) (j : Fin b) :
    andreevSharpBlock b m idx j = 0 ∨ andreevSharpBlock b m idx j = 1 := by
  rcases idx with ⟨S, _⟩ | _ | ⟨i, _⟩ | ⟨i, _⟩ | _ | ⟨S, _⟩ <;>
    simp only [andreevSharpBlock, Pi.one_apply] <;> (try split_ifs) <;> simp

/-- **Bottom address weights lie in `{0, 1}`** (preprint, Theorem 5 and Section 5): every bottom
gate gives each address bit weight `0` or `1`, constant on each block. -/
theorem weight_andreevSharpBottomOp_blockVar (idx : AndreevSharpIndex b m) (j : Fin b)
    (t : Fin m) :
    (andreevSharpBottomOp b m idx).weight (andreevBlockVar b m j t) = 0 ∨
      (andreevSharpBottomOp b m idx).weight (andreevBlockVar b m j t) = 1 := by
  simp only [andreevFormWeight_blockVar]
  rcases andreevSharpBlock_eq_zero_or_one idx j with h | h <;> simp [h]

/-- **Every bottom gate is sign-coherent** for Andreev's blocks. -/
theorem isSignCoherent_andreevSharpBottomOp (idx : AndreevSharpIndex b m) :
    IsSignCoherent (andreevBlockVar b m) (argWeight (andreevSharpBottomOp b m idx) id) := by
  rw [argWeight_id]
  exact isSignCoherent_andreevFormWeight _ _ (andreevSharpBlock_eq_zero_or_one idx)

/-- **The bottom gates of the circuit are sign-coherent**, in the form consumed by lower bounds
over the gates read by the output gate: every such gate of `andreevSharpCircuit b m` has
sign-coherent input weights `inputWeight` for Andreev's blocks. -/
theorem isSignCoherent_inputWeight_andreevSharpCircuit {top : Fin (andreevSharpCircuit b m).size}
    (htop : (andreevSharpCircuit b m).outputs 0 = .gate top)
    {k : Fin (andreevSharpCircuit b m).size}
    (hk : k ∈ gateSupport (andreevSharpCircuit b m).program top) :
    IsSignCoherent (andreevBlockVar b m) (inputWeight (andreevSharpCircuit b m).program k) :=
  isSignCoherent_inputWeight_depthTwoInputs _ _ _ _ _
    (fun _ => isSignCoherent_andreevSharpBottomOp _) htop hk

/-- **Integer weights**: the bottom weights and thresholds, the top weights on gates and inputs, and
the top threshold of `andreevSharpCircuit b m` are integers. -/
theorem andreevSharpCircuit_int_weights :
    (∀ idx i, ∃ z : ℤ, (andreevSharpBottomOp b m idx).weight i = z) ∧
      (∀ idx, ∃ z : ℤ, (andreevSharpBottomOp b m idx).threshold = z) ∧
      (∀ idx : AndreevSharpIndex b m, ∃ z : ℤ, (andreevSharpTopWeight b m idx : ℝ) = z) ∧
      (∀ i, ∃ z : ℤ, (andreevSharpTopInput b m i : ℝ) = z) ∧
      ∃ z : ℤ, (2 * 2 ^ b : ℝ) = z :=
  ⟨fun _ _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩,
    ⟨2 * 2 ^ b, by push_cast; rfl⟩⟩

end Weights

/-! ### Weight magnitudes -/

section Magnitudes

variable {b m : ℕ}

/-- `2 α ≤ m` for the amplification `α = ⌊(m - 1) / 2⌋`. -/
theorem two_mul_andreevSharpAmp_le (m : ℕ) : 2 * andreevSharpAmp m ≤ m := by
  rw [andreevSharpAmp]; omega

/-- The load range is at most `2 n - 2`: `R + 2 ≤ 2 n` with `n = 2 ^ b + b m`. -/
theorem andreevSharpRange_add_two_le (b m : ℕ) :
    andreevSharpRange b m + 2 ≤ 2 * (2 ^ b + b * m) := by
  have h1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have h2 : 2 * andreevSharpAmp m * b ≤ b * m :=
    (Nat.mul_le_mul_right b (two_mul_andreevSharpAmp_le m)).trans_eq (mul_comm m b)
  rw [andreevSharpRange]; omega

/-- A nonzero address exists only for `b ≥ 1`. -/
private theorem one_le_of_ne_zero {c : BitString b} (h : c ≠ 0) : 1 ≤ b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · exact absurd (Subsingleton.elim c 0) h
  · exact hb

/-- Twice a table multiplier is at most `n`: `2 μ_c ≤ 2 ^ b + b m`. -/
theorem two_mul_andreevSharpMult_le (c : BitString b) :
    2 * andreevSharpMult b m c ≤ 2 ^ b + b * m := by
  unfold andreevSharpMult
  split_ifs with h0 hs
  · simp
  · have hb := one_le_of_ne_zero h0
    have := Nat.one_lt_two_pow (n := b) (by omega)
    have := (two_mul_andreevSharpAmp_le m).trans (Nat.le_mul_of_pos_left m hb)
    omega
  · have := Nat.one_lt_two_pow (n := b) (by have := one_le_of_ne_zero h0; omega)
    omega

/-- Every table coefficient of a bottom gate has absolute value at most `2 n`, with
`n = 2 ^ b + b m`. -/
theorem abs_andreevSharpTable_le (idx : AndreevSharpIndex b m) (c : BitString b) :
    |andreevSharpTable b m idx c| ≤ 2 * (2 ^ b + b * m : ℤ) := by
  have hμ : 2 * (andreevSharpMult b m c : ℤ) ≤ 2 ^ b + b * m := by
    exact_mod_cast two_mul_andreevSharpMult_le c
  have hB_ite {P : Prop} [Decidable P] (hP : P → 1 ≤ b) :
      |(if P then andreevSharpBig b m else 0)| ≤ 2 * (2 ^ b + b * m : ℤ) := by
    split_ifs with h
    · have : (2 : ℤ) ≤ 2 ^ b := mod_cast Nat.one_lt_two_pow (by have := hP h; omega)
      have : (0 : ℤ) ≤ b * m := by positivity
      rw [andreevSharpBig, abs_of_nonneg (by positivity)]; linarith
    · rw [abs_zero]; positivity
  have hn : (0 : ℤ) ≤ 2 ^ b + b * m := by positivity
  rcases idx with ⟨S, j⟩ | θ | ⟨i, ℓ⟩ | ⟨i, ℓ⟩ | j | ⟨S, j⟩
  · simp only [andreevSharpTable]
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right (by positivity)
      (by exact_mod_cast Bool.toNat_le _)).trans (by linarith)
  · simp only [andreevSharpTable]
    rw [abs_of_nonneg (by positivity)]
    linarith
  · simp only [andreevSharpTable, Pi.zero_apply, abs_zero]; positivity
  · exact hB_ite fun _ => Fin.pos i
  · exact hB_ite fun _ => Nat.pos_of_ne_zero fun hb => by
      have := j.isLt
      simp [hb] at this
  · exact hB_ite fun _ => Nat.pos_of_ne_zero fun hb => by
      subst hb; have := j.isLt; simp [Finset.eq_empty_of_isEmpty S] at this

/-- Every bottom threshold has absolute value at most `2 n`, with `n = 2 ^ b + b m`. -/
theorem abs_andreevSharpThreshold_le (idx : AndreevSharpIndex b m) :
    |andreevSharpThreshold b m idx| ≤ 2 * (2 ^ b + b * m : ℤ) := by
  have hN : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have hα := two_mul_andreevSharpAmp_le m
  have hR := andreevSharpRange_add_two_le b m
  have hpos (hb : 1 ≤ b) : m ≤ b * m ∧ 2 ≤ 2 ^ b :=
    ⟨Nat.le_mul_of_pos_left m hb, Nat.one_lt_two_pow (n := b) (by omega)⟩
  suffices h : 0 ≤ andreevSharpThreshold b m idx ∧
      andreevSharpThreshold b m idx ≤ ((2 * (2 ^ b + b * m) : ℕ) : ℤ) by
    rw [abs_of_nonneg h.1]; exact_mod_cast h.2
  rcases idx with ⟨S, j⟩ | θ | ⟨i, ℓ⟩ | ⟨i, ℓ⟩ | j | ⟨S, j⟩ <;>
    simp only [andreevSharpThreshold, andreevSharpBig] <;> refine ⟨by positivity, ?_⟩ <;> norm_cast
  · have hj := j.isLt
    unfold andreevSharpRidgeLen at hj
    have hS : #S ≤ b := (card_le_univ S).trans_eq (Fintype.card_fin b)
    have hamp : 2 * andreevSharpAmp m + m ≤ 2 * m := by omega
    have : (2 * andreevSharpAmp m + m) * #S ≤ 2 * (b * m) :=
      (Nat.mul_le_mul hamp hS).trans_eq (by ring)
    split_ifs at hj <;> omega
  · have := θ.isLt; omega
  · have := hpos (Fin.pos i); have := ℓ.isLt; omega
  · have := hpos (Fin.pos i); have := ℓ.isLt; omega
  · have hj := j.isLt
    have := hpos (Nat.pos_of_ne_zero fun hb => by simp [hb] at hj)
    omega
  · have hj := j.isLt
    have : #S * m ≤ b * m := Nat.mul_le_mul_right m ((card_le_univ S).trans_eq (Fintype.card_fin b))
    have := hpos (Nat.pos_of_ne_zero fun hb => by
      subst hb
      simp [Finset.eq_empty_of_isEmpty S] at hj)
    omega

/-- A bound on the table and block coefficients bounds every weight of `andreevFormWeight`. -/
theorem abs_andreevFormWeight_le {a : BitString b → ℤ} {β : Fin b → ℤ} {W : ℤ}
    (ha : ∀ c, |a c| ≤ W) (hβ : ∀ j, |β j| ≤ W) (i : Fin (2 ^ b + b * m)) :
    |andreevFormWeight b m a β i| ≤ W := by
  refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i <;>
    simp only [andreevFormWeight, Fin.addCases_left, Fin.addCases_right]
  exacts [ha _, hβ _]

/-- **Bottom weights are `O(n)`** (preprint, end of Appendix A): every input weight of every bottom
gate of `andreevSharpCircuit b m` has absolute value at most `2 n`, with `n = 2 ^ b + b m`. -/
theorem abs_weight_andreevSharpBottomOp_le (idx : AndreevSharpIndex b m)
    (i : Fin (2 ^ b + b * m)) :
    |(andreevSharpBottomOp b m idx).weight i| ≤ 2 * (2 ^ b + b * m : ℝ) := by
  have hn1 : (1 : ℤ) ≤ 2 * (2 ^ b + b * m) := by
    linarith [one_le_pow₀ (n := b) (by norm_num : (1 : ℤ) ≤ 2),
      show (0 : ℤ) ≤ b * m from by positivity]
  unfold andreevSharpBottomOp; dsimp only
  exact_mod_cast abs_andreevFormWeight_le (abs_andreevSharpTable_le idx)
    (fun j => by rcases andreevSharpBlock_eq_zero_or_one idx j with h | h <;>
      rw [h] <;> norm_num <;> linarith) i

/-- **Bottom thresholds are `O(n)`** (preprint, end of Appendix A): every bottom threshold of
`andreevSharpCircuit b m` has absolute value at most `2 n`, with `n = 2 ^ b + b m`. -/
theorem abs_threshold_andreevSharpBottomOp_le (idx : AndreevSharpIndex b m) :
    |(andreevSharpBottomOp b m idx).threshold| ≤ 2 * (2 ^ b + b * m : ℝ) := by
  unfold andreevSharpBottomOp; dsimp only
  exact_mod_cast abs_andreevSharpThreshold_le idx

private theorem andreevSharpRange_add_four_le (b m : ℕ) :
    (andreevSharpRange b m : ℤ) + 4 ≤ 2 * ((2 ^ b + b * m : ℤ) + 1) := by
  linarith [show (andreevSharpRange b m : ℤ) + 2 ≤ 2 * (2 ^ b + b * m) by
    exact_mod_cast andreevSharpRange_add_two_le b m]

private theorem le_n_of_one_le {b : ℕ} (hb : 1 ≤ b) (m : ℕ) : (m : ℤ) ≤ 2 ^ b + b * m :=
  (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hb : (1 : ℤ) ≤ b)).trans
    (le_add_of_nonneg_left (by positivity))

private theorem abs_andreevSharpTopWeight_ridge_le (S : Finset (Fin b))
    (j : Fin (andreevSharpRidgeLen b m S)) :
    |andreevSharpTopWeight b m (.inl ⟨S, j⟩)| ≤ 16 * (2 ^ b + b * m : ℤ) := by
  have hj := j.isLt
  unfold andreevSharpRidgeLen at hj
  split_ifs at hj
  · omega
  have hJ : 2 * (j : ℤ) + 1 ≤ 2 ^ b + (2 * andreevSharpAmp m + m) * #S := by
    exact_mod_cast (by omega : 2 * j.val + 1 ≤ 2 ^ b + (2 * andreevSharpAmp m + m) * #S)
  have hbN : (b : ℤ) ≤ 2 ^ b := by exact_mod_cast Nat.lt_two_pow_self.le
  have hS : (#S : ℤ) ≤ b := by exact_mod_cast (card_le_univ S).trans_eq (Fintype.card_fin b)
  have hα : 2 * (andreevSharpAmp m : ℤ) ≤ m := by exact_mod_cast two_mul_andreevSharpAmp_le m
  have hbm1 : (m - 1 : ℤ) * #S ≤ b * m :=
    (mul_le_mul (by omega) hS (by positivity) (by positivity)).trans_eq (mul_comm _ _)
  have hαb : 2 * (andreevSharpAmp m : ℤ) * b ≤ b * m :=
    (mul_le_mul_of_nonneg_right hα (by positivity)).trans_eq (mul_comm (m : ℤ) b)
  have h2α : 2 * (andreevSharpAmp m : ℤ) + 1 ≤ m + 1 := by omega
  have hαS : (2 * (andreevSharpAmp m : ℤ) + 1) * #S ≤ b * m + b :=
    (mul_le_mul h2α hS (by positivity) (by positivity)).trans_eq (by ring)
  simp only [andreevSharpTopWeight, andreevSharpKappa]
  have : (0 : ℤ) ≤ j ∧ (0 : ℤ) ≤ b * m ∧ (0 : ℤ) ≤ (2 * (andreevSharpAmp m : ℤ) + 1) * b :=
    ⟨by positivity, by positivity, by positivity⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Top weights on the bottom gates are `O(n ^ 2)`**: each has absolute value at most
`2 (n + 1) (n + 4)`, with `n = 2 ^ b + b m`. The largest, such as `(R + 4) N` on the zero-address
gates, are `Θ(N n)`; the ridge weights are at most `16 n`. -/
theorem abs_andreevSharpTopWeight_le (idx : AndreevSharpIndex b m) :
    |andreevSharpTopWeight b m idx| ≤
      2 * ((2 ^ b + b * m : ℤ) + 1) * ((2 ^ b + b * m : ℤ) + 4) := by
  set n : ℤ := 2 ^ b + b * m
  have hN : (2 ^ b : ℤ) ≤ n := by linarith [show (0 : ℤ) ≤ b * m from by positivity]
  have hR4 := andreevSharpRange_add_four_le b m
  have hhalf {hb : 1 ≤ b} (k : ℤ) : (2 : ℤ) ^ (b - 1) * (2 * k) = 2 ^ b * k := by
    rw [← mul_assoc, mul_comm ((2 : ℤ) ^ (b - 1)), ← pow_succ']; congr 2; omega
  rcases idx with ⟨S, j⟩ | θ | ⟨i, ℓ⟩ | ⟨i, ℓ⟩ | j | ⟨S, j⟩
  · exact (abs_andreevSharpTopWeight_ridge_le S j).trans (by linarith [sq_nonneg (2 * n - 3)])
  · have hb : 1 ≤ b := Nat.pos_of_ne_zero fun hb0 => by
      have := θ.isLt; simp [hb0, andreevSharpRange] at this
    have := θ.isLt
    simp only [andreevSharpTopWeight, abs_neg, abs_of_nonneg (by positivity :
      (0 : ℤ) ≤ 2 ^ (b - 1) * (2 * θ + 1))]
    exact ((mul_le_mul_of_nonneg_left (show 2 * (θ : ℤ) + 1 ≤ 2 * andreevSharpRange b m by omega)
      (by positivity)).trans_eq (hhalf (hb := hb) _)).trans
      ((mul_le_mul (show (2 : ℤ) ^ b ≤ n + 4 by linarith)
        (show (andreevSharpRange b m : ℤ) ≤ 2 * (n + 1) by linarith)
        (by positivity) (by positivity)).trans_eq (by ring))
  · have := ℓ.isLt
    simp only [andreevSharpTopWeight, abs_neg, abs_of_nonneg (by positivity :
      (0 : ℤ) ≤ 2 ^ (b - 1) * (2 * ℓ + 1))]
    exact ((mul_le_mul_of_nonneg_left (show 2 * (ℓ : ℤ) + 1 ≤ 2 * m by omega)
      (by positivity)).trans_eq (hhalf (hb := Fin.pos i) _)).trans
      ((mul_le_mul (show (2 : ℤ) ^ b ≤ n + 4 by linarith)
        (show (m : ℤ) ≤ 2 * (n + 1) by linarith [le_n_of_one_le (Fin.pos i) m])
        (by positivity) (by positivity)).trans_eq (by ring))
  · have : 2 * (andreevSharpAmp m : ℤ) ≤ m := by exact_mod_cast two_mul_andreevSharpAmp_le m
    simp only [andreevSharpTopWeight, abs_neg, abs_of_nonneg (by positivity :
      (0 : ℤ) ≤ 2 * 2 ^ b * (1 + andreevSharpAmp m))]
    exact mul_le_mul (by linarith) (by linarith [le_n_of_one_le (Fin.pos i) m])
      (by positivity) (by positivity)
  · simp only [andreevSharpTopWeight, abs_neg, abs_of_nonneg (by positivity :
      (0 : ℤ) ≤ (andreevSharpRange b m + 4) * 2 ^ b)]
    exact mul_le_mul hR4 (by linarith) (by positivity) (by positivity)
  · have hfac : andreevSharpTopWeight b m (.inr (.inr (.inr (.inr (.inr ⟨S, j⟩))))) =
        ((andreevSharpRange b m : ℤ) + 4) * (4 - if S = univ then 2 ^ b else 0) := by
      by_cases hS : S = univ <;> simp [andreevSharpTopWeight, hS] <;> ring
    have hle : |(4 : ℤ) - if S = univ then 2 ^ b else 0| ≤ n + 4 := by
      have : (1 : ℤ) ≤ 2 ^ b := one_le_pow₀ (by norm_num)
      split_ifs <;> [exact abs_le.mpr ⟨by linarith, by linarith⟩; (simp; linarith)]
    rw [hfac, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ andreevSharpRange b m + 4)]
    exact mul_le_mul hR4 hle (abs_nonneg _) (by positivity)

/-- `27 N x ^ 2 ≤ 4 (N + x) ^ 3`, from `4 (N + x) ^ 3 - 27 N x ^ 2 = (x - 2 N) ^ 2 (N + 4 x)`. -/
private theorem twentyseven_mul_sq_le {N x : ℤ} (hN : 0 ≤ N) (hx : 0 ≤ x) :
    27 * N * x ^ 2 ≤ 4 * (N + x) ^ 3 := by
  linarith [mul_nonneg (sq_nonneg (x - 2 * N)) (by positivity : 0 ≤ N + 4 * x)]

/-- A top input weight is either at most `2 n (n + 1)`, or it sits on a weight-one address
(so `b ≥ 1`) and is at most `2 N α ^ 2 + 2 N`. -/
private theorem abs_andreevSharpTopInput_cases (i : Fin (2 ^ b + b * m)) :
    |andreevSharpTopInput b m i| ≤ 2 * (2 ^ b + b * m : ℤ) * ((2 ^ b + b * m : ℤ) + 1) ∨
      1 ≤ b ∧ |andreevSharpTopInput b m i| ≤
        2 * 2 ^ b * (andreevSharpAmp m : ℤ) ^ 2 + 2 * 2 ^ b := by
  set n : ℤ := 2 ^ b + b * m
  have hN : (2 ^ b : ℤ) ≤ n := by linarith [show (0 : ℤ) ≤ b * m from by positivity]
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;>
    simp only [andreevSharpTopInput, andreevFormWeight, Fin.addCases_left, Fin.addCases_right]
  · set c := (BitString.equivFin b).symm k
    simp only [andreevSharpTopTable]
    by_cases h0 : c = 0
    · left
      simp only [h0, ↓reduceIte, not_isSingle_zero, add_zero,
        abs_of_nonneg (by positivity : (0 : ℤ) ≤ (andreevSharpRange b m + 4) * 2 ^ b)]
      exact (mul_le_mul (andreevSharpRange_add_four_le b m) hN (by positivity)
        (by positivity)).trans_eq (by ring)
    by_cases hu : IsSingle c
    · refine .inr ⟨one_le_of_ne_zero h0, ?_⟩
      simp only [h0, hu, ↓reduceIte, abs_le]
      have : (0 : ℤ) ≤ 2 ^ b * (andreevSharpAmp m : ℤ) ^ 2 := by positivity
      have : (1 : ℤ) ≤ 2 ^ b := one_le_pow₀ (by norm_num)
      exact ⟨by linarith, by linarith⟩
    · left
      simp only [h0, hu, ↓reduceIte, add_zero, abs_neg,
        abs_of_nonneg (by positivity : (0 : ℤ) ≤ 4 * 2 ^ b)]
      have : (1 : ℤ) ≤ 2 ^ b := one_le_pow₀ (by norm_num)
      exact (mul_le_mul_of_nonneg_left (by linarith : (2 : ℤ) ≤ n + 1)
        (by positivity : (0 : ℤ) ≤ 2 * n)).trans' (by linarith)
  · left
    have hb : 1 ≤ b := Nat.pos_of_ne_zero fun hb => by
      have hk := k.isLt
      simp [hb] at hk
    have : 2 * (andreevSharpAmp m : ℤ) ≤ m := by exact_mod_cast two_mul_andreevSharpAmp_le m
    simp only [andreevSharpTopBlock, abs_of_nonneg (by positivity :
      (0 : ℤ) ≤ 2 * andreevSharpAmp m * 2 ^ b)]
    exact (mul_le_mul (by linarith [le_n_of_one_le hb m] : (2 : ℤ) * andreevSharpAmp m ≤ 2 * n)
      (by linarith : (2 : ℤ) ^ b ≤ n + 1) (by positivity) (by positivity)).trans_eq (by ring)

/-- The weight-one top input weights: `27 b ^ 2 (2 N α ^ 2) ≤ 2 n ^ 3`, since `4 α ^ 2 ≤ m ^ 2`
and `27 N (b m) ^ 2 ≤ 4 (N + b m) ^ 3`. -/
private theorem sq_mul_amp_sq_le (b m : ℕ) :
    27 * b ^ 2 * (2 * 2 ^ b * (andreevSharpAmp m : ℤ) ^ 2) ≤ 2 * (2 ^ b + b * m : ℤ) ^ 3 := by
  have hα : 2 * (andreevSharpAmp m : ℤ) ≤ m := by exact_mod_cast two_mul_andreevSharpAmp_le m
  have hsq : 4 * (andreevSharpAmp m : ℤ) ^ 2 ≤ m ^ 2 :=
    (mul_le_mul hα hα (by positivity) (by positivity)).trans_eq' (by ring) |>.trans_eq (sq _).symm
  have hcube := twentyseven_mul_sq_le (N := 2 ^ b) (x := b * m) (by positivity) (by positivity)
  have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℤ) ≤ 27 * b ^ 2 * 2 ^ b)
  linarith

/-- `N ≤ n (n + 1)`. -/
private theorem two_pow_le_mul_succ (b m : ℕ) :
    (2 : ℤ) ^ b ≤ (2 ^ b + b * m) * ((2 ^ b + b * m) + 1) := by
  have hbm : (0 : ℤ) ≤ b * m := by positivity
  have : (1 : ℤ) ≤ 2 ^ b + b * m := by linarith [one_le_pow₀ (n := b) (by norm_num : (1 : ℤ) ≤ 2)]
  exact (mul_le_mul_of_nonneg_left (by linarith : (1 : ℤ) ≤ 2 ^ b + b * m + 1)
    (by positivity)).trans' (by linarith)

/-- **Top input weights, sharp form**: `27 b ^ 2 |v_i| ≤ 2 n ^ 3 + 54 b ^ 2 n (n + 1)`, with
`n = 2 ^ b + b m`. Only the weights `2 N (α ^ 2 - 1)` on the weight-one table addresses exceed
`2 n (n + 1)`, and they are `O(N m ^ 2) = O(n ^ 3 / b ^ 2)`. -/
theorem sq_mul_abs_andreevSharpTopInput_le (i : Fin (2 ^ b + b * m)) :
    27 * b ^ 2 * |andreevSharpTopInput b m i| ≤
      2 * (2 ^ b + b * m : ℤ) ^ 3 +
        54 * b ^ 2 * ((2 ^ b + b * m : ℤ) * ((2 ^ b + b * m : ℤ) + 1)) := by
  have hb2 : (0 : ℤ) ≤ 27 * b ^ 2 := by positivity
  have hcube : (0 : ℤ) ≤ (2 ^ b + b * m : ℤ) ^ 3 := by positivity
  rcases abs_andreevSharpTopInput_cases i with h | ⟨-, h⟩
  · linarith [mul_le_mul_of_nonneg_left h hb2]
  · linarith [mul_le_mul_of_nonneg_left h hb2, sq_mul_amp_sq_le b m,
      mul_le_mul_of_nonneg_left (two_pow_le_mul_succ b m) hb2]

/-- **Top input weights are `O(n ^ 3)`** (preprint, end of Appendix A):
`27 |v_i| ≤ 2 n ^ 3 + 54 n (n + 1)`, with `n = 2 ^ b + b m`. -/
theorem abs_andreevSharpTopInput_le (i : Fin (2 ^ b + b * m)) :
    27 * |andreevSharpTopInput b m i| ≤
      2 * (2 ^ b + b * m : ℤ) ^ 3 + 54 * ((2 ^ b + b * m : ℤ) * ((2 ^ b + b * m : ℤ) + 1)) := by
  have : (0 : ℤ) ≤ (2 ^ b + b * m : ℤ) ^ 3 := by positivity
  rcases abs_andreevSharpTopInput_cases i with h | ⟨hb, h⟩
  · linarith
  have hamp := mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.one_le_pow _ _ hb : (1 : ℤ) ≤ b ^ 2)
    (by positivity : (0 : ℤ) ≤ 27 * (2 * 2 ^ b * (andreevSharpAmp m : ℤ) ^ 2))
  linarith [sq_mul_amp_sq_le b m, two_pow_le_mul_succ b m]

/-- The circuit-wide polynomial: `(2 n ^ 3 + 54 (n + 1) (n + 4)) / 27`. -/
private theorem andreevSharp_bounds_le (b m : ℕ) :
    2 * (2 ^ b + b * m : ℝ) ≤ (2 * (2 ^ b + b * m : ℝ) ^ 3 +
      54 * (((2 ^ b + b * m : ℝ) + 1) * ((2 ^ b + b * m : ℝ) + 4))) / 27 ∧
    2 * ((2 ^ b + b * m : ℝ) + 1) * ((2 ^ b + b * m : ℝ) + 4) ≤ (2 * (2 ^ b + b * m : ℝ) ^ 3 +
      54 * (((2 ^ b + b * m : ℝ) + 1) * ((2 ^ b + b * m : ℝ) + 4))) / 27 ∧
    (2 * (2 ^ b + b * m : ℝ) ^ 3 + 54 * ((2 ^ b + b * m : ℝ) * ((2 ^ b + b * m : ℝ) + 1))) / 27 ≤
      (2 * (2 ^ b + b * m : ℝ) ^ 3 +
        54 * (((2 ^ b + b * m : ℝ) + 1) * ((2 ^ b + b * m : ℝ) + 4))) / 27 := by
  set n : ℝ := 2 ^ b + b * m
  have : 1 ≤ n := by
    have : (1 : ℝ) ≤ 2 ^ b := one_le_pow₀ (n := b) (by norm_num)
    have : (0 : ℝ) ≤ b * m := by positivity
    linarith
  have := mul_le_mul_of_nonneg_left (show 1 ≤ n + 4 by linarith)
    (show 0 ≤ 2 * (n + 1) by positivity)
  have := mul_le_mul_of_nonneg_left (show n ≤ n + 4 by linarith)
    (show 0 ≤ n + 1 by positivity)
  have : 0 ≤ n ^ 3 := by positivity
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **All weights of the circuit are polynomial in `n`** (preprint, Theorem 5): every weight of
every gate of `andreevSharpCircuit b m` satisfies `27 |w| ≤ 2 n ^ 3 + 54 (n + 1) (n + 4)`, with
`n = 2 ^ b + b m`. -/
theorem abs_weight_andreevSharpCircuit_le (k : Fin (andreevSharpCircuit b m).size)
    (a : Fin ((andreevSharpCircuit b m).program.lines k).op.arity) :
    27 * |((andreevSharpCircuit b m).program.lines k).op.weight a| ≤
      2 * (2 ^ b + b * m : ℝ) ^ 3 +
        54 * (((2 ^ b + b * m : ℝ) + 1) * ((2 ^ b + b * m : ℝ) + 4)) := by
  obtain ⟨h1, h2, h3⟩ := andreevSharp_bounds_le b m
  rw [mul_comm, ← le_div_iff₀ (by norm_num)]
  refine abs_weight_lines_depthTwoInputs_le _ _ _ _ _
    (fun _ i => (abs_weight_andreevSharpBottomOp_le _ i).trans h1)
    (fun _ => ?_) (fun i => ?_) k a
  · refine le_trans ?_ h2
    exact_mod_cast abs_andreevSharpTopWeight_le _
  · refine le_trans ?_ h3
    rw [le_div_iff₀ (by norm_num), mul_comm]
    exact_mod_cast abs_andreevSharpTopInput_le i

/-- **All thresholds of the circuit are polynomial in `n`**: every threshold of
`andreevSharpCircuit b m` satisfies `27 |θ| ≤ 2 n ^ 3 + 54 (n + 1) (n + 4)`, with
`n = 2 ^ b + b m`. -/
theorem abs_threshold_andreevSharpCircuit_le (k : Fin (andreevSharpCircuit b m).size) :
    27 * |((andreevSharpCircuit b m).program.lines k).op.threshold| ≤
      2 * (2 ^ b + b * m : ℝ) ^ 3 +
        54 * (((2 ^ b + b * m : ℝ) + 1) * ((2 ^ b + b * m : ℝ) + 4)) := by
  obtain ⟨h1, -, -⟩ := andreevSharp_bounds_le b m
  rw [mul_comm, ← le_div_iff₀ (by norm_num)]
  refine abs_threshold_lines_depthTwoInputs_le _ _ _ _ _
    (fun _ => (abs_threshold_andreevSharpBottomOp_le _).trans h1) (le_trans ?_ h1) k
  have : (0 : ℝ) ≤ b * m := by positivity
  rw [abs_of_nonneg (by positivity)]
  linarith

/-- **Bottom gates of the circuit have `O(n)` input weights**, in the program's `inputWeight`
form: every gate other than the output gate has input weights of absolute value at most `2 n`. -/
theorem abs_inputWeight_andreevSharpCircuit_le {k : Fin (andreevSharpCircuit b m).size}
    (hk : (andreevSharpCircuit b m).outputs 0 ≠ .gate k) (i : Fin (2 ^ b + b * m)) :
    |inputWeight (andreevSharpCircuit b m).program k i| ≤ 2 * (2 ^ b + b * m : ℝ) := by
  obtain ⟨j, hj⟩ := inputWeight_depthTwoInputs_of_ne _ _ _ _ _ hk
  unfold andreevSharpCircuit
  rw [congrFun hj i, argWeight_id]
  exact abs_weight_andreevSharpBottomOp_le _ i

end Magnitudes

/-! ### Size corollaries -/

section Corollaries

/-- Twice the gate count, without divisions. -/
theorem two_mul_size_andreevSharpCircuit (b m : ℕ) :
    2 * (andreevSharpCircuit b m).size =
      2 ^ b * (2 ^ b - 1) + b * 2 ^ b * (m + andreevSharpAmp m) + 4 * (2 ^ b - 1) +
        4 * andreevSharpAmp m * b + 6 * (b * m) + 2 * ((b * m + 1) / 2) + 2 := by
  obtain ⟨heven1, heven2⟩ := andreevSharp_count_even b m
  rw [size_andreevSharpCircuit, mul_assoc 2, mul_assoc 4]; omega

/-- **Exact size at balance** (preprint, Theorem 5): if `2 ^ b = b m` and `n = 2 ^ b + b m`, then
`16 · size = 5 n² - 4 n b + 48 n - 32 b - 16`, that is,
`size = (5/16) n² - (n/4) log₂(n/2) + 3 n - 2 log₂(n/2) - 1`. -/
theorem size_andreevSharpCircuit_of_balanced {b m : ℕ} (h : 2 ^ b = b * m) :
    16 * ((andreevSharpCircuit b m).size : ℤ) =
      5 * ((2 ^ b + b * m : ℕ) : ℤ) ^ 2 - 4 * ((2 ^ b + b * m : ℕ) : ℤ) * b +
        48 * ((2 ^ b + b * m : ℕ) : ℤ) - 32 * b - 16 := by
  obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨m, h⟩
  set B := 2 ^ j
  have hjlt : j < B := Nat.lt_two_pow_self
  have hm : m = 2 ^ (B - j) :=
    Nat.eq_of_mul_eq_mul_left (by positivity) (h.symm.trans (by rw [← pow_add]; congr 1; omega))
  obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k :=
    ⟨2 ^ (B - j - 1), by rw [hm, ← pow_succ']; congr 1; omega⟩
  have hkpos : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 => by
    have : 0 < 2 * k := hm ▸ by positivity
    omega
  have hN : 2 ^ B = 2 * (B * k) := by rw [h]; ring
  have h2 := two_mul_size_andreevSharpCircuit B (2 * k)
  generalize (andreevSharpCircuit B (2 * k)).size = S at h2 ⊢
  rw [show andreevSharpAmp (2 * k) = k - 1 by rw [andreevSharpAmp]; omega, hN,
    show (B * (2 * k) + 1) / 2 = B * k by omega] at h2
  have hBk : 1 ≤ B * k := Nat.mul_pos Nat.one_le_two_pow hkpos
  zify [hBk, show 1 ≤ 2 * (B * k) by omega, hkpos, show 1 ≤ B from Nat.one_le_two_pow] at h2
  rw [hN]
  push_cast
  linear_combination 8 * h2

/-- **Size for `m = ⌊2 ^ b / b⌋`** (preprint, Theorem 5): with `n = 2 ^ b + b m`,
`16 · size ≤ 5 (n + b)² + 52 (n + b) + 24`, so `size ≤ (5/16) n² + O(n log n)` since
`b ≤ log₂ n` (`le_log_two_andreev_length`). More generally this holds whenever
`2 ^ b < b (m + 1)` and `b m ≤ 2 ^ b`. -/
theorem size_andreevSharpCircuit_le_of_le {b m : ℕ} (hle : b * m ≤ 2 ^ b)
    (hlt : 2 ^ b < b * (m + 1)) :
    16 * (andreevSharpCircuit b m).size ≤
      5 * (2 ^ b + b * m + b) ^ 2 + 52 * (2 ^ b + b * m + b) + 24 := by
  have h2 := two_mul_size_andreevSharpCircuit b m
  have hα := two_mul_andreevSharpAmp_le m
  set N := 2 ^ b with hN
  simp only [← hN] at h2 ⊢
  have : 1 ≤ N := Nat.one_le_two_pow
  have : 2 * (andreevSharpAmp m * b) ≤ b * m := by
    rw [← mul_assoc]; exact (Nat.mul_le_mul_right b hα).trans_eq (mul_comm m b)
  have : 2 * (b * N * (m + andreevSharpAmp m)) ≤ 3 * (N * N) :=
    ((Nat.mul_le_mul_left N (by rw [mul_add, mul_add, mul_comm b (andreevSharpAmp m)]; omega :
      2 * (b * (m + andreevSharpAmp m)) ≤ 3 * N)).trans_eq' (by ring)).trans_eq (by ring)
  have : 4 * (N * N) ≤ (N + b * m + b) ^ 2 := by
    have hn : 2 * N ≤ N + b * m + b := by rw [Nat.mul_add, mul_one] at hlt; omega
    exact ((Nat.mul_le_mul hn hn).trans_eq (sq _).symm).trans' (by ring_nf; rfl)
  have := Nat.mul_le_mul_left N (Nat.sub_le N 1)
  have := Nat.sub_le N 1
  have := Nat.mul_div_le (b * m + 1) 2
  rw [mul_assoc 4 (andreevSharpAmp m) b] at h2; omega

/-- The block count `b` is at most `log₂ n` for `n = 2 ^ b + b m`. -/
theorem le_log_two_andreev_length (b m : ℕ) : b ≤ Nat.log 2 (2 ^ b + b * m) :=
  Nat.le_log_of_pow_le one_lt_two (Nat.le_add_right _ _)

/-- **The floor-balanced specialization** `m = ⌊2 ^ b / b⌋` (for `b ≥ 1`):
`16 · size ≤ 5 (n + b)² + 52 (n + b) + 24` with `n = 2 ^ b + b m`. -/
theorem size_andreevSharpCircuit_floor_le {b : ℕ} (hb : 1 ≤ b) :
    16 * (andreevSharpCircuit b (2 ^ b / b)).size ≤
      5 * (2 ^ b + b * (2 ^ b / b) + b) ^ 2 + 52 * (2 ^ b + b * (2 ^ b / b) + b) + 24 :=
  size_andreevSharpCircuit_le_of_le (Nat.mul_div_le _ _) (by
    have := Nat.lt_mul_div_succ (2 ^ b) (show 0 < b by omega)
    linarith)

end Corollaries

end Cslib.Circuits.Boolean.WeightedThreshold

end

/-! ## Exact depth-two threshold circuit for two address blocks -/

@[expose] public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open BitString Finset

/-! ### Staircases with even thresholds -/

/-- **Even staircase**: `∑_{j < L} [2 (j + 1) ≤ t] = ⌊t / 2⌋` for `0 ≤ t` and `⌊t / 2⌋ ≤ L`. -/
theorem sum_decide_two_mul_succ_le {t : ℤ} {L : ℕ} (h0 : 0 ≤ t) (h : t / 2 ≤ L) :
    ∑ j : Fin L, ((decide (2 * ((j : ℤ) + 1) ≤ t)).toNat : ℤ) = t / 2 := by
  obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have hq : t / 2 ≤ L := by omega
  rw [show (t : ℤ) / 2 = ((t / 2 : ℕ) : ℤ) by omega, ← sum_decide_succ_le hq]
  exact sum_congr rfl fun j _ =>
    congrArg Nat.cast (congrArg Bool.toNat (decide_eq_decide.mpr (by omega)))

/-! ### The bottom gates -/

section Gates

variable (m : ℕ)

/-- Index type of the bottom gates: `(i, r, j)` for the block staircases
`[s_i + x_{andreevTwoBlocksAddr i r} ≥ 2 (j + 1)]`, `j < ⌈m / 2⌉`, and `j < m` for the sum
staircase `[s₀ + s₁ + x_0 ≥ 2 (j + 1)]`. -/
abbrev AndreevTwoBlocksIndex : Type :=
  (Fin 2 × Bool × Fin ((m + 1) / 2)) ⊕ Fin m

/-- The table address read by the block staircase `(i, r)`: the zero address for `r = false`, the
unit address of the other block for `r = true`. -/
def andreevTwoBlocksAddr (i : Fin 2) (r : Bool) : BitString 2 :=
  if r then Pi.single i.rev true else 0

variable {m}

/-- Table coefficients of the bottom gates. -/
def andreevTwoBlocksTable : AndreevTwoBlocksIndex m → BitString 2 → ℤ
  | .inl (i, r, _) => fun c => if c = andreevTwoBlocksAddr i r then 1 else 0
  | .inr _ => fun c => if c = 0 then 1 else 0

/-- Block coefficients of the bottom gates; all lie in `{0, 1}`. -/
def andreevTwoBlocksBlock : AndreevTwoBlocksIndex m → Fin 2 → ℤ
  | .inl (i, _, _) => fun l => if l = i then 1 else 0
  | .inr _ => 1

/-- Thresholds of the bottom gates. -/
def andreevTwoBlocksThreshold : AndreevTwoBlocksIndex m → ℤ
  | .inl (_, _, j) => 2 * ((j : ℤ) + 1)
  | .inr j => 2 * ((j : ℤ) + 1)

/-- Top weights on the bottom gates. -/
def andreevTwoBlocksTopWeight : AndreevTwoBlocksIndex m → ℤ
  | .inl (_, r, _) => if r then -4 else -8
  | .inr _ => -8

/-- Top table coefficients: `16 x_0 + 4 x_{e₀} + 3 x_{e₁} + 2 x_𝟙`. -/
def andreevTwoBlocksTopTable (c : BitString 2) : ℤ :=
  (if c = 0 then 16 else 0) + (if c = Pi.single 0 true then 4 else 0) +
    (if c = Pi.single 1 true then 3 else 0) + if c = (fun _ => true) then 2 else 0

variable (m) in
/-- The weighted sum read by the top gate, for table bits `x` and block counts `s`. -/
def andreevTwoBlocksTopSum (x : BitString 2 → Bool) (s : Fin 2 → ℕ) : ℤ :=
  ∑ idx : AndreevTwoBlocksIndex m, andreevTwoBlocksTopWeight idx *
      (decide (andreevTwoBlocksThreshold idx ≤ ∑ c, andreevTwoBlocksTable idx c * (x c).toNat +
        ∑ l, andreevTwoBlocksBlock idx l * s l)).toNat +
    (∑ c, andreevTwoBlocksTopTable c * (x c).toNat + ∑ l, 10 * (s l : ℤ))

end Gates

/-! ### The top sum depends on the counts only through their parities -/

section TopSum

variable {m : ℕ}

/-- **Closed form of the top sum**: on counts at most `m`, every staircase contributes
`⌊(s + y) / 2⌋`. -/
theorem andreevTwoBlocksTopSum_eq (x : BitString 2 → Bool) (s : Fin 2 → ℕ)
    (hs : ∀ i, s i ≤ m) :
    andreevTwoBlocksTopSum m x s =
      -8 * ((((x 0).toNat : ℤ) + s 0) / 2) - 4 * ((((x (Pi.single 1 true)).toNat : ℤ) + s 0) / 2)
        - 8 * ((((x 0).toNat : ℤ) + s 1) / 2) -
        4 * ((((x (Pi.single 0 true)).toNat : ℤ) + s 1) / 2) -
        8 * ((((x 0).toNat : ℤ) + (s 0 + s 1)) / 2) + 16 * (x 0).toNat +
        4 * (x (Pi.single 0 true)).toNat + 3 * (x (Pi.single 1 true)).toNat +
        2 * (x fun _ => true).toNat + 10 * s 0 + 10 * s 1 := by
  have hblock (c : BitString 2) (i : Fin 2) :
      ∑ j : Fin ((m + 1) / 2), ((decide (2 * ((j : ℤ) + 1) ≤ ((x c).toNat : ℤ) + s i)).toNat : ℤ) =
        (((x c).toNat : ℤ) + s i) / 2 :=
    sum_decide_two_mul_succ_le (by positivity)
      (by have := hs i; have := Bool.toNat_le (x c); omega)
  have hsum : ∑ j : Fin m,
      ((decide (2 * ((j : ℤ) + 1) ≤ ((x 0).toNat : ℤ) + (s 0 + s 1))).toNat : ℤ) =
        (((x 0).toNat : ℤ) + (s 0 + s 1)) / 2 :=
    sum_decide_two_mul_succ_le (by positivity)
      (by have := hs 0; have := hs 1; have := Bool.toNat_le (x 0); omega)
  simp only [andreevTwoBlocksTopSum, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fintype.sum_bool, andreevTwoBlocksTopWeight, andreevTwoBlocksThreshold, andreevTwoBlocksTable,
    andreevTwoBlocksBlock, andreevTwoBlocksTopTable, andreevTwoBlocksAddr, ite_mul, one_mul,
    zero_mul, sum_ite_eq', mem_univ, ite_true, Fin.isValue,
    ← mul_sum, add_mul, sum_add_distrib, Pi.one_apply]
  simp only [show (Fin.rev 0 : Fin 2) = 1 from rfl, show (Fin.rev 1 : Fin 2) = 0 from rfl,
    Bool.false_eq_true, ite_false, one_ne_zero, zero_ne_one, add_zero, zero_add, ← mul_sum,
    hblock, hsum]
  ring

/-- **The finite check**: on counts at most `m`, the top sum is at least `13` exactly when the table
bit at the parities of the counts is `1`. -/
theorem thirteen_le_andreevTwoBlocksTopSum_iff (x : BitString 2 → Bool) (s : Fin 2 → ℕ)
    (hs : ∀ i, s i ≤ m) :
    13 ≤ andreevTwoBlocksTopSum m x s ↔ x (blockParities 2 s) = true := by
  rw [andreevTwoBlocksTopSum_eq x s hs]
  have h0 := Bool.toNat_le (x 0)
  have h1 := Bool.toNat_le (x (Pi.single 0 true))
  have h2 := Bool.toNat_le (x (Pi.single 1 true))
  have h3 := Bool.toNat_le (x fun _ => true)
  rcases Nat.mod_two_eq_zero_or_one (s 0) with p0 | p0 <;>
    rcases Nat.mod_two_eq_zero_or_one (s 1) with p1 | p1
  · rw [show blockParities 2 s = 0 by
      funext l; fin_cases l <;> simp [blockParities, p0, p1, Bool.zero_eq_false]]
    cases x 0 <;> simp <;> omega
  · rw [show blockParities 2 s = Pi.single 1 true by
      funext l; fin_cases l <;> simp [blockParities, p0, p1, Bool.zero_eq_false]]
    cases x (Pi.single 1 true) <;> simp <;> omega
  · rw [show blockParities 2 s = Pi.single 0 true by
      funext l; fin_cases l <;> simp [blockParities, p0, p1, Bool.zero_eq_false]]
    cases x (Pi.single 0 true) <;> simp <;> omega
  · rw [show blockParities 2 s = fun _ => true by
      funext l; fin_cases l <;> simp [blockParities, p0, p1]]
    cases x (fun _ => true) <;> simp <;> omega

end TopSum

/-! ### The explicit circuit -/

section Circuit

variable (m : ℕ)

/-- The bottom gate with index `idx`: integer weights `andreevFormWeight` on all inputs and an
integer threshold. -/
noncomputable abbrev andreevTwoBlocksBottomOp (idx : AndreevTwoBlocksIndex m) : Op :=
  ⟨2 ^ 2 + 2 * m,
    fun i => (andreevFormWeight 2 m (andreevTwoBlocksTable idx) (andreevTwoBlocksBlock idx) i : ℝ),
    (andreevTwoBlocksThreshold idx : ℝ)⟩

/-- **The depth-two circuit for two address blocks** (draft remark "Two address blocks", part
(b)): the bottom gates `AndreevTwoBlocksIndex m` and a top gate reading them and the inputs, with
threshold `13`. -/
noncomputable def andreevTwoBlocksCircuit : Circuit signature (2 ^ 2 + 2 * m) 1 :=
  depthTwoInputs (fun j => andreevTwoBlocksBottomOp m ((Fintype.equivFin _).symm j)) (fun _ => id)
    (fun j => (andreevTwoBlocksTopWeight ((Fintype.equivFin _).symm j) : ℝ))
    (fun i => (andreevFormWeight 2 m andreevTwoBlocksTopTable (fun _ => 10) i : ℝ)) 13

variable {m}

/-- The circuit compares `13` with the top sum on the table bits and block counts. -/
theorem eval_andreevTwoBlocksCircuit (w : BitString (2 ^ 2 + 2 * m)) (o : Fin 1) :
    (andreevTwoBlocksCircuit m).eval interpretation w o =
      decide (13 ≤ andreevTwoBlocksTopSum m (andreevTable 2 m w) (andreevBlockCount 2 m w)) := by
  rw [andreevTwoBlocksCircuit, eval_depthTwoInputs]
  simp only [interpretation_andreevFormWeight]
  have h := sum_andreevFormWeight_mul andreevTwoBlocksTopTable (fun _ => 10) w
  have h' := congrArg (fun z : ℤ => (z : ℝ)) h
  refine decide_eq_decide.mpr ?_
  rw [← @Int.cast_le ℝ, andreevTwoBlocksTopSum,
    ← (Fintype.equivFin (AndreevTwoBlocksIndex m)).symm.sum_comp]
  push_cast at h' ⊢
  rw [← h']

/-- **`andreevTwoBlocksCircuit m` computes Andreev's function** with two address blocks on every
input. -/
theorem computes_andreevTwoBlocksCircuit (m : ℕ) :
    (andreevTwoBlocksCircuit m).Computes interpretation (single (andreev 2 m)) := by
  intro w
  funext o
  rw [eval_andreevTwoBlocksCircuit, single_apply, andreev_eq_andreevTable, Bool.eq_iff_iff,
    decide_eq_true_iff]
  exact thirteen_le_andreevTwoBlocksTopSum_iff _ _ (andreevBlockCount_le w)

/-- The circuit has depth at most `2`. -/
theorem depth_andreevTwoBlocksCircuit_le (m : ℕ) : (andreevTwoBlocksCircuit m).depth ≤ 2 :=
  depth_depthTwoInputs_le ..

/-- **Exact gate count**: `4 ⌈m / 2⌉ + m` bottom gates. -/
theorem card_andreevTwoBlocksIndex (m : ℕ) :
    Fintype.card (AndreevTwoBlocksIndex m) = 4 * ((m + 1) / 2) + m := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring

/-- **Size of the circuit**: `4 ⌈m / 2⌉ + m` bottom gates and one top gate. -/
theorem size_andreevTwoBlocksCircuit (m : ℕ) :
    (andreevTwoBlocksCircuit m).size = 4 * ((m + 1) / 2) + m + 1 := by
  rw [andreevTwoBlocksCircuit, size_depthTwoInputs, card_andreevTwoBlocksIndex]

end Circuit

/-! ### Weights -/

section Weights

variable {m : ℕ}

/-- Every block coefficient of a bottom gate is `0` or `1`. -/
theorem andreevTwoBlocksBlock_eq_zero_or_one (idx : AndreevTwoBlocksIndex m) (l : Fin 2) :
    andreevTwoBlocksBlock idx l = 0 ∨ andreevTwoBlocksBlock idx l = 1 := by
  rcases idx with ⟨i, _, _⟩ | _ <;> simp only [andreevTwoBlocksBlock] <;> (try split_ifs) <;> simp

/-- **Block-symmetric bottom gates**: a bottom gate gives every bit of block `l` the same weight
`andreevTwoBlocksBlock idx l ∈ {0, 1}`, so it sees the block only through its count. -/
theorem weight_andreevTwoBlocksBottomOp_blockVar (idx : AndreevTwoBlocksIndex m) (l : Fin 2)
    (t : Fin m) :
    (andreevTwoBlocksBottomOp m idx).weight (andreevBlockVar 2 m l t) =
      andreevTwoBlocksBlock idx l := by
  simp only [andreevFormWeight_blockVar]

/-- **Every bottom gate is sign-coherent** for Andreev's blocks. -/
theorem isSignCoherent_andreevTwoBlocksBottomOp (idx : AndreevTwoBlocksIndex m) :
    IsSignCoherent (andreevBlockVar 2 m) (argWeight (andreevTwoBlocksBottomOp m idx) id) := by
  rw [argWeight_id]
  exact isSignCoherent_andreevFormWeight _ _ (andreevTwoBlocksBlock_eq_zero_or_one idx)

end Weights

end Cslib.Circuits.Boolean.WeightedThreshold

end
