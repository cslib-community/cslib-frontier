/-
Copyright (c) 2026 Alexej Hörner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexej Hörner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.AffineForm
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.BooleanAnalysis.CoordinateOperators
import CslibFrontier.Foundations.BooleanAnalysis.FourierDegree
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hypercube edge slicing needs `n / (20 ⌊log₃ n⌋ + 8)` hyperplanes

If `m` affine forms `L_j(x) = b_j + ∑ₖ a_{jk} xₖ` on the cube `{±1}^n` slice every edge strictly
(for every vertex `x` and coordinate `i`, some `L_j` has `L_j(x) · L_j(x^i) < 0`), then
`n ≤ (20 ⌊log₃ n⌋ + 8) · m`. This is inequality (2) of Theorem 1.1 of [WangZhang2026]
(arXiv:2612.20555v1, §1.1, p. 2), which §2.4 of the source derives from its inequality (1) at
`a = 3`, `k = ⌊log₃ n⌋` for `n ≥ 3`. Only inequality (2) is formalized here; inequality (1) for
general parameters is not stated.

More generally, any `m` forms leave some vertex on at most `49 m ⌈log₂ (64 m)⌉` sliced edges, in
every dimension. This is Theorem 1.1(a) of [AnthropicCryptoNotes2026HypercubeSlicing], whose
introduction remarks that the proof of [WangZhang2026] gives this order with small changes; it is
proved here that way.

The proof follows §2 of [WangZhang2026]. The commutator inequality (Lemma 2.1) is proved by finite
sums over the cube, splitting a function into its average `coordExpect` and its `derivative` in
one coordinate, instead of by Fourier analysis. Lemma 2.2 assigns every sliced edge to the row
that minimises `|L_j(x) L_j(x^i)| / a_{ji}²`, and Lemma 2.3 averages over states
`s ∈ {0, …, k}^m` with geometric weights. Expectations of the source are replaced by unnormalised
sums over the cube. Forms that vanish on a vertex are first moved off the cube by a small shift of
their offsets, which keeps every sliced edge sliced. For `n = 0` the bound is trivial
(`Nat.log 3 0 = 0`).

For the vertex bound the same quantities are restricted to the sliced edges. On the sliced edges
in direction `i` the mass of `F_s` exceeds its overlap by at most twice the energy, so
`∑_{i,j} f_{ji}(s)` is at least the `F_s²`-weighted number of sliced edges minus `2 |s|`. The
states are averaged at `k = ⌊log₃ 4m⌋` over those with all exponents positive, which carry at
least half of the weight and need no boundary term in Lemma 2.3. This gives
`(40 ⌊log₃ 4m⌋ + 12) m`, which is at most `49 m ⌈log₂ (64 m)⌉`.

## Main definitions

- `Sliced b a x i`: some form `affineForm (b j) (a j)` slices the edge `{x, x^i}` strictly.
- `Slices b a`: the forms slice every edge of the cube strictly.
- `slicedEdgesAt b a x`: the number of sliced edges at the vertex `x`.

## Main results

- `slicing_bound`: if `Slices b a` holds for `m` forms on `Fin n → Bool`, then
  `n ≤ (20 * Nat.log 3 n + 8) * m` ([WangZhang2026], Theorem 1.1, inequality (2)).
- `exists_slicedEdgesAt_le`: for any `m` forms some vertex `x` has
  `slicedEdgesAt b a x ≤ 49 * m * Nat.clog 2 (64 * m)`
  ([AnthropicCryptoNotes2026HypercubeSlicing], Theorem 1.1(a)).

## References

- [WangZhang2026]
- [AnthropicCryptoNotes2026HypercubeSlicing]
-/

public section

namespace Cslib.BitString.EdgeSlicing

open Finset Function

/-! ### Affine forms and edge slicing -/

/-- The edge `{x, x^i}` of the cube `Fin n → Bool` is **sliced** by the forms
`affineForm (b j) (a j)`, `j : Fin m`: some form takes values of opposite strict signs at `x` and
at `x` with bit `i` flipped. -/
@[expose] def Sliced {n m : ℕ} (b : Fin m → ℝ) (a : Fin m → Fin n → ℝ) (x : Fin n → Bool)
    (i : Fin n) : Prop :=
  ∃ j, affineForm (b j) (a j) x * affineForm (b j) (a j) (update x i (!x i)) < 0

/-- The forms `affineForm (b j) (a j)`, `j : Fin m`, **slice every edge** of the cube
`Fin n → Bool` strictly: every edge `{x, x^i}` is `Sliced`. -/
@[expose] def Slices {n m : ℕ} (b : Fin m → ℝ) (a : Fin m → Fin n → ℝ) : Prop :=
  ∀ (x : Fin n → Bool) (i : Fin n), Sliced b a x i

open Classical in
/-- The number of **sliced edges at the vertex** `x`: the coordinates `i` whose edge `{x, x^i}`
is `Sliced`. -/
@[expose] noncomputable def slicedEdgesAt {n m : ℕ} (b : Fin m → ℝ) (a : Fin m → Fin n → ℝ)
    (x : Fin n → Bool) : ℕ :=
  #{i | Sliced b a x i}

/-! ### Lemma 2.1: the commutator inequality, by finite sums -/

section Commutator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private theorem update_not_update_not (i : ι) (x : ι → Bool) :
    update (update x i (!x i)) i (!(update x i (!x i)) i) = x := by
  simp

omit [Fintype ι] in
/-- The derivative in coordinate `i`, written with the flip of bit `i`. -/
private theorem derivative_eq (i : ι) (F : (ι → Bool) → ℝ) (x : ι → Bool) :
    derivative i F x = signVal (x i) * (F x - F (update x i (!x i))) / 2 := by
  have hx := update_eq_self i x
  unfold derivative
  cases h : x i <;> rw [h] at hx <;> simp [hx]

omit [Fintype ι] in
/-- The average over coordinate `i`, written with the flip of bit `i`. -/
private theorem coordExpect_eq (i : ι) (F : (ι → Bool) → ℝ) (x : ι → Bool) :
    coordExpect i F x = (F x + F (update x i (!x i))) / 2 := by
  have hx := update_eq_self i x
  unfold coordExpect
  cases h : x i <;> rw [h] at hx <;> simp [hx, add_comm]

/-- Overlap `C_i = ∑ₓ F(x) F(x^i)`. -/
private noncomputable def overlap (i : ι) (F : (ι → Bool) → ℝ) : ℝ :=
  ∑ x, F x * F (update x i (!x i))

/-- Energy `E_i = ∑ₓ (Dᵢ F)(x)²`, the unnormalised influence of coordinate `i`. -/
private noncomputable def energy (i : ι) (F : (ι → Bool) → ℝ) : ℝ := ∑ x, derivative i F x ^ 2

/-- Mass `∑ₓ F(x)²`. -/
private noncomputable def mass (F : (ι → Bool) → ℝ) : ℝ := ∑ x, F x ^ 2

private theorem energy_eq (i : ι) (F : (ι → Bool) → ℝ) :
    energy i F = (1 / 4) * ∑ x, (F x - F (update x i (!x i))) ^ 2 := by
  rw [energy, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [derivative_eq]
  linear_combination ((F x - F (update x i (!x i))) ^ 2 / 4) * signVal_mul_self (x i)

private theorem energy_nonneg (i : ι) (F : (ι → Bool) → ℝ) : 0 ≤ energy i F :=
  sum_nonneg fun _ _ => sq_nonneg _

private theorem overlap_eq (i : ι) (F : (ι → Bool) → ℝ) :
    overlap i F = mass F - 2 * energy i F := by
  rw [energy_eq]
  unfold overlap mass
  have h1 : ∑ x, (F x - F (update x i (!x i))) ^ 2 =
      ∑ x, F x ^ 2 + ∑ x, F (update x i (!x i)) ^ 2 - 2 * ∑ x, F x * F (update x i (!x i)) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [h1, sum_update_not i (fun x => F x ^ 2)]
  ring

private theorem overlap_le_mass (i : ι) (F : (ι → Bool) → ℝ) : overlap i F ≤ mass F :=
  overlap_eq i F ▸ by linarith [energy_nonneg i F]

/-- On a set `S` of vertices closed under flipping bit `i`, the mass of `F` exceeds the overlap
across the edges in direction `i` by at most twice the energy. -/
private theorem sum_ite_sq_le (i : ι) (F : (ι → Bool) → ℝ) (S : (ι → Bool) → Prop)
    [DecidablePred S] (hS : ∀ x, S (update x i (!x i)) ↔ S x) :
    ∑ x, (if S x then F x ^ 2 else 0) ≤
      ∑ x, (if S x then F x * F (update x i (!x i)) else 0) + 2 * energy i F := by
  have hflip : ∑ x, (if S x then F (update x i (!x i)) ^ 2 else 0) =
      ∑ x, (if S x then F x ^ 2 else 0) := by
    have h := sum_update_not i fun x => if S x then F x ^ 2 else 0
    simp only [hS] at h
    exact h
  have hle : ∑ x, (if S x then (F x - F (update x i (!x i))) ^ 2 else 0) ≤ 4 * energy i F := by
    rw [energy_eq]
    refine (sum_le_sum fun x _ => ?_).trans_eq (by ring :
      ∑ x, (F x - F (update x i (!x i))) ^ 2 = 4 * (1 / 4 * ∑ x, (F x - F (update x i (!x i))) ^ 2))
    split_ifs
    · exact le_rfl
    · exact sq_nonneg _
  have hexp : ∑ x, (if S x then (F x - F (update x i (!x i))) ^ 2 else 0) =
      ∑ x, (if S x then F x ^ 2 else 0) + ∑ x, (if S x then F (update x i (!x i)) ^ 2 else 0) -
        2 * ∑ x, (if S x then F x * F (update x i (!x i)) else 0) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  linarith

/-- Identity (8) of [WangZhang2026]: `∑ₓ L(x) F(x) · xᵢ F(x^i) = aᵢ Cᵢ`. -/
private theorem sum_affineForm_mul (b : ℝ) (a : ι → ℝ) (F : (ι → Bool) → ℝ) (i : ι) :
    ∑ x, affineForm b a x * F x * (signVal (x i) * F (update x i (!x i))) = a i * overlap i F := by
  have h1 := (sum_update_not i fun x =>
    affineForm b a x * F x * (signVal (x i) * F (update x i (!x i)))).symm
  have h2 : 2 * ∑ x, affineForm b a x * F x * (signVal (x i) * F (update x i (!x i))) =
      2 * (a i * overlap i F) := by
    rw [two_mul]
    nth_rewrite 2 [h1]
    unfold overlap
    rw [← sum_add_distrib, mul_sum, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [update_not_update_not, affineForm_update_not, update_self, signVal_not]
    linear_combination (2 * a i * F x * F (update x i (!x i))) * signVal_mul_self (x i)
  linarith

/-- Off-diagonal vanishing: `∑ₓ xᵢ xⱼ F(x) F(x^j) = 0` for `i ≠ j`. -/
private theorem sum_sign_sign_update_not {i j : ι} (hij : i ≠ j) (F : (ι → Bool) → ℝ) :
    ∑ x, signVal (x i) * signVal (x j) * (F x * F (update x j (!x j))) = 0 := by
  have hneg : ∑ x, signVal (x i) * signVal (x j) * (F x * F (update x j (!x j))) =
      -(∑ x, signVal (x i) * signVal (x j) * (F x * F (update x j (!x j)))) := by
    conv_lhs => rw [← sum_update_not j]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [update_not_update_not, update_of_ne hij, update_self, signVal_not]
    ring
  linarith

/-- The pair identity behind `[A, A*] = ∑ uᵢ² Rᵢ` in the proof of Lemma 2.1. -/
private theorem sum_pair (i j : ι) (F : (ι → Bool) → ℝ) :
    ∑ x, (signVal (x i) * coordExpect i F x * (signVal (x j) * coordExpect j F x) -
        derivative i F x * derivative j F x)
      = if i = j then overlap i F else 0 := by
  split_ifs with h
  · subst h
    refine sum_congr rfl fun x _ => ?_
    rw [coordExpect_eq, derivative_eq]
    linear_combination ((F x + F (update x i (!x i))) ^ 2 / 4 -
      (F x - F (update x i (!x i))) ^ 2 / 4) * signVal_mul_self (x i)
  · have e : ∀ x, signVal (x i) * coordExpect i F x * (signVal (x j) * coordExpect j F x)
        - derivative i F x * derivative j F x
        = (1 / 2) * (signVal (x i) * signVal (x j) * (F x * F (update x j (!x j))))
          + (1 / 2) * (signVal (x j) * signVal (x i) * (F x * F (update x i (!x i)))) := fun x => by
      simp only [coordExpect_eq, derivative_eq]
      ring
    simp_rw [e]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_sign_sign_update_not h,
      sum_sign_sign_update_not (Ne.symm h)]
    ring

private theorem sum_sq_sum (J : Finset ι) (v : ι → (ι → Bool) → ℝ) :
    ∑ x, (∑ i ∈ J, v i x) ^ 2 = ∑ i ∈ J, ∑ j ∈ J, ∑ x, v i x * v j x := by
  simp_rw [sq, sum_mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

/-- **Lemma 2.1 of [WangZhang2026]** (§2.1, p. 3), unnormalised, with indicator weights on the
coordinates of `J`: `∑_{i∈J} aᵢ² Cᵢ² ≤ (∑ₓ L(x)² F(x)²) (4 ∑_{i∈J} Eᵢ + 2 ∑ₓ F(x)²)`. -/
private theorem commutator_ineq (b : ℝ) (a : ι → ℝ) (F : (ι → Bool) → ℝ) (J : Finset ι) :
    ∑ i ∈ J, a i ^ 2 * overlap i F ^ 2
      ≤ (∑ x, affineForm b a x ^ 2 * F x ^ 2) * (4 * ∑ i ∈ J, energy i F + 2 * mass F) := by
  set u : ι → ℝ := fun i => a i * overlap i F
  set Q := ∑ i ∈ J, a i ^ 2 * overlap i F ^ 2
  have hQu : Q = ∑ i ∈ J, u i ^ 2 := sum_congr rfl fun i _ => (mul_pow ..).symm
  set T := ∑ x, affineForm b a x ^ 2 * F x ^ 2
  set Etot := ∑ i ∈ J, energy i F
  have hT : 0 ≤ T := sum_nonneg fun _ _ => by positivity
  have hQ0 : 0 ≤ Q := sum_nonneg fun _ _ => by positivity
  set D : (ι → Bool) → ℝ := fun x => ∑ i ∈ J, u i * (signVal (x i) * F (update x i (!x i)))
  set A : (ι → Bool) → ℝ := fun x => ∑ i ∈ J, u i * derivative i F x
  set As : (ι → Bool) → ℝ := fun x => ∑ i ∈ J, u i * (signVal (x i) * coordExpect i F x)
  have h8 : ∑ x, affineForm b a x * F x * D x = Q := by
    simp only [D, mul_sum]
    rw [sum_comm, hQu]
    refine sum_congr rfl fun i _ => ?_
    rw [sq, show u i = a i * overlap i F from rfl, ← sum_affineForm_mul b a F i, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have hCS : Q ^ 2 ≤ T * ∑ x, D x ^ 2 :=
    h8 ▸ by simpa only [mul_pow, T] using
      sum_mul_sq_le_sq_mul_sq univ (fun x => affineForm b a x * F x) D
  have hA : ∑ x, A x ^ 2 ≤ Q * Etot :=
    (sum_le_sum fun x _ => sum_mul_sq_le_sq_mul_sq J u (fun i => derivative i F x)).trans_eq <| by
      rw [← mul_sum, sum_comm, hQu]
      rfl
  have hAs : ∑ x, As x ^ 2 = ∑ x, A x ^ 2 + ∑ i ∈ J, u i ^ 2 * overlap i F := by
    simp only [As, A, sum_sq_sum]
    rw [← sub_eq_iff_eq_add', ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hpair : ∀ j ∈ J,
        (∑ x, u i * (signVal (x i) * coordExpect i F x) *
          (u j * (signVal (x j) * coordExpect j F x))) -
          ∑ x, u i * derivative i F x * (u j * derivative j F x) =
        u i * u j * if i = j then overlap i F else 0 := fun j _ => by
      rw [← sum_pair i j F, ← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [← sum_sub_distrib, Finset.sum_congr rfl hpair]
    simp only [mul_ite, mul_zero, sum_ite_eq J i, hi, ↓reduceIte, sq]
  have hCZ : ∑ i ∈ J, u i ^ 2 * overlap i F ≤ Q * mass F :=
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (overlap_le_mass i F) (sq_nonneg _)).trans_eq
      (by rw [hQu, sum_mul])
  have hDsq : ∑ x, D x ^ 2 ≤ Q * (4 * Etot + 2 * mass F) := by
    have h2 : ∑ x, D x ^ 2 ≤ 2 * ∑ x, As x ^ 2 + 2 * ∑ x, A x ^ 2 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun x _ => ?_
      have hDx : D x = As x - A x := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [coordExpect_eq, derivative_eq]
        ring
      rw [hDx]
      nlinarith only [sq_nonneg (As x + A x)]
    nlinarith only [h2, hA, hAs, hCZ]
  rcases hQ0.eq_or_lt with h0 | hpos
  · rw [← h0]
    exact mul_nonneg hT
      (by linarith [sum_nonneg fun i (_ : i ∈ J) => energy_nonneg i F,
        show 0 ≤ mass F from sum_nonneg fun _ _ => sq_nonneg _])
  · nlinarith only [hpos, hCS.trans (mul_le_mul_of_nonneg_left hDsq hT)]

/-! ### Degree bound for the energies -/

/-- Energies sum to at most degree times mass (from `totalInfluence_le_mul_expect_sq_of_degree`). -/
private theorem sum_energy_le_of_mem_lowDegree (g : (ι → Bool) → ℝ) {d : ℕ}
    (hg : g ∈ lowDegree ℝ ι d) : ∑ i, energy i g ≤ d * mass g := by
  have h := totalInfluence_le_mul_expect_sq_of_degree g hg
  simp only [totalInfluence, influence, Finset.expect_eq_sum_div_card, ← Finset.sum_div] at h
  have hc : (0 : ℝ) < (#(univ : Finset (ι → Bool)) : ℝ) := mod_cast card_pos.mpr univ_nonempty
  rwa [div_le_iff₀ hc, mul_div_assoc', div_mul_cancel₀ _ hc.ne'] at h

private theorem energy_abs_le (i : ι) (g : (ι → Bool) → ℝ) :
    energy i (fun x => |g x|) ≤ energy i g := by
  rw [energy_eq, energy_eq]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => sq_le_sq.mpr ?_) (by norm_num)
  simpa using abs_abs_sub_abs_le_abs_sub (g x) (g (update x i (!x i)))

omit [DecidableEq ι] in
private theorem affineForm_mem_lowDegree (b : ℝ) (a : ι → ℝ) :
    affineForm b a ∈ lowDegree ℝ ι 1 := by
  have h : affineForm b a = (fun _ => b) + ∑ k, a k • chi ℝ {k} := funext fun x => by
    simp only [affineForm, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      chi_singleton]
  rw [h]
  exact Submodule.add_mem _ (const_mem_lowDegree 1 b) (sum_mem_lowDegree _ fun k _ =>
    Submodule.smul_mem _ _ (by simpa only [card_singleton] using chi_mem_lowDegree (F := ℝ) {k}))

end Commutator

/-! ### Lemma 2.3: geometric averaging over states -/

section Averaging

variable {m : ℕ}

/-- The box `{0, …, k}^m` of states. -/
private def stateBox (m k : ℕ) : Finset (Fin m → ℕ) := Fintype.piFinset fun _ => range (k + 1)

/-- Geometric weight `p(b) = 2 · 3^b / (3^(k+1) - 1)` of a level `b ≤ k`. -/
private noncomputable def levelWeight (k b : ℕ) : ℝ := 2 * 3 ^ b / (3 ^ (k + 1) - 1)

/-- Product weight `∏_j p(s_j)` of a state. -/
private noncomputable def stateWeight (k : ℕ) (s : Fin m → ℕ) : ℝ := ∏ j, levelWeight k (s j)

private theorem levelWeight_den_pos (k : ℕ) : (0 : ℝ) < 3 ^ (k + 1) - 1 :=
  sub_pos.mpr (one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero k))

private theorem stateWeight_nonneg (k : ℕ) (s : Fin m → ℕ) : 0 ≤ stateWeight k s :=
  prod_nonneg fun j _ => div_nonneg (by positivity) (levelWeight_den_pos k).le

private theorem sum_levelWeight (k : ℕ) : ∑ b ∈ range (k + 1), levelWeight k b = 1 := by
  unfold levelWeight
  rw [← Finset.sum_div, ← mul_sum, geom_sum_eq (by norm_num : (3 : ℝ) ≠ 1)]
  have := levelWeight_den_pos k
  field_simp
  ring

private theorem mem_stateBox {k : ℕ} {s : Fin m → ℕ} : s ∈ stateBox m k ↔ ∀ l, s l ≤ k := by
  simp [stateBox]

private theorem sum_stateWeight (k : ℕ) : ∑ s ∈ stateBox m k, stateWeight k s = 1 := by
  unfold stateBox stateWeight
  rw [sum_prod_piFinset]
  simp [sum_levelWeight]

private theorem sum_stateWeight_filter_eq_zero (k : ℕ) (j : Fin m) :
    ∑ s ∈ (stateBox m k).filter (fun s => s j = 0), stateWeight k s = levelWeight k 0 := by
  have hset : (stateBox m k).filter (fun s => s j = 0)
      = Fintype.piFinset (fun l => if l = j then ({0} : Finset ℕ) else range (k + 1)) := by
    ext s
    simp only [mem_filter, stateBox, Fintype.mem_piFinset, mem_range]
    refine ⟨fun ⟨h1, h2⟩ l => by split_ifs with h <;> simp [h, h1, h2],
      fun h => ⟨fun l => ?_, by simpa using h j⟩⟩
    have hl := h l
    split_ifs at hl
    · simp_all
    · exact mem_range.mp hl
  rw [hset]
  unfold stateWeight
  rw [← prod_univ_sum, prod_congr rfl fun l _ =>
    show ∑ b ∈ (if l = j then ({0} : Finset ℕ) else range (k + 1)), levelWeight k b =
        if l = j then levelWeight k 0 else 1 by split_ifs <;> simp [sum_levelWeight]]
  simp

/-- Raising coordinate `j` by one. -/
private def raise (s : Fin m → ℕ) (j : Fin m) : Fin m → ℕ := Function.update s j (s j + 1)

/-- The shift behind Lemma 2.3 of [WangZhang2026] (§2.3, p. 6) for base `a = 3`: for `φ ≥ 0`,
the weighted sum of `φ` over the states with `s_j > 0` is at most three times the weighted sum of
`φ(s + δ_j)` over the box. -/
private theorem sum_filter_pos_le (k : ℕ) (j : Fin m) (φ : (Fin m → ℕ) → ℝ) (h0 : ∀ s, 0 ≤ φ s) :
    ∑ s ∈ (stateBox m k).filter (fun s => 0 < s j), stateWeight k s * φ s ≤
      3 * ∑ s ∈ stateBox m k, stateWeight k s * φ (raise s j) := by
  classical
  have hdrop : ∑ s ∈ (stateBox m k).filter (fun s => s j < k), stateWeight k s * φ (raise s j)
      ≤ ∑ s ∈ stateBox m k, stateWeight k s * φ (raise s j) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun s _ _ => mul_nonneg (stateWeight_nonneg k s) (h0 _))
  have hbij : ∑ s ∈ (stateBox m k).filter (fun s => s j < k), stateWeight k s * φ (raise s j)
      = (∑ s ∈ (stateBox m k).filter (fun s => 0 < s j), stateWeight k s * φ s) / 3 := by
    rw [Finset.sum_div]
    refine sum_nbij' (fun s => raise s j) (fun s => Function.update s j (s j - 1))
      (fun s hs => by
        simp only [mem_filter, mem_stateBox, raise, Function.update_apply] at hs ⊢
        exact ⟨fun l => by split_ifs <;> [omega; exact hs.1 l], by simp⟩)
      (fun s hs => by
        simp only [mem_filter, mem_stateBox] at hs ⊢
        have := hs.1 j
        refine ⟨fun l => ?_, ?_⟩
        · simp only [Function.update_apply]
          split_ifs <;> [omega; exact hs.1 l]
        · rw [Function.update_self]
          omega)
      (fun s _ => by simp [raise])
      (fun s hs => by simp [raise, Nat.sub_add_cancel (mem_filter.mp hs).2])
      fun s _ => by
        rw [raise, stateWeight, stateWeight, ← mul_prod_erase univ _ (mem_univ j),
          ← mul_prod_erase univ _ (mem_univ j), Function.update_self,
          show (∏ l ∈ univ.erase j, levelWeight k (Function.update s j (s j + 1) l)) =
              ∏ l ∈ univ.erase j, levelWeight k (s l) from
            prod_congr rfl fun l hl => by rw [Function.update_of_ne (ne_of_mem_erase hl)]]
        unfold levelWeight
        ring
  linarith

/-- **Lemma 2.3 of [WangZhang2026]** (§2.3, p. 6) for base `a = 3` and one coordinate `j`: for
`0 ≤ φ ≤ 1`, `E_s φ(s + δ_j) ≥ (E_s φ(s) - p(0)) / 3`, with `E_s` the average over the box with
the product weights. -/
private theorem shift_ge (k : ℕ) (j : Fin m) (φ : (Fin m → ℕ) → ℝ) (h0 : ∀ s, 0 ≤ φ s)
    (h1 : ∀ s, φ s ≤ 1) :
    (∑ s ∈ stateBox m k, stateWeight k s * φ s - levelWeight k 0) / 3 ≤
      ∑ s ∈ stateBox m k, stateWeight k s * φ (raise s j) := by
  classical
  have hsplit := sum_filter_add_sum_filter_not (stateBox m k) (fun s => 0 < s j)
    (fun s => stateWeight k s * φ s)
  have hzero : (stateBox m k).filter (fun s => ¬ 0 < s j) =
      (stateBox m k).filter (fun s => s j = 0) := by
    ext s
    simp [Nat.pos_iff_ne_zero]
  have hface :
      ∑ s ∈ (stateBox m k).filter (fun s => s j = 0), stateWeight k s * φ s ≤ levelWeight k 0 :=
    (sum_le_sum fun s _ => mul_le_of_le_one_right (stateWeight_nonneg k s) (h1 s)).trans_eq
      (sum_stateWeight_filter_eq_zero k j)
  rw [hzero] at hsplit
  linarith [sum_filter_pos_le k j φ h0]

/-- Union bound: the states with some coordinate `0` have total weight at most `m · p(0)`. -/
private theorem sum_stateWeight_filter_not_pos (k : ℕ) :
    ∑ s ∈ (stateBox m k).filter (fun s => ¬ ∀ j, 0 < s j), stateWeight k s ≤
      m * levelWeight k 0 := by
  classical
  have hind : ∀ s : Fin m → ℕ, 0 ≤ ∑ j, if s j = 0 then stateWeight k s else 0 := fun s =>
    sum_nonneg fun j _ => by split_ifs <;> [exact stateWeight_nonneg k s; exact le_rfl]
  calc ∑ s ∈ (stateBox m k).filter (fun s => ¬ ∀ j, 0 < s j), stateWeight k s
      ≤ ∑ s ∈ stateBox m k, ∑ j, if s j = 0 then stateWeight k s else 0 := by
        rw [sum_filter]
        refine sum_le_sum fun s _ => ?_
        split_ifs with h
        · exact hind s
        · push Not at h
          obtain ⟨j, hj⟩ := h
          refine le_trans (le_of_eq ?_) (single_le_sum (f := fun j =>
            if s j = 0 then stateWeight k s else 0) (fun j _ => by
              split_ifs <;> [exact stateWeight_nonneg k s; exact le_rfl]) (mem_univ j))
          simp [Nat.le_zero.mp hj]
    _ = ∑ j : Fin m, ∑ s ∈ (stateBox m k).filter (fun s => s j = 0), stateWeight k s := by
        rw [sum_comm]
        exact sum_congr rfl fun j _ => (sum_filter _ _).symm
    _ = m * levelWeight k 0 := by simp [sum_stateWeight_filter_eq_zero]

end Averaging

/-! ### Lemma 2.2: comparison after raising one exponent -/

section Comparison

variable {n m : ℕ} (b : Fin m → ℝ) (a : Fin m → Fin n → ℝ)

/-- No form vanishes on a vertex of the cube. -/
private def NonVanishing : Prop := ∀ j x, affineForm (b j) (a j) x ≠ 0

private theorem cut_facts {j : Fin m} {x : Fin n → Bool} {i : Fin n}
    (h : affineForm (b j) (a j) x * affineForm (b j) (a j) (update x i (!x i)) < 0) :
    a j i ≠ 0 ∧
      |affineForm (b j) (a j) x * affineForm (b j) (a j) (update x i (!x i))| ≤ a j i ^ 2 := by
  set c := affineForm (b j) (a j) x - a j i * signVal (x i)
  have hprod : affineForm (b j) (a j) x * affineForm (b j) (a j) (update x i (!x i)) =
      c ^ 2 - a j i ^ 2 := by
    rw [affineForm_update_not]
    linear_combination (-(a j i) ^ 2) * signVal_mul_self (x i)
  rw [hprod] at h ⊢
  rw [abs_of_neg h]
  exact ⟨fun h0 => by nlinarith [sq_nonneg c, sq_eq_zero_iff.mpr h0], by nlinarith [sq_nonneg c]⟩

/-- The rows `j` whose form reads coordinate `i` (`a j i ≠ 0`). -/
private noncomputable def rowsReading (i : Fin n) : Finset (Fin m) :=
  univ.filter fun j => a j i ≠ 0

/-- The normalised product `|L_j(x) L_j(x^i)| / a_{ji}²` on the edge `{x, x^i}`. -/
private noncomputable def edgeRatio (j : Fin m) (i : Fin n) (x : Fin n → Bool) : ℝ :=
  |affineForm (b j) (a j) x * affineForm (b j) (a j) (update x i (!x i))| / a j i ^ 2

variable {b a}

/-- An edge is sliced from either end. -/
private theorem sliced_update_not (x : Fin n → Bool) (i : Fin n) :
    Sliced b a (update x i (!x i)) i ↔ Sliced b a x i := by
  unfold Sliced
  rw [update_not_update_not]
  exact exists_congr fun j => by rw [mul_comm]

private theorem rowsReading_nonempty {x : Fin n → Bool} {i : Fin n} (h : Sliced b a x i) :
    (rowsReading a i).Nonempty := by
  obtain ⟨j, hj⟩ := h
  exact ⟨j, by simp [rowsReading, (cut_facts b a hj).1]⟩

private theorem abs_mul_eq_edgeRatio {i : Fin n} {j : Fin m} (hj : j ∈ rowsReading a i)
    (x : Fin n → Bool) :
    |affineForm (b j) (a j) x * affineForm (b j) (a j) (update x i (!x i))| =
      a j i ^ 2 * edgeRatio b a j i x := by
  rw [edgeRatio, mul_div_cancel₀ _ (pow_ne_zero 2 (mem_filter.mp hj).2)]

/-! ### States -/

variable (b a) in
/-- The function `F_s = ∏_j |L_j|^{s_j}` of a state `s`. -/
private noncomputable def statePower (s : Fin m → ℕ) (x : Fin n → Bool) : ℝ :=
  ∏ j, |affineForm (b j) (a j) x| ^ s j

private theorem statePower_nonneg (s : Fin m → ℕ) (x : Fin n → Bool) : 0 ≤ statePower b a s x :=
  prod_nonneg fun _ _ => by positivity

private theorem mass_statePower_pos (hN : NonVanishing b a) (s : Fin m → ℕ) :
    0 < mass (statePower b a s) :=
  sum_pos (fun x _ => pow_pos (prod_pos fun j _ =>
    pow_pos (abs_pos.mpr (hN j x)) _) 2) univ_nonempty

private theorem statePower_raise (s : Fin m → ℕ) (j : Fin m) (x : Fin n → Bool) :
    statePower b a (raise s j) x = statePower b a s x * |affineForm (b j) (a j) x| := by
  unfold statePower raise
  rw [← mul_prod_erase univ _ (mem_univ j), ← mul_prod_erase univ _ (mem_univ j),
    Function.update_self, pow_succ,
    prod_congr rfl fun l hl => by rw [Function.update_of_ne (ne_of_mem_erase hl)]]
  ring

private theorem mass_statePower_raise (s : Fin m → ℕ) (j : Fin m) :
    mass (statePower b a (raise s j)) =
      ∑ x, affineForm (b j) (a j) x ^ 2 * statePower b a s x ^ 2 :=
  sum_congr rfl fun x _ => by
    rw [statePower_raise, mul_pow, sq_abs]
    ring

private theorem sum_energy_statePower_le (s : Fin m → ℕ) :
    ∑ i, energy i (statePower b a s) ≤ (∑ j, s j : ℕ) * mass (statePower b a s) := by
  set P : (Fin n → Bool) → ℝ := ∏ j, (affineForm (b j) (a j)) ^ s j
  have hF : statePower b a s = fun x => |P x| := funext fun x => by
    simp only [statePower, P, Finset.prod_apply, Pi.pow_apply, abs_prod, abs_pow]
  have hP : P ∈ lowDegree ℝ (Fin n) (∑ j, s j) := by
    refine prod_mem_lowDegree_sum univ (d := s) fun j _ => ?_
    simpa only [mul_one] using pow_mem_lowDegree (affineForm_mem_lowDegree (b j) (a j)) (s j)
  have h := sum_energy_le_of_mem_lowDegree P hP
  rw [hF, show mass (fun x => |P x|) = mass P by simp [mass]]
  exact (sum_le_sum fun i _ => energy_abs_le i P).trans h

open Classical in
/-- The mass of `F_s` weighted by the number of sliced edges at each vertex exceeds the overlap
of `F_s` across the sliced edges by at most `2 |s|` times the mass. -/
private theorem sum_sliced_overlap_ge (s : Fin m → ℕ) :
    ∑ x, statePower b a s x ^ 2 * (slicedEdgesAt b a x : ℝ) -
        2 * ((∑ j, s j : ℕ) : ℝ) * mass (statePower b a s) ≤
      ∑ i, ∑ x, if Sliced b a x i then
        statePower b a s x * statePower b a s (update x i (!x i)) else 0 := by
  have hcount : ∑ x, statePower b a s x ^ 2 * (slicedEdgesAt b a x : ℝ) =
      ∑ i, ∑ x, if Sliced b a x i then statePower b a s x ^ 2 else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    unfold slicedEdgesAt
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have h := sum_le_sum fun i (_ : i ∈ univ) =>
    sum_ite_sq_le i (statePower b a s) (Sliced b a · i) fun x => sliced_update_not x i
  rw [sum_add_distrib, ← mul_sum] at h
  linarith [sum_energy_statePower_le (b := b) (a := a) s]

variable [NeZero m]

variable (b a) in
/-- The row that the edge `{x, x^i}` is assigned to: one minimising `edgeRatio` among the rows
reading `i` (row `0` when no row reads `i`, in which case no edge in direction `i` is sliced). -/
private noncomputable def assignedRow (i : Fin n) (x : Fin n → Bool) : Fin m :=
  if h : (rowsReading a i).Nonempty then
    Classical.choose (exists_min_image (rowsReading a i) (fun j => edgeRatio b a j i x) h)
  else 0

private theorem assignedRow_spec {i : Fin n} {x : Fin n → Bool} (h : Sliced b a x i) :
    assignedRow b a i x ∈ rowsReading a i ∧
      ∀ j ∈ rowsReading a i, edgeRatio b a (assignedRow b a i x) i x ≤ edgeRatio b a j i x := by
  rw [assignedRow, dite_eq_left (rowsReading_nonempty h)]
  exact Classical.choose_spec (exists_min_image (rowsReading a i) _ (rowsReading_nonempty h))

private theorem edgeRatio_assignedRow_le_one {i : Fin n} {x : Fin n → Bool}
    (h : Sliced b a x i) : edgeRatio b a (assignedRow b a i x) i x ≤ 1 := by
  obtain ⟨j, hj⟩ := h
  obtain ⟨ha, hle⟩ := cut_facts b a hj
  exact ((assignedRow_spec ⟨j, hj⟩).2 j (by simp [rowsReading, ha])).trans
    ((div_le_one (by positivity)).mpr hle)

/-! ### Assignment of edges and the quantity `U_i(s)` -/

open Classical in
variable (b a) in
/-- `f_{ji}(s)`: normalised overlap carried by the sliced edges in direction `i` assigned to
row `j`. -/
private noncomputable def assignedOverlap (j : Fin m) (i : Fin n) (s : Fin m → ℕ) : ℝ :=
  (∑ x, if Sliced b a x i ∧ assignedRow b a i x = j then
      statePower b a s x * statePower b a s (update x i (!x i)) else 0) / mass (statePower b a s)

open Classical in
variable (b a) in
/-- The quantity `U_i(s)` of the source, written edge by edge over the sliced edges. -/
private noncomputable def raisedOverlap (i : Fin n) (s : Fin m → ℕ) : ℝ :=
  ∑ x, if Sliced b a x i then
    statePower b a s x * statePower b a s (update x i (!x i)) *
      |affineForm (b (assignedRow b a i x)) (a (assignedRow b a i x)) x *
        affineForm (b (assignedRow b a i x)) (a (assignedRow b a i x)) (update x i (!x i))| /
      mass (statePower b a (raise s (assignedRow b a i x))) else 0

open Classical in
private theorem sum_assignedOverlap (i : Fin n) (s : Fin m → ℕ) :
    ∑ j, assignedOverlap b a j i s =
      (∑ x, if Sliced b a x i then
        statePower b a s x * statePower b a s (update x i (!x i)) else 0) /
        mass (statePower b a s) := by
  unfold assignedOverlap
  rw [← Finset.sum_div, sum_comm]
  refine congrArg (· / _) (sum_congr rfl fun x _ => ?_)
  by_cases h : Sliced b a x i <;> simp [h]

private theorem sum_assignedOverlap_raise (i : Fin n) (s : Fin m → ℕ) :
    ∑ j, assignedOverlap b a j i (raise s j) = raisedOverlap b a i s := by
  unfold assignedOverlap raisedOverlap
  simp_rw [Finset.sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : Sliced b a x i
  · simp only [h, true_and, ite_true]
    rw [Finset.sum_eq_single (assignedRow b a i x)]
    · simp only [ite_true, statePower_raise, abs_mul]
      ring
    · exact fun _ _ hj => by simp [Ne.symm hj]
    · simp
  · simp [h]

private theorem assignedOverlap_nonneg (hN : NonVanishing b a) (j : Fin m) (i : Fin n)
    (s : Fin m → ℕ) : 0 ≤ assignedOverlap b a j i s :=
  div_nonneg (sum_nonneg fun x _ => by
    split_ifs <;> [exact mul_nonneg (statePower_nonneg s x) (statePower_nonneg s _); exact le_rfl])
    (mass_statePower_pos hN s).le

private theorem assignedOverlap_le_one (hN : NonVanishing b a) (j : Fin m) (i : Fin n)
    (s : Fin m → ℕ) : assignedOverlap b a j i s ≤ 1 := by
  rw [assignedOverlap, div_le_one (mass_statePower_pos hN s)]
  refine (sum_le_sum fun x _ => ?_).trans (overlap_le_mass i (statePower b a s))
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (statePower_nonneg s x) (statePower_nonneg s _)

/-! ### Lemma 2.2 -/

variable (b a) in
/-- A row `j₀` reading `i` that maximises `a_{ji}² / ∑ F_{s+δ_j}²` (minimises `μ_j`); row `0`
when no row reads `i`. -/
private noncomputable def bestRow (i : Fin n) (s : Fin m → ℕ) : Fin m :=
  if h : (rowsReading a i).Nonempty then
    Classical.choose (exists_max_image (rowsReading a i)
      (fun j => a j i ^ 2 / mass (statePower b a (raise s j))) h)
  else 0

private theorem bestRow_spec {i : Fin n} (h : (rowsReading a i).Nonempty) (s : Fin m → ℕ) :
    bestRow b a i s ∈ rowsReading a i ∧ ∀ j ∈ rowsReading a i,
      a j i ^ 2 / mass (statePower b a (raise s j)) ≤
        a (bestRow b a i s) i ^ 2 / mass (statePower b a (raise s (bestRow b a i s))) := by
  rw [bestRow, dite_eq_left h]
  exact Classical.choose_spec (exists_max_image (rowsReading a i) _ h)

private theorem raisedOverlap_term_eq {i : Fin n} {x : Fin n → Bool} (h : Sliced b a x i)
    (s : Fin m → ℕ) :
    statePower b a s x * statePower b a s (update x i (!x i)) *
        |affineForm (b (assignedRow b a i x)) (a (assignedRow b a i x)) x *
          affineForm (b (assignedRow b a i x)) (a (assignedRow b a i x)) (update x i (!x i))| /
        mass (statePower b a (raise s (assignedRow b a i x))) =
      statePower b a s x * statePower b a s (update x i (!x i)) *
          edgeRatio b a (assignedRow b a i x) i x *
        (a (assignedRow b a i x) i ^ 2 /
          mass (statePower b a (raise s (assignedRow b a i x)))) := by
  rw [abs_mul_eq_edgeRatio (assignedRow_spec h).1]
  ring

private theorem raisedOverlap_le_one (hN : NonVanishing b a) {i : Fin n}
    (hD : (rowsReading a i).Nonempty) (s : Fin m → ℕ) : raisedOverlap b a i s ≤ 1 := by
  set j0 := bestRow b a i s
  have hj0 : j0 ∈ rowsReading a i := (bestRow_spec hD s).1
  calc raisedOverlap b a i s
      ≤ ∑ x, statePower b a s x * statePower b a s (update x i (!x i)) * edgeRatio b a j0 i x *
          (a j0 i ^ 2 / mass (statePower b a (raise s j0))) := by
        refine sum_le_sum fun x _ => ?_
        have hF := mul_nonneg (statePower_nonneg (b := b) (a := a) s x)
          (statePower_nonneg (b := b) (a := a) s (update x i (!x i)))
        split_ifs with h
        · rw [raisedOverlap_term_eq h]
          exact mul_le_mul (mul_le_mul_of_nonneg_left ((assignedRow_spec h).2 j0 hj0) hF)
            ((bestRow_spec hD s).2 _ (assignedRow_spec h).1)
            (div_nonneg (sq_nonneg _) (mass_statePower_pos hN _).le)
            (mul_nonneg hF (div_nonneg (abs_nonneg _) (sq_nonneg _)))
        · exact mul_nonneg (mul_nonneg hF (div_nonneg (abs_nonneg _) (sq_nonneg _)))
            (div_nonneg (sq_nonneg _) (mass_statePower_pos hN _).le)
    _ = overlap i (statePower b a (raise s j0)) / mass (statePower b a (raise s j0)) := by
        rw [overlap, Finset.sum_div]
        refine sum_congr rfl fun x _ => ?_
        have hm := abs_mul_eq_edgeRatio (b := b) hj0 x
        rw [abs_mul] at hm
        rw [statePower_raise, statePower_raise]
        linear_combination (-(statePower b a s x * statePower b a s (update x i (!x i)) /
          mass (statePower b a (raise s j0)))) * hm
    _ ≤ 1 := (div_le_one (mass_statePower_pos hN _)).mpr (overlap_le_mass _ _)

private theorem raisedOverlap_le_overlap (hN : NonVanishing b a) {i : Fin n}
    (hD : (rowsReading a i).Nonempty) (s : Fin m → ℕ) :
    raisedOverlap b a i s ≤ overlap i (statePower b a s) *
      (a (bestRow b a i s) i ^ 2 / mass (statePower b a (raise s (bestRow b a i s)))) := by
  rw [raisedOverlap, overlap, sum_mul]
  refine sum_le_sum fun x _ => ?_
  have hF := mul_nonneg (statePower_nonneg (b := b) (a := a) s x)
    (statePower_nonneg (b := b) (a := a) s (update x i (!x i)))
  have hq : 0 ≤ a (bestRow b a i s) i ^ 2 /
      mass (statePower b a (raise s (bestRow b a i s))) :=
    div_nonneg (sq_nonneg _) (mass_statePower_pos hN _).le
  split_ifs with h
  · rw [raisedOverlap_term_eq h]
    simpa only [mul_one] using mul_le_mul
      (mul_le_mul_of_nonneg_left (edgeRatio_assignedRow_le_one h) hF)
      ((bestRow_spec hD s).2 _ (assignedRow_spec h).1)
      (div_nonneg (sq_nonneg _) (mass_statePower_pos hN _).le) (by linarith)
  · exact mul_nonneg hF hq

/-- No edge in a direction that no row reads is sliced, so `U_i(s) = 0` there. -/
private theorem raisedOverlap_eq_zero {i : Fin n} (hD : ¬ (rowsReading a i).Nonempty)
    (s : Fin m → ℕ) : raisedOverlap b a i s = 0 :=
  sum_eq_zero fun x _ => by rw [ite_eq_right fun h => hD (rowsReading_nonempty h)]

/-- **Lemma 2.2 of [WangZhang2026]** (§2.2, p. 5), summed over all coordinates and restricted to
the sliced edges: `∑_i U_i(s) ≤ 6 |s| + 2 m` for forms that vanish on no vertex. -/
private theorem sum_raisedOverlap_le (hN : NonVanishing b a) (s : Fin m → ℕ) :
    ∑ i, raisedOverlap b a i s ≤ 6 * ((∑ j, s j : ℕ) : ℝ) + 2 * m := by
  set Z0 := mass (statePower b a s)
  have hZ0 : 0 < Z0 := mass_statePower_pos hN s
  set C : Fin n → ℝ := fun i => overlap i (statePower b a s)
  set E : Fin n → ℝ := fun i => energy i (statePower b a s)
  set J : Fin n → Fin m := fun i => bestRow b a i s
  set q : Fin n → ℝ := fun i => a (J i) i ^ 2 / mass (statePower b a (raise s (J i)))
  have h1 : ∀ i, raisedOverlap b a i s ≤ (1 - C i / Z0) + (C i / Z0) * (C i * q i) := fun i => by
    have hc0 : 0 ≤ C i / Z0 :=
      div_nonneg (sum_nonneg fun x _ =>
        mul_nonneg (statePower_nonneg s x) (statePower_nonneg s _)) hZ0.le
    have hc1 : C i / Z0 ≤ 1 := (div_le_one hZ0).mpr (overlap_le_mass i _)
    by_cases hD : (rowsReading a i).Nonempty
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hc1)
        (sub_nonneg.mpr (raisedOverlap_le_one hN hD s)),
        mul_nonneg hc0 (sub_nonneg.mpr (raisedOverlap_le_overlap hN hD s))]
    · have hq : 0 ≤ q i := div_nonneg (sq_nonneg _) (mass_statePower_pos hN _).le
      have hC : 0 ≤ C i := sum_nonneg fun x _ =>
        mul_nonneg (statePower_nonneg s x) (statePower_nonneg s _)
      rw [raisedOverlap_eq_zero hD]
      linarith [mul_nonneg hc0 (mul_nonneg hC hq)]
  have h2 : ∑ i, (1 - C i / Z0) = 2 * (∑ i, E i) / Z0 := by
    rw [mul_sum, Finset.sum_div]
    refine sum_congr rfl fun i _ => ?_
    have hov : C i = Z0 - 2 * E i := overlap_eq i _
    rw [hov]
    field_simp
    ring
  have h3 : ∑ i, (C i / Z0) * (C i * q i) ≤ (4 * ∑ i, E i + 2 * m * Z0) / Z0 := by
    rw [← sum_fiberwise univ J (fun i => (C i / Z0) * (C i * q i))]
    refine (sum_le_sum (g := fun j => (4 * ∑ i ∈ univ.filter (fun i => J i = j), E i + 2 * Z0) / Z0)
      fun j _ => ?_).trans_eq ?_
    · set T := univ.filter (fun i => J i = j)
      have hZj : 0 < mass (statePower b a (raise s j)) := mass_statePower_pos hN _
      have hcomm := commutator_ineq (b j) (a j) (statePower b a s) T
      rw [← mass_statePower_raise] at hcomm
      have hrewrite : ∑ i ∈ T, (C i / Z0) * (C i * q i)
          = (∑ i ∈ T, a j i ^ 2 * overlap i (statePower b a s) ^ 2) /
              (Z0 * mass (statePower b a (raise s j))) := by
        rw [Finset.sum_div]
        refine sum_congr rfl fun i hi => ?_
        simp only [q, C, (mem_filter.mp hi).2]
        field_simp
      rw [hrewrite, div_le_div_iff₀ (mul_pos hZ0 hZj) hZ0]
      exact (mul_le_mul_of_nonneg_right hcomm hZ0.le).trans_eq (by ring)
    · rw [← Finset.sum_div, sum_add_distrib, ← mul_sum, sum_fiberwise univ J E]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
  have hle := (sum_le_sum (s := univ) fun i _ => h1 i).trans_eq (sum_add_distrib ..)
  rw [h2] at hle
  have heq : 2 * (∑ i, E i) / Z0 + (4 * ∑ i, E i + 2 * m * Z0) / Z0 =
      6 * ((∑ i, E i) / Z0) + 2 * m := by
    field_simp
    ring
  linarith [hle, h3, heq, (div_le_iff₀ hZ0).mpr (sum_energy_statePower_le (b := b) (a := a) s)]

end Comparison

/-! ### Theorem 1.1, inequality (2) -/

section Main

variable {n m : ℕ} {b : Fin m → ℝ} {a : Fin m → Fin n → ℝ}

/-- Every state satisfies `c - 2 |s| ≤ ∑_{i,j} f_{ji}(s)` when every vertex has at least `c`
sliced edges. -/
private theorem sum_assignedOverlap_ge [NeZero m] (hN : NonVanishing b a) {c : ℝ}
    (hc : ∀ x, c ≤ slicedEdgesAt b a x) (s : Fin m → ℕ) :
    c - 2 * ((∑ j, s j : ℕ) : ℝ) ≤ ∑ i, ∑ j, assignedOverlap b a j i s := by
  classical
  have hZ := mass_statePower_pos hN s
  simp_rw [sum_assignedOverlap]
  rw [← Finset.sum_div, le_div_iff₀ hZ]
  have hmass : c * mass (statePower b a s) ≤
      ∑ x, statePower b a s x ^ 2 * (slicedEdgesAt b a x : ℝ) := by
    rw [mass, mul_sum]
    exact sum_le_sum fun x _ => by nlinarith [hc x, sq_nonneg (statePower b a s x)]
  convert (sub_le_sub_right hmass _).trans (sum_sliced_overlap_ge s) using 1
  ring

private theorem card_le_of_box {k : ℕ} {s : Fin m → ℕ} (hs : s ∈ stateBox m k) :
    ((∑ j, s j : ℕ) : ℝ) ≤ (k : ℝ) * m := by
  have h : ∑ j, s j ≤ m * k :=
    (sum_le_sum fun j _ => mem_stateBox.mp hs j).trans_eq (by simp)
  rw [mul_comm] at h
  exact_mod_cast h

/-- Moving the weighted sum over states outside the sums over coordinates and rows. -/
private theorem sum_sum_sum_stateWeight (k : ℕ) (f : Fin n → Fin m → (Fin m → ℕ) → ℝ) :
    ∑ i, ∑ j, ∑ s ∈ stateBox m k, stateWeight k s * f i j s =
      ∑ s ∈ stateBox m k, stateWeight k s * ∑ i, ∑ j, f i j s := by
  simp_rw [mul_sum]
  exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm

/-- Lemma 2.2 averaged over the box: `E_s ∑_{i,j} f_{ji}(s + δ_j) ≤ 6 k m + 2 m`. -/
private theorem sum_assignedOverlap_raise_le [NeZero m] (hN : NonVanishing b a) (k : ℕ) :
    ∑ i, ∑ j, ∑ s ∈ stateBox m k, stateWeight k s * assignedOverlap b a j i (raise s j) ≤
      6 * (k * m) + 2 * m := by
  rw [sum_sum_sum_stateWeight]
  refine (sum_le_sum fun s hs => mul_le_mul_of_nonneg_left ?_ (stateWeight_nonneg k s)).trans_eq
    (by rw [← sum_mul, sum_stateWeight, one_mul])
  simp_rw [sum_assignedOverlap_raise]
  linarith [sum_raisedOverlap_le hN s, card_le_of_box hs]

/-- Step of the proof of `slicing_bound`: the bound for forms that vanish on no vertex, by
Lemmas 2.1–2.3 of [WangZhang2026] as in §2.4 (p. 7) of the source. -/
private theorem slicing_bound_of_nonVanishing [NeZero m] (hS : Slices b a)
    (hN : NonVanishing b a) : (n : ℝ) ≤ (20 * (Nat.log 3 n : ℝ) + 8) * m := by
  classical
  set k := Nat.log 3 n
  set B := stateBox m k
  set p0 := levelWeight k 0
  have hR := sum_assignedOverlap_raise_le hN k
  have hn : ∀ x, (n : ℝ) ≤ slicedEdgesAt b a x := fun x => by
    rw [slicedEdgesAt, filter_true_of_mem fun i _ => hS x i, card_univ, Fintype.card_fin]
  have hL :
      (n : ℝ) - 2 * (k * m) ≤ ∑ i, ∑ j, ∑ s ∈ B, stateWeight k s * assignedOverlap b a j i s := by
    rw [sum_sum_sum_stateWeight]
    refine (by rw [← sum_mul, sum_stateWeight, one_mul] :
        (n : ℝ) - 2 * (k * m) = ∑ s ∈ B, stateWeight k s * ((n : ℝ) - 2 * (k * m))).trans_le <|
      sum_le_sum fun s hs => mul_le_mul_of_nonneg_left ?_ (stateWeight_nonneg k s)
    linarith [sum_assignedOverlap_ge hN hn s, card_le_of_box hs]
  have hsum : ∑ i, ∑ j, (∑ s ∈ B, stateWeight k s * assignedOverlap b a j i s - p0) / 3 =
      (∑ i, ∑ j, ∑ s ∈ B, stateWeight k s * assignedOverlap b a j i s - n * m * p0) / 3 := by
    simp only [sub_div, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.sum_div]
    ring
  have hp0 : (n : ℝ) * m * p0 ≤ 2 * m := by
    have hn' : (n : ℝ) ≤ 3 ^ (k + 1) - 1 := by
      have hlt : (n : ℝ) + 1 ≤ (3 : ℝ) ^ (k + 1) := by
        exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num : 1 < 3) n : n + 1 ≤ 3 ^ (k + 1))
      linarith
    have hdiv : (n : ℝ) / (3 ^ (k + 1) - 1) ≤ 1 := (div_le_one (levelWeight_den_pos k)).mpr hn'
    have hm : (0 : ℝ) ≤ 2 * m := by positivity
    simp only [p0, levelWeight, pow_zero, mul_one]
    nlinarith only [hdiv, hm,
      show (n : ℝ) * m * (2 / (3 ^ (k + 1) - 1)) = 2 * m * (n / (3 ^ (k + 1) - 1)) by ring]
  have htot := (sum_le_sum fun i _ => sum_le_sum fun j _ =>
    shift_ge k j (fun s => assignedOverlap b a j i s)
      (fun s => assignedOverlap_nonneg hN j i s)
      (fun s => assignedOverlap_le_one hN j i s)).trans hR
  rw [hsum] at htot
  linarith only [hL, htot, hp0, show (20 * (k : ℝ) + 8) * m = 20 * (k * m) + 8 * m by ring]

/-- Step of the proof of `exists_slicedEdgesAt_le`: for forms that vanish on no vertex, if every
vertex has at least `c` sliced edges then `c ≤ (40 ⌊log₃ 4m⌋ + 12) m`. The states are averaged
as in §2.4 of [WangZhang2026] at `k = ⌊log₃ 4m⌋`, but only over the states with all exponents
positive, which carry at least half of the weight; there Lemma 2.3 needs no boundary term. -/
private theorem le_of_forall_le_slicedEdgesAt [NeZero m] (hN : NonVanishing b a) {c : ℝ}
    (hc : ∀ x, c ≤ slicedEdgesAt b a x) : c ≤ (40 * (Nat.log 3 (4 * m) : ℝ) + 12) * m := by
  classical
  set k := Nat.log 3 (4 * m)
  set B := stateBox m k
  set P := B.filter fun s => ∀ j, 0 < s j
  set WP := ∑ s ∈ P, stateWeight k s
  have hWP1 : WP ≤ 1 := (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun s _ _ => stateWeight_nonneg k s).trans_eq (sum_stateWeight k)
  have hWP : 1 / 2 ≤ WP := by
    have hsplit := sum_filter_add_sum_filter_not B (fun s => ∀ j, 0 < s j) (stateWeight k)
    rw [sum_stateWeight] at hsplit
    have hnot := sum_stateWeight_filter_not_pos (m := m) k
    have hp0 : (m : ℝ) * levelWeight k 0 ≤ 1 / 2 := by
      have hlt : (4 * m : ℝ) + 1 ≤ (3 : ℝ) ^ (k + 1) := by
        exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num : 1 < 3) (4 * m) :
          4 * m + 1 ≤ 3 ^ (k + 1))
      have hden := levelWeight_den_pos k
      rw [levelWeight, pow_zero, mul_one, mul_div_assoc', div_le_iff₀ hden]
      linarith
    linarith
  -- the positive states: `∑_{i,j} f_{ji}(s) ≥ c - 2 k m`
  have hlow : (c - 2 * (k * m)) * WP ≤
      ∑ i, ∑ j, ∑ s ∈ P, stateWeight k s * assignedOverlap b a j i s := by
    rw [mul_comm, sum_mul]
    have hswap : ∑ i, ∑ j, ∑ s ∈ P, stateWeight k s * assignedOverlap b a j i s =
        ∑ s ∈ P, stateWeight k s * ∑ i, ∑ j, assignedOverlap b a j i s := by
      simp_rw [mul_sum]
      exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
    rw [hswap]
    refine sum_le_sum fun s hs => mul_le_mul_of_nonneg_left ?_ (stateWeight_nonneg k s)
    linarith [sum_assignedOverlap_ge hN hc s, card_le_of_box (mem_filter.mp hs).1]
  -- Lemma 2.3 without the boundary term
  have hup : ∑ i, ∑ j, ∑ s ∈ P, stateWeight k s * assignedOverlap b a j i s ≤
      3 * (6 * (k * m) + 2 * m) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_assignedOverlap_raise_le hN k)
      (by norm_num))
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun s _ _ =>
      mul_nonneg (stateWeight_nonneg k s) (assignedOverlap_nonneg hN j i s))
      (sum_filter_pos_le k j (fun s => assignedOverlap b a j i s)
        fun s => assignedOverlap_nonneg hN j i s)
    exact fun s hs => mem_filter.mpr ⟨(mem_filter.mp hs).1, (mem_filter.mp hs).2 j⟩
  have hkm : (0 : ℝ) ≤ k * m := by positivity
  rcases le_or_gt c 0 with h0 | h0
  · nlinarith only [h0, hkm, show (0 : ℝ) ≤ m by positivity]
  · nlinarith only [hlow, hup, hWP, hWP1, h0, hkm]

/-! ### Removing the non-vanishing assumption -/

/-- Shifting the offset of each `L_j` by `ε_j`, half the minimum over the cube of `|L_j(x)|` with
the value `1` taken at the zeros of `L_j` (so `ε_j = 1/2` when `L_j` vanishes everywhere), keeps
every sliced edge sliced and makes every form nonzero on the cube. -/
private theorem exists_nonVanishing (b : Fin m → ℝ) (a : Fin m → Fin n → ℝ) :
    ∃ b' : Fin m → ℝ, (∀ x i, Sliced b a x i → Sliced b' a x i) ∧ NonVanishing b' a := by
  classical
  set g : Fin m → (Fin n → Bool) → ℝ := fun j x =>
    if affineForm (b j) (a j) x = 0 then 1 else |affineForm (b j) (a j) x|
  set ε : Fin m → ℝ := fun j => univ.inf' univ_nonempty (g j) / 2
  have hεpos : ∀ j, 0 < ε j := fun j =>
    half_pos ((lt_inf'_iff univ_nonempty).mpr fun x _ => by
      dsimp only [g]
      split_ifs with h <;> [exact one_pos; exact abs_pos.mpr h])
  have hεlt : ∀ j x, affineForm (b j) (a j) x ≠ 0 → ε j < |affineForm (b j) (a j) x| :=
    fun j x hx => by
      have h1 : univ.inf' univ_nonempty (g j) ≤ g j x := inf'_le _ (mem_univ x)
      simp only [g, hx, ↓reduceIte] at h1
      have h3 := hεpos j
      dsimp only [ε] at h3 ⊢
      linarith
  have hadd : ∀ (j : Fin m) (x : Fin n → Bool),
      affineForm (b j + ε j) (a j) x = affineForm (b j) (a j) x + ε j := fun j x => by
    unfold affineForm
    ring
  refine ⟨fun j => b j + ε j, fun x i hx => ?_, fun j x => ?_⟩
  · obtain ⟨j, hj⟩ := hx
    refine ⟨j, ?_⟩
    rw [hadd, hadd]
    have hu := hεlt j x (left_ne_zero_of_mul hj.ne)
    have hv := hεlt j _ (right_ne_zero_of_mul hj.ne)
    have h0 := hεpos j
    rcases abs_cases (affineForm (b j) (a j) x) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases abs_cases (affineForm (b j) (a j) (update x i (!x i))) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      nlinarith only [hj, hu, hv, h0, h1, h2, h3, h4]
  · rw [hadd]
    intro h'
    by_cases h : affineForm (b j) (a j) x = 0
    · linarith [hεpos j]
    · rcases abs_cases (affineForm (b j) (a j) x) with ⟨_, _⟩ | ⟨_, _⟩ <;>
        linarith [hεlt j x h, hεpos j]

/-- **Hypercube edge slicing** ([WangZhang2026], arXiv:2612.20555v1, Theorem 1.1, inequality (2),
§1.1, p. 2): if `m` affine forms strictly slice every edge of the cube `Fin n → Bool`, then
`n ≤ (20 ⌊log₃ n⌋ + 8) · m`, in the division-free form. This is the source's inequality (2),
which §2.4 derives from inequality (1) at `a = 3`, `k = ⌊log₃ n⌋` for `n ≥ 3`; inequality (1)
itself is not stated. The source assumes `n ≥ 1`; for `n = 0` the statement is trivial. -/
theorem slicing_bound (hS : Slices b a) : n ≤ (20 * Nat.log 3 n + 8) * m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact (hS (fun _ => false) ⟨0, hn⟩).elim fun j _ => j.elim0
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨b', hS', hN'⟩ := exists_nonVanishing b a
  exact_mod_cast slicing_bound_of_nonVanishing (fun x i => hS' x i (hS x i)) hN'

/-- **A vertex on few sliced edges** ([AnthropicCryptoNotes2026HypercubeSlicing], note 000217 at
commit a9d52cd, §1, Theorem 1.1(a)): for any `m` affine forms on the cube `Fin n → Bool`, in any
dimension `n`, some vertex is incident to at most `49 m ⌈log₂ (64 m)⌉` edges that are sliced by
at least one of them; `Nat.clog 2 (64 * m)` is `⌈log₂ (64 m)⌉` (`Real.natCeil_logb_natCast`).
The source's hyperplanes `⟨w, x⟩ = c` on `{0, 1}ⁿ` are the forms `affineForm b a` with
`a = -w / 2` and `b = ∑ᵢ wᵢ / 2 - c`, so the two notions of a sliced edge agree. The source states
the theorem for `n ≥ 3` and `m ≥ 1`; neither hypothesis is needed. The proof is not the source's:
it runs the argument of [WangZhang2026] for `slicing_bound` on the sliced edges only, averaged
over the states with all exponents positive, and gives `(40 ⌊log₃ 4m⌋ + 12) m`. -/
theorem exists_slicedEdgesAt_le (b : Fin m → ℝ) (a : Fin m → Fin n → ℝ) :
    ∃ x, slicedEdgesAt b a x ≤ 49 * m * Nat.clog 2 (64 * m) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨fun _ => false, ?_⟩
    rw [slicedEdgesAt, filter_false_of_mem fun i _ h => by obtain ⟨j, _⟩ := h; exact j.elim0]
    simp
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨b', hS', hN'⟩ := exists_nonVanishing b a
  obtain ⟨x, -, hx⟩ := exists_min_image univ (slicedEdgesAt b' a) univ_nonempty
  refine ⟨x, ?_⟩
  have hle : slicedEdgesAt b a x ≤ slicedEdgesAt b' a x := by
    unfold slicedEdgesAt
    exact card_le_card fun i hi => mem_filter.mpr ⟨mem_univ i, hS' x i (mem_filter.mp hi).2⟩
  have hbound : slicedEdgesAt b' a x ≤ (40 * Nat.log 3 (4 * m) + 12) * m := by
    exact_mod_cast le_of_forall_le_slicedEdgesAt hN'
      (c := slicedEdgesAt b' a x) fun y => by exact_mod_cast hx y (mem_univ y)
  have hlog : Nat.log 3 (4 * m) ≤ Nat.clog 2 (64 * m) :=
    (Nat.log_anti_left (by norm_num) (by norm_num)).trans
      ((Nat.log_le_clog 2 _).trans (Nat.clog_mono_right 2 (by omega)))
  have hsix : 6 ≤ Nat.clog 2 (64 * m) := by
    rw [← Nat.clog_pow 2 6 (by norm_num)]
    exact Nat.clog_mono_right 2 (by omega)
  calc slicedEdgesAt b a x ≤ (40 * Nat.log 3 (4 * m) + 12) * m := hle.trans hbound
    _ ≤ 49 * m * Nat.clog 2 (64 * m) := by nlinarith

/-! ### Witnesses -/

/-- The form `x₀` slices the edge of the cube `Fin 1 → Bool`: each vertex has one sliced edge. -/
private example (x : Fin 1 → Bool) :
    slicedEdgesAt (fun _ : Fin 1 => (0 : ℝ)) (fun _ _ => 1) x = 1 := by
  classical
  have h : ∀ i, Sliced (fun _ : Fin 1 => (0 : ℝ)) (fun _ _ => 1) x i := fun i => by
    refine ⟨0, ?_⟩
    fin_cases i
    cases hx : x 0 <;> simp [affineForm, hx]
  rw [slicedEdgesAt, filter_true_of_mem fun i _ => h i, card_univ, Fintype.card_fin]

/-- Slicing is strict: the form `1 + x₀`, which vanishes at one end of the edge, slices nothing. -/
private example (x : Fin 1 → Bool) :
    slicedEdgesAt (fun _ : Fin 1 => (1 : ℝ)) (fun _ _ => 1) x = 0 := by
  classical
  rw [slicedEdgesAt, card_eq_zero, filter_eq_empty_iff]
  rintro i - ⟨j, hj⟩
  fin_cases i
  cases hx : x 0 <;> simp [affineForm, hx] at hj

/-- Two forms cannot slice every edge of the cube in dimension `700 > 49 · 2 · ⌈log₂ 128⌉`. -/
private example (b : Fin 2 → ℝ) (a : Fin 2 → Fin 700 → ℝ) : ¬ Slices b a := by
  classical
  intro hS
  obtain ⟨x, hx⟩ := exists_slicedEdgesAt_le b a
  have h7 : Nat.clog 2 (64 * 2) = 7 := by
    rw [show 64 * 2 = 2 ^ 7 by norm_num]
    exact Nat.clog_pow 2 7 (by norm_num)
  have h700 : slicedEdgesAt b a x = 700 := by
    rw [slicedEdgesAt, filter_true_of_mem fun i _ => hS x i, card_univ, Fintype.card_fin]
  rw [h700, h7] at hx
  omega

end Main

end Cslib.BitString.EdgeSlicing
