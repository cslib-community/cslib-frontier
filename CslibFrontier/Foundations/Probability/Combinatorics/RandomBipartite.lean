/-
Copyright (c) 2026 Josh Liebow-Feeser, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.Bipartite
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Random sparse boundary expanders

In the random bipartite graph every pair of a left and a right vertex is an edge independently
with probability `q` (`Cslib.Bipartite.randomBipartite`). Lemma 7.4 of the ECCC preprint TR26-316
[AlekseevGryaznovItsyksonPitassiRobereTzameret2026] says that with `2n` left vertices (pigeons),
`n` right vertices (holes), `Δ = ⌈24 ln (2n)⌉` and `q = Δ / n`, asymptotically almost surely the
graph is an `(s, Δ / 4)`-boundary expander for `s = ⌊n / (4Δ)⌋`, every pigeon has degree at most
`2Δ`, and every hole has degree at most `4Δ`.

Here the failure probability is at most `1 / n ^ 3` for every `n ≥ 10000`
(`Cslib.Bipartite.toOuterMeasure_not_isPigeonholeExpander_le`). It follows, as in the report's proof
(Appendix D), from a bound for every edge probability (`Cslib.Bipartite.toOuterMeasure_bad_le`):
with `m` left and `n` right vertices, `s q ≤ 1 / 4` and `x = m exp (-n q / 6)`, the graph fails to
be an `(s, n q / 4)`-boundary expander with left degrees at most `2 n q` and right degrees at most
`2 m q` with probability at most `∑_{j=1}^{s} x ^ j + m exp (-n q / 3) + n exp (-m q / 3)`.

* A set `S` of `j` left vertices with `j q ≤ 1 / 4` has a given right vertex as unique neighbour
  with probability `j q (1 - q) ^ (j - 1) ≥ 3 j q / 4`, independently for the right vertices. So
  the lower-tail Chernoff bound gives fewer than `n j q / 4` unique neighbours with probability at
  most `exp (-n j q / 6)` (`Cslib.Bipartite.toOuterMeasure_card_uniqueNeighbors_lt_le`).
* A left degree is a sum of `n` independent coins with mean `n q`, and a right degree one of `m`
  coins with mean `m q`; the upper-tail Chernoff bound with `δ = 1` bounds the probability that
  either exceeds twice its mean.
* The union bound over the at most `m ^ j` sets of `j` left vertices finishes the proof.

## Main definitions

* `Cslib.Bipartite.randomBipartite`: the random bipartite graph with edge probability `q`.
* `Cslib.Bipartite.pigeonholeDegree`, `Cslib.Bipartite.pigeonholeEdgeProb`: the parameters
  `Δ = ⌈24 ln (2n)⌉` and `q = Δ / n` of Lemma 7.4.

## Main results

* `Cslib.Bipartite.toOuterMeasure_not_isPigeonholeExpander_le`: Lemma 7.4.
* `Cslib.Bipartite.exists_isPigeonholeExpander`: such graphs exist for every `n ≥ 10000`.
* `Cslib.Bipartite.toOuterMeasure_bad_le`: the bound for every edge probability.
* `Cslib.Bipartite.toOuterMeasure_card_uniqueNeighbors_lt_le`,
  `Cslib.Bipartite.toOuterMeasure_two_mul_le_card_bipartiteAbove_le`,
  `Cslib.Bipartite.toOuterMeasure_two_mul_le_card_bipartiteBelow_le`: the three tail bounds.

## Implementation notes

An outcome `g : κ → ι → Bool` of `Cslib.Bipartite.randomBipartite ι κ q` records, for every right
vertex `j`, its neighbourhood `g j` among the left vertices; the graph is
`fun i j => g j i = true`. Recording the graph column by column makes the unique-neighbour events
of the right vertices independent coordinates of a product distribution.

The report states the degree bounds with `Δ`; here `n q = Δ` and `2 n q = 4Δ` for `2n` pigeons and
`n` holes. The report bounds the number of `j`-sets by `(2en / j) ^ j`; here `m ^ j` suffices.

## References

* [Y. Alekseev, S. Gryaznov, D. Itsykson, T. Pitassi, R. Robere, I. Tzameret, *Hard instances for
  strong semantic proof systems: CNFs for depth-four PC and deep instances for
  AC⁰[2]-Frege*][AlekseevGryaznovItsyksonPitassiRobereTzameret2026], Lemma 7.4 and Appendix D
-/

public section

namespace Cslib.Bipartite

open Finset Cslib.Probability
open scoped unitInterval

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### The random bipartite graph -/

/-- The **random bipartite graph** on left vertices `ι` and right vertices `κ` in which every pair
is an edge independently with probability `q`. An outcome `g` records the neighbourhood `g j` of
every right vertex `j`, so the graph is `fun i j => g j i = true`. -/
noncomputable def randomBipartite (ι κ : Type*) [Fintype ι] [Fintype κ] (q : I) :
    _root_.PMF (κ → ι → Bool) :=
  PMF.pi fun _ => PMF.pi fun _ => PMF.coin q

section Coins

variable [DecidableEq ι]

/-- The expectation of a product of functions of the coordinates under independent coins. -/
private theorem sum_pi_coin_mul_prod (q : I) (f : ι → Bool → ℝ) :
    ∑ x : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) x).toReal * ∏ i, f i (x i) =
      ∏ i, ((1 - (q : ℝ)) * f i false + q * f i true) := by
  simp only [PMF.pi_apply, ENNReal.toReal_prod, ← prod_mul_distrib]
  rw [← Fintype.prod_sum fun i b => (PMF.coin q b).toReal * f i b]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool, PMF.coin_apply_toReal, PMF.coin_apply_toReal]
  simp only [↓reduceIte, Bool.false_eq_true]
  ring

/-- The mean of one coordinate of independent coins. -/
private theorem sum_pi_coin_mul_eval (q : I) (i : ι) :
    ∑ x : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
      (if x i = true then 1 else 0) = q := by
  rw [PMF.sum_pi_mul_eval (fun _ : ι => PMF.coin q) i fun b => if b = true then (1 : ℝ) else 0,
    Fintype.sum_bool, PMF.coin_apply_toReal, PMF.coin_apply_toReal]
  simp

/-- The indicator of the coordinate `i` being the only head in `S`, as a product over the
coordinates. -/
private def onlyHead (S : Finset ι) (i : ι) (k : ι) (b : Bool) : ℝ :=
  (if k = i then (if b = true then 1 else 0) else 1) *
    (if k ∈ S.erase i then (if b = false then 1 else 0) else 1)

private theorem prod_onlyHead (S : Finset ι) (i : ι) (x : ι → Bool) :
    ∏ k, onlyHead S i k (x k) =
      if x i = true ∧ ∀ k ∈ S.erase i, x k = false then 1 else 0 := by
  simp only [onlyHead, prod_mul_distrib, prod_ite_eq', mem_univ, ↓reduceIte, prod_ite_mem,
    univ_inter, prod_boole]
  rw [ite_zero_mul_ite_zero, one_mul]
  split_ifs <;> rfl

private theorem sum_onlyHead_le (S : Finset ι) (x : ι → Bool) :
    ∑ i ∈ S, (if x i = true ∧ ∀ k ∈ S.erase i, x k = false then (1 : ℝ) else 0) ≤
      if #{i ∈ S | x i = true} = 1 then 1 else 0 := by
  rw [sum_boole]
  split_ifs with h
  · have hsub : ({i ∈ S | x i = true ∧ ∀ k ∈ S.erase i, x k = false} : Finset ι) ⊆
        {i ∈ S | x i = true} := fun k hk =>
      mem_filter.2 ⟨(mem_filter.1 hk).1, (mem_filter.1 hk).2.1⟩
    exact_mod_cast (card_le_card hsub).trans h.le
  · rw [Nat.cast_nonpos, card_eq_zero, filter_eq_empty_iff]
    rintro i hi ⟨hxi, hrest⟩
    refine h (card_eq_one.2 ⟨i, eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨hi, hxi⟩, ?_⟩⟩)
    intro k hk
    obtain ⟨hkS, hxk⟩ := mem_filter.1 hk
    by_contra hki
    rw [hrest k (mem_erase.2 ⟨hki, hkS⟩)] at hxk
    exact Bool.false_ne_true hxk

/-- A set of `j` left vertices has a given right vertex as unique neighbour with probability at
least `j q (1 - q) ^ (j - 1)`. -/
private theorem mul_pow_le_sum_pi_coin_mul (q : I) (S : Finset ι) :
    (#S : ℝ) * q * (1 - (q : ℝ)) ^ (#S - 1) ≤
      ∑ x : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
        (if #{i ∈ S | x i = true} = 1 then 1 else 0) := by
  have hterm (i : ι) (hi : i ∈ S) :
      ∑ x : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
        (if x i = true ∧ ∀ k ∈ S.erase i, x k = false then 1 else 0) =
        q * (1 - (q : ℝ)) ^ (#S - 1) := by
    simp_rw [← prod_onlyHead S i]
    rw [sum_pi_coin_mul_prod]
    have hk (k : ι) : (1 - (q : ℝ)) * onlyHead S i k false + q * onlyHead S i k true =
        (if k = i then (q : ℝ) else 1) * (if k ∈ S.erase i then 1 - (q : ℝ) else 1) := by
      by_cases hki : k = i
      · subst hki
        simp [onlyHead]
      · by_cases hkS : k ∈ S.erase i <;> simp [onlyHead, hki, hkS]
    simp_rw [hk, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true, prod_ite_mem, univ_inter,
      prod_const, card_erase_of_mem hi]
  calc (#S : ℝ) * q * (1 - (q : ℝ)) ^ (#S - 1) = ∑ i ∈ S, q * (1 - (q : ℝ)) ^ (#S - 1) := by
        rw [sum_const, nsmul_eq_mul, mul_assoc]
    _ = ∑ i ∈ S, ∑ x : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
          (if x i = true ∧ ∀ k ∈ S.erase i, x k = false then 1 else 0) :=
        (sum_congr rfl fun i hi => hterm i hi).symm
    _ = ∑ x : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
          ∑ i ∈ S, (if x i = true ∧ ∀ k ∈ S.erase i, x k = false then 1 else 0) := by
        rw [sum_comm]
        simp_rw [mul_sum]
    _ ≤ _ := sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (sum_onlyHead_le S x) ENNReal.toReal_nonneg

end Coins

/-! ### Tail bounds -/

/-- **Unique neighbours** (proof of Lemma 7.4): if `j q ≤ 1 / 4`, a set of `j` left vertices has
fewer than `n j q / 4` unique neighbours with probability at most `exp (-n j q / 6)`, where `n` is
the number of right vertices. -/
theorem toOuterMeasure_card_uniqueNeighbors_lt_le (q : I) (S : Finset ι)
    (hS : (#S : ℝ) * q ≤ 1 / 4) :
    ((randomBipartite ι κ q).toOuterMeasure
        {g | (#(uniqueNeighbors (fun i j => g j i = true) S) : ℝ) <
          Fintype.card κ * (#S * (q : ℝ)) / 4}).toReal ≤
      Real.exp (-(Fintype.card κ * (#S * (q : ℝ)) / 6)) := by
  classical
  have hq0 : (0 : ℝ) ≤ q := q.property.1
  -- the probability of a unique neighbour is at least `3 j q / 4`
  have hpow : 3 / 4 ≤ (1 - (q : ℝ)) ^ (#S - 1) := by
    have h := one_add_mul_le_pow (a := -(q : ℝ)) (by linarith [q.property.2]) (#S - 1)
    have hcast : ((#S - 1 : ℕ) : ℝ) ≤ #S := by exact_mod_cast Nat.sub_le _ _
    have : ((#S - 1 : ℕ) : ℝ) * q ≤ 1 / 4 :=
      le_trans (mul_le_mul_of_nonneg_right hcast hq0) hS
    rw [← sub_eq_add_neg] at h
    linarith
  have hmean : Fintype.card κ * (3 / 4 * (#S * (q : ℝ))) ≤
      ∑ v : κ, ∑ x : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
        (if #{i ∈ S | x i = true} = 1 then 1 else 0) := by
    rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
    refine sum_le_sum fun v _ => le_trans ?_ (mul_pow_le_sum_pi_coin_mul q S)
    have : 0 ≤ (#S : ℝ) * q := mul_nonneg (Nat.cast_nonneg _) hq0
    nlinarith
  have hchernoff := PMF.pi_sum_le_one_sub_mul (fun _ : κ => PMF.pi fun _ : ι => PMF.coin q)
    (fun _ x => if #{i ∈ S | x i = true} = 1 then (1 : ℝ) else 0)
    (fun _ _ _ => by split_ifs <;> simp) hmean (δ := 2 / 3) (by norm_num)
  refine le_trans (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
    ((randomBipartite ι κ q).toOuterMeasure.mono fun g hg => ?_)) (hchernoff.trans_eq ?_)
  · simp only [Set.mem_ofPred_eq] at hg ⊢
    have hcard : (#(uniqueNeighbors (fun i j => g j i = true) S) : ℝ) =
        ∑ v : κ, if #{i ∈ S | g v i = true} = 1 then (1 : ℝ) else 0 := by
      rw [sum_boole]
      rfl
    rw [← hcard]
    linarith
  · congr 1
    ring

/-- **Left degrees** (proof of Lemma 7.4): a left vertex has at least `2 n q` neighbours with
probability at most `exp (-n q / 3)`, where `n` is the number of right vertices. -/
theorem toOuterMeasure_two_mul_le_card_bipartiteAbove_le (q : I) (i : ι) :
    ((randomBipartite ι κ q).toOuterMeasure
        {g | 2 * (Fintype.card κ * (q : ℝ)) ≤
          (#(univ.bipartiteAbove (fun i j => g j i = true) i) : ℝ)}).toReal ≤
      Real.exp (-(Fintype.card κ * (q : ℝ) / 3)) := by
  classical
  have hmean : ∑ v : κ, ∑ x : ι → Bool, ((PMF.pi fun _ : ι => PMF.coin q) x).toReal *
      (if x i = true then 1 else 0) ≤ Fintype.card κ * (q : ℝ) := by
    simp_rw [sum_pi_coin_mul_eval q i]
    simp
  have h := PMF.pi_sum_ge_one_add_mul_of_le_one (fun _ : κ => PMF.pi fun _ : ι => PMF.coin q)
    (fun _ x => if x i = true then (1 : ℝ) else 0) (fun _ _ _ => by split_ifs <;> simp) hmean
    (δ := 1) zero_le_one le_rfl
  refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
  · congr 2
    ext g
    simp only [Set.mem_ofPred_eq, sum_boole, one_add_one_eq_two]
    rfl
  · congr 1
    ring

/-- **Right degrees** (proof of Lemma 7.4): a right vertex has at least `2 m q` neighbours with
probability at most `exp (-m q / 3)`, where `m` is the number of left vertices. -/
theorem toOuterMeasure_two_mul_le_card_bipartiteBelow_le (q : I) (j : κ) :
    ((randomBipartite ι κ q).toOuterMeasure
        {g | 2 * (Fintype.card ι * (q : ℝ)) ≤
          (#(univ.bipartiteBelow (fun i j => g j i = true) j) : ℝ)}).toReal ≤
      Real.exp (-(Fintype.card ι * (q : ℝ) / 3)) := by
  classical
  have hmap : (randomBipartite ι κ q).toOuterMeasure
      {g | 2 * (Fintype.card ι * (q : ℝ)) ≤
        (#(univ.bipartiteBelow (fun i j => g j i = true) j) : ℝ)} =
      ((randomBipartite ι κ q).map fun g => g j).toOuterMeasure
        {x | 2 * (Fintype.card ι * (q : ℝ)) ≤ ∑ i, (if x i = true then (1 : ℝ) else 0)} := by
    rw [_root_.PMF.toOuterMeasure_map_apply]
    congr 1
    ext g
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, sum_boole]
    rfl
  have heval : (randomBipartite ι κ q).map (fun g => g j) = PMF.pi fun _ : ι => PMF.coin q :=
    PMF.pi_map_eval (fun _ : κ => PMF.pi fun _ : ι => PMF.coin q) j
  rw [hmap, heval]
  have hmean : ∑ i : ι, ∑ b : Bool, (PMF.coin q b).toReal * (if b = true then (1 : ℝ) else 0) ≤
      Fintype.card ι * (q : ℝ) := by
    simp [PMF.coin_apply_toReal]
  have h := PMF.pi_sum_ge_one_add_mul_of_le_one (fun _ : ι => PMF.coin q)
    (fun _ b => if b = true then (1 : ℝ) else 0) (fun _ _ _ => by split_ifs <;> simp) hmean
    (δ := 1) zero_le_one le_rfl
  refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
  · congr 2
    ext x
    simp only [Set.mem_ofPred_eq, one_add_one_eq_two]
  · congr 1
    ring

/-! ### Boundary expanders -/

/-- The event that the random graph fails to be an `(s, n q / 4)`-boundary expander with left
degrees at most `2 n q` and right degrees at most `2 m q` is covered by the three kinds of bad
events. -/
private theorem bad_subset (q : I) (s : ℕ) :
    {g : κ → ι → Bool | ¬(IsBoundaryExpander (fun i j => g j i = true) s
        (Fintype.card κ * (q : ℝ) / 4) ∧
      (∀ i, (#(univ.bipartiteAbove (fun i j => g j i = true) i) : ℝ) ≤
        2 * (Fintype.card κ * (q : ℝ))) ∧
      ∀ j, (#(univ.bipartiteBelow (fun i j => g j i = true) j) : ℝ) ≤
        2 * (Fintype.card ι * (q : ℝ)))} ⊆
      (⋃ S ∈ ({S : Finset ι | 1 ≤ #S ∧ #S ≤ s} : Finset (Finset ι)),
          {g | (#(uniqueNeighbors (fun i j => g j i = true) S) : ℝ) <
            Fintype.card κ * (#S * (q : ℝ)) / 4}) ∪
        ((⋃ i ∈ (univ : Finset ι), {g | 2 * (Fintype.card κ * (q : ℝ)) ≤
          (#(univ.bipartiteAbove (fun i j => g j i = true) i) : ℝ)}) ∪
        ⋃ j ∈ (univ : Finset κ), {g | 2 * (Fintype.card ι * (q : ℝ)) ≤
          (#(univ.bipartiteBelow (fun i j => g j i = true) j) : ℝ)}) := by
  intro g hg
  simp only [Set.mem_ofPred_eq, not_and_or, IsBoundaryExpander, not_forall, not_le] at hg
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, mem_filter, mem_univ, true_and,
    exists_prop]
  rcases hg with ⟨S, hS, hlt⟩ | ⟨i, hi⟩ | ⟨j, hj⟩
  · refine Or.inl ⟨S, ⟨?_, by exact_mod_cast hS⟩, by linarith⟩
    by_contra h0
    rw [Nat.not_le, Nat.lt_one_iff, card_eq_zero] at h0
    subst h0
    simp only [card_empty, Nat.cast_zero, mul_zero] at hlt
    exact absurd hlt (not_lt.2 (Nat.cast_nonneg _))
  · exact Or.inr (Or.inl ⟨i, hi.le⟩)
  · exact Or.inr (Or.inr ⟨j, hj.le⟩)

/-- **Random boundary expanders** (Lemma 7.4 for every edge probability). Let the random graph
have `m` left and `n` right vertices and edge probability `q`, let `s q ≤ 1 / 4`, and put
`x = m exp (-n q / 6)`. The graph fails to be an `(s, n q / 4)`-boundary expander with left
degrees at most `2 n q` and right degrees at most `2 m q` with probability at most
`∑_{j=1}^{s} x ^ j + m exp (-n q / 3) + n exp (-m q / 3)`. -/
theorem toOuterMeasure_bad_le (q : I) {s : ℕ} (hs : (s : ℝ) * q ≤ 1 / 4) :
    ((randomBipartite ι κ q).toOuterMeasure
        {g | ¬(IsBoundaryExpander (fun i j => g j i = true) s (Fintype.card κ * (q : ℝ) / 4) ∧
          (∀ i, (#(univ.bipartiteAbove (fun i j => g j i = true) i) : ℝ) ≤
            2 * (Fintype.card κ * (q : ℝ))) ∧
          ∀ j, (#(univ.bipartiteBelow (fun i j => g j i = true) j) : ℝ) ≤
            2 * (Fintype.card ι * (q : ℝ)))}).toReal ≤
      ∑ j ∈ Icc 1 s, (Fintype.card ι * Real.exp (-(Fintype.card κ * (q : ℝ) / 6))) ^ j +
        Fintype.card ι * Real.exp (-(Fintype.card κ * (q : ℝ) / 3)) +
        Fintype.card κ * Real.exp (-(Fintype.card ι * (q : ℝ) / 3)) := by
  classical
  set p := randomBipartite ι κ q
  have hq0 : (0 : ℝ) ≤ q := q.property.1
  set e := Real.exp (-(Fintype.card κ * (q : ℝ) / 6)) with he
  have hsets : (p.toOuterMeasure (⋃ S ∈ ({S : Finset ι | 1 ≤ #S ∧ #S ≤ s} :
      Finset (Finset ι)), {g | (#(uniqueNeighbors (fun i j => g j i = true) S) : ℝ) <
        Fintype.card κ * (#S * (q : ℝ)) / 4})).toReal ≤
      ∑ j ∈ Icc 1 s, (Fintype.card ι * e) ^ j := by
    refine (PMF.toOuterMeasure_toReal_biUnion_finset_le p _ _).trans ?_
    calc ∑ S ∈ ({S : Finset ι | 1 ≤ #S ∧ #S ≤ s} : Finset (Finset ι)),
          (p.toOuterMeasure {g | (#(uniqueNeighbors (fun i j => g j i = true) S) : ℝ) <
            Fintype.card κ * (#S * (q : ℝ)) / 4}).toReal
        ≤ ∑ S ∈ ({S : Finset ι | 1 ≤ #S ∧ #S ≤ s} : Finset (Finset ι)), e ^ #S := by
          refine sum_le_sum fun S hS => ?_
          obtain ⟨-, -, hSs⟩ := mem_filter.1 hS
          refine (toOuterMeasure_card_uniqueNeighbors_lt_le q S
            (le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hSs) hq0) hs)).trans_eq ?_
          rw [he, ← Real.exp_natCast_mul]
          congr 1
          ring
      _ = ∑ j ∈ (range (Fintype.card ι + 1)).filter (fun j => 1 ≤ j ∧ j ≤ s),
            ((Fintype.card ι).choose j : ℝ) * e ^ j := by
          rw [sum_filter (s := (univ : Finset (Finset ι))), ← powerset_univ]
          have h := sum_powerset_apply_card (fun j => if 1 ≤ j ∧ j ≤ s then e ^ j else (0 : ℝ))
            (x := (univ : Finset ι))
          simp only [card_univ, nsmul_eq_mul] at h
          rw [h, sum_filter]
          simp only [mul_ite, mul_zero]
      _ ≤ ∑ j ∈ Icc 1 s, ((Fintype.card ι).choose j : ℝ) * e ^ j :=
          sum_le_sum_of_subset_of_nonneg (fun j hj => mem_Icc.2 (mem_filter.1 hj).2)
            fun _ _ _ => by positivity
      _ ≤ ∑ j ∈ Icc 1 s, (Fintype.card ι * e) ^ j := by
          refine sum_le_sum fun j _ => ?_
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow _ _)
            (by positivity)
  have hleft : (p.toOuterMeasure (⋃ i ∈ (univ : Finset ι), {g | 2 * (Fintype.card κ * (q : ℝ)) ≤
      (#(univ.bipartiteAbove (fun i j => g j i = true) i) : ℝ)})).toReal ≤
      Fintype.card ι * Real.exp (-(Fintype.card κ * (q : ℝ) / 3)) := by
    refine (PMF.toOuterMeasure_toReal_le_card_mul p univ _ (fun x hx => by simpa using hx)
      fun i _ => toOuterMeasure_two_mul_le_card_bipartiteAbove_le q i).trans_eq ?_
    rw [card_univ]
  have hright : (p.toOuterMeasure (⋃ j ∈ (univ : Finset κ), {g | 2 * (Fintype.card ι * (q : ℝ)) ≤
      (#(univ.bipartiteBelow (fun i j => g j i = true) j) : ℝ)})).toReal ≤
      Fintype.card κ * Real.exp (-(Fintype.card ι * (q : ℝ) / 3)) := by
    refine (PMF.toOuterMeasure_toReal_le_card_mul p univ _ (fun x hx => by simpa using hx)
      fun j _ => toOuterMeasure_two_mul_le_card_bipartiteBelow_le q j).trans_eq ?_
    rw [card_univ]
  have hE := (MeasureTheory.measure_mono (μ := p.toOuterMeasure) (bad_subset q s)).trans
    ((MeasureTheory.measure_union_le _ _).trans
      (add_le_add le_rfl (MeasureTheory.measure_union_le _ _)))
  rw [← add_assoc] at hE
  refine le_trans ?_ (add_le_add (add_le_add hsets hleft) hright)
  ennreal_to_real using hE

/-! ### Lemma 7.4 -/

/-- The degree `Δ = ⌈24 ln (2n)⌉` of Lemma 7.4. -/
noncomputable def pigeonholeDegree (n : ℕ) : ℕ :=
  ⌈24 * Real.log (2 * n)⌉₊

/-- The edge probability `Δ / n` of Lemma 7.4, cut off at `1`. -/
noncomputable def pigeonholeEdgeProb (n : ℕ) : I :=
  Set.projIcc 0 1 zero_le_one ((pigeonholeDegree n : ℝ) / n)

/-- For `n ≥ 10000`, `Δ = ⌈24 ln (2n)⌉ ≤ n`. -/
theorem pigeonholeDegree_le {n : ℕ} (hn : 10000 ≤ n) : pigeonholeDegree n ≤ n := by
  have hn' : (10000 : ℝ) ≤ n := by exact_mod_cast hn
  have h2n : (0 : ℝ) < 2 * n := by positivity
  -- `ln x ≤ 2 √x`
  have hlog := Real.log_le_rpow_div h2n.le (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [div_div_eq_mul_div, div_one] at hlog
  set r := (2 * (n : ℝ)) ^ (1 / 2 : ℝ) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg h2n.le _
  have hr2 : r ^ 2 = 2 * n := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul h2n.le]
    norm_num
  have hr97 : 97 ≤ r := by nlinarith
  refine Nat.ceil_le.2 ?_
  nlinarith

/-- For `n ≥ 10000` the edge probability `Δ / n` of Lemma 7.4 needs no cutting off at `1`. -/
private theorem pigeonholeEdgeProb_coe {n : ℕ} (hn : 10000 ≤ n) :
    (pigeonholeEdgeProb n : ℝ) = pigeonholeDegree n / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [pigeonholeEdgeProb, Set.projIcc_of_mem]
  exact ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast pigeonholeDegree_le hn) hn0.le⟩

/-- `24 ln (2n) ≤ Δ`, so `exp (-Δ / 6) (2n) ^ 4 ≤ 1`. -/
private theorem exp_mul_pow_le (n : ℕ) (hn : 1 ≤ n) :
    Real.exp (-(pigeonholeDegree n / 6 : ℝ)) * (2 * n) ^ 4 ≤ 1 := by
  have h2n : (0 : ℝ) < 2 * n := mul_pos two_pos (Nat.cast_pos.2 hn)
  have hΔ : 24 * Real.log (2 * n) ≤ pigeonholeDegree n := Nat.le_ceil _
  rw [← Real.exp_log h2n, ← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_one_iff]
  cast_linarith

/-- The numbers of Lemma 7.4: with `y = 2n`, `t = exp (-Δ / 6)` and `t y ^ 4 ≤ 1`, the failure
bound `∑_{j=1}^{s} (y t) ^ j + y t ^ 2 + n t ^ 4` is at most `1 / n ^ 3`. -/
private theorem failure_le {n s : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht0 : 0 < t)
    (hty : t * (2 * n) ^ 4 ≤ 1) :
    ∑ j ∈ Icc 1 s, (2 * n * t) ^ j + 2 * n * t ^ 2 + n * t ^ 4 ≤ 1 / (n : ℝ) ^ 3 := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  set y : ℝ := 2 * n with hy
  have hy2 : 2 ≤ y := by rw [hy]; linarith
  have hy0 : 0 < y := by linarith
  have hy3 : 8 ≤ y ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hy2 3
    norm_num at this
    linarith
  have hy4 : 16 ≤ y ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num) hy2 4
    norm_num at this
    linarith
  have ht16 : t ≤ 1 / 16 := by nlinarith
  have hyt0 : 0 ≤ y * t := by positivity
  have hyt3 : y * t * y ^ 3 ≤ 1 := by nlinarith
  have hyt : y * t ≤ 1 / 8 := by nlinarith
  have hgeom : ∑ j ∈ Icc 1 s, (y * t) ^ j ≤ 8 / 7 * (y * t) := by
    have h := geom_sum_Ico_le_of_lt_one (m := 1) (n := s + 1) hyt0 (by linarith)
    rw [pow_one, Ico_add_one_right_eq_Icc] at h
    refine h.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hyt0 (show (0 : ℝ) ≤ 1 / 8 - y * t by linarith)]
  have hn3 : (n : ℝ) ^ 3 = y ^ 3 / 8 := by rw [hy]; ring
  rw [le_div_iff₀ (by positivity), add_mul, add_mul, hn3]
  have h1 : (∑ j ∈ Icc 1 s, (y * t) ^ j) * (y ^ 3 / 8) ≤ 1 / 7 := by
    calc (∑ j ∈ Icc 1 s, (y * t) ^ j) * (y ^ 3 / 8) ≤ 8 / 7 * (y * t) * (y ^ 3 / 8) :=
          mul_le_mul_of_nonneg_right hgeom (by positivity)
      _ = y * t * y ^ 3 / 7 := by ring
      _ ≤ 1 / 7 := by linarith
  have h2 : y * t ^ 2 * (y ^ 3 / 8) ≤ 1 / 128 := by
    have h := mul_le_mul hty ht16 ht0.le zero_le_one
    have : y * t ^ 2 * (y ^ 3 / 8) = t * y ^ 4 * t / 8 := by ring
    rw [this]
    linarith
  have h3 : (n : ℝ) * t ^ 4 * (y ^ 3 / 8) ≤ 1 / 128 := by
    have hny : (n : ℝ) ≤ y := by rw [hy]; linarith
    have ht3 : t ^ 3 ≤ 1 := pow_le_one₀ ht0.le (by linarith)
    have h := mul_le_mul hty ht3 (pow_nonneg ht0.le 3) zero_le_one
    calc (n : ℝ) * t ^ 4 * (y ^ 3 / 8) ≤ y * t ^ 4 * (y ^ 3 / 8) := by
          gcongr
      _ = t * y ^ 4 * t ^ 3 / 8 := by ring
      _ ≤ 1 / 128 := by nlinarith
  linarith

/-- **Lemma 7.4** of [AlekseevGryaznovItsyksonPitassiRobereTzameret2026] (boundary expanders for
the pigeonhole principle). For `n ≥ 10000`, put `Δ = ⌈24 ln (2n)⌉` and `s = ⌊n / (4Δ)⌋`, and draw
a random bipartite graph with `2n` pigeons and `n` holes in which every pigeon–hole pair is an edge
independently with probability `Δ / n`. With probability at least `1 - 1 / n ^ 3`, the graph is an
`(s, Δ / 4)`-boundary expander, every pigeon has degree at most `2Δ`, and every hole has degree at
most `4Δ`. -/
theorem toOuterMeasure_not_isPigeonholeExpander_le {n : ℕ} (hn : 10000 ≤ n) :
    ((randomBipartite (Fin (2 * n)) (Fin n) (pigeonholeEdgeProb n)).toOuterMeasure
        {g | ¬(IsBoundaryExpander (fun i j => g j i = true) (n / (4 * pigeonholeDegree n) : ℕ)
            (pigeonholeDegree n / 4) ∧
          (∀ i, #(univ.bipartiteAbove (fun i j => g j i = true) i) ≤ 2 * pigeonholeDegree n) ∧
          ∀ j, #(univ.bipartiteBelow (fun i j => g j i = true) j) ≤
            4 * pigeonholeDegree n)}).toReal ≤
      1 / (n : ℝ) ^ 3 := by
  set Δ := pigeonholeDegree n
  set s := n / (4 * Δ)
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hq : (pigeonholeEdgeProb n : ℝ) = Δ / n := pigeonholeEdgeProb_coe hn
  have hnq : (n : ℝ) * pigeonholeEdgeProb n = Δ := by
    rw [hq]
    field_simp
  have h2nq : ((2 * n : ℕ) : ℝ) * pigeonholeEdgeProb n = 2 * Δ := by
    push_cast
    rw [mul_assoc, hnq]
  have hs : (s : ℝ) * pigeonholeEdgeProb n ≤ 1 / 4 := by
    rw [hq]
    have h4 : ((s * Δ * 4 : ℕ) : ℝ) ≤ n := by
      exact_mod_cast (show s * Δ * 4 ≤ n by
        calc s * Δ * 4 = s * (4 * Δ) := by ring
          _ ≤ n := Nat.div_mul_le_self n (4 * Δ))
    push_cast at h4
    rw [mul_div_assoc', div_le_iff₀ hn0]
    linarith
  have hbad := toOuterMeasure_bad_le (ι := Fin (2 * n)) (κ := Fin n) (pigeonholeEdgeProb n) hs
  refine le_trans (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
    ((randomBipartite _ _ _).toOuterMeasure.mono fun g hg => ?_)) (hbad.trans ?_)
  · -- the events
    simp only [Set.mem_ofPred_eq] at hg ⊢
    intro h
    refine hg ⟨?_, fun i => ?_, fun j => ?_⟩
    · convert h.1 using 2
      rw [Fintype.card_fin, hnq]
    · have := h.2.1 i
      rw [Fintype.card_fin, hnq] at this
      exact_mod_cast this
    · have := h.2.2 j
      rw [Fintype.card_fin, h2nq] at this
      have : (#(univ.bipartiteBelow (fun i j => g j i = true) j) : ℝ) ≤ (4 * Δ : ℕ) := by
        cast_linarith
      exact_mod_cast this
  · -- the numbers
    simp only [Fintype.card_fin]
    rw [hnq, h2nq]
    have he3 : Real.exp (-(2 * Δ / 3 : ℝ)) = Real.exp (-(Δ / 6 : ℝ)) ^ 4 := by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    have he2 : Real.exp (-(Δ / 3 : ℝ)) = Real.exp (-(Δ / 6 : ℝ)) ^ 2 := by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    have hcast : ((2 * n : ℕ) : ℝ) = 2 * n := by push_cast; ring
    rw [he3, he2, hcast]
    have h := failure_le (s := s) hn1 (Real.exp_pos (-(Δ / 6 : ℝ))) (exp_mul_pow_le n hn1)
    exact h

/-- **Lemma 7.4**, existence form: for `n ≥ 10000` there is a bipartite graph with `2n` pigeons and
`n` holes that is an `(⌊n / (4Δ)⌋, Δ / 4)`-boundary expander in which every pigeon has degree at
most `2Δ` and every hole has degree at most `4Δ`, where `Δ = ⌈24 ln (2n)⌉`. -/
theorem exists_isPigeonholeExpander {n : ℕ} (hn : 10000 ≤ n) :
    ∃ G : Fin (2 * n) → Fin n → Bool,
      IsBoundaryExpander (fun i j => G i j = true) (n / (4 * pigeonholeDegree n) : ℕ)
          (pigeonholeDegree n / 4) ∧
        (∀ i, #(univ.bipartiteAbove (fun i j => G i j = true) i) ≤ 2 * pigeonholeDegree n) ∧
        ∀ j, #(univ.bipartiteBelow (fun i j => G i j = true) j) ≤ 4 * pigeonholeDegree n := by
  have h := toOuterMeasure_not_isPigeonholeExpander_le hn
  by_contra hne
  have hall : (randomBipartite (Fin (2 * n)) (Fin n) (pigeonholeEdgeProb n)).toOuterMeasure
      {g | ¬(IsBoundaryExpander (fun i j => g j i = true) (n / (4 * pigeonholeDegree n) : ℕ)
          (pigeonholeDegree n / 4) ∧
        (∀ i, #(univ.bipartiteAbove (fun i j => g j i = true) i) ≤ 2 * pigeonholeDegree n) ∧
        ∀ j, #(univ.bipartiteBelow (fun i j => g j i = true) j) ≤
          4 * pigeonholeDegree n)} = 1 := by
    rw [_root_.PMF.toOuterMeasure_apply_eq_one_iff]
    intro g _ hg
    exact hne ⟨fun i j => g j i, hg⟩
  rw [hall, ENNReal.toReal_one] at h
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have h3 : (1 : ℝ) < (n : ℝ) ^ 3 := one_lt_pow₀ hn' (by norm_num)
  rw [le_div_iff₀ (by positivity), one_mul] at h
  linarith

/-! ### Non-vacuity witnesses -/

/-- One left vertex adjacent to three right vertices has all three as unique neighbours. -/
example : IsBoundaryExpander (fun (_ : Fin 1) (_ : Fin 3) => True) 1 3 := by
  have h : ∀ S : Finset (Fin 1),
      3 * #S ≤ #(uniqueNeighbors (fun (_ : Fin 1) (_ : Fin 3) => True) S) := by
    decide
  exact fun S _ => by exact_mod_cast h S

/-- The same graph through vertex expansion: left degree `3` and `(1, 3)`-vertex expansion give
`(1, 2 · 3 - 3)`-boundary expansion. -/
example : IsBoundaryExpander (fun (_ : Fin 1) (_ : Fin 3) => True) 1 (2 * 3 - 3) := by
  have hG : IsLeftBounded (fun (_ : Fin 1) (_ : Fin 3) => True) 3 := by
    unfold IsLeftBounded
    decide
  have h : ∀ S : Finset (Fin 1), #S ≤ 1 →
      3 * #S ≤ #(neighbors (fun (_ : Fin 1) (_ : Fin 3) => True) S) := by
    decide
  have hE : IsVertexExpander (fun (_ : Fin 1) (_ : Fin 3) => True) 1 3 :=
    fun S hS => by exact_mod_cast h S hS
  exact_mod_cast hE.isBoundaryExpander hG

/-- Two left vertices sharing their only right vertex have no unique neighbour together. -/
example : ¬IsBoundaryExpander (fun (_ : Fin 2) (_ : Fin 1) => True) 2 (1 / 2) := by
  intro h
  have hu : #(uniqueNeighbors (fun (_ : Fin 2) (_ : Fin 1) => True) univ) = 0 := by decide
  have := h univ (by simp)
  rw [hu, card_univ, Fintype.card_fin] at this
  norm_num at this

/-- Lemma 7.4 is non-trivial at `n = 10000`: with `20000` pigeons and `10000` holes the random
graph fails with probability at most `10 ^ (-12)`. -/
example :
    ((randomBipartite (Fin (2 * 10000)) (Fin 10000) (pigeonholeEdgeProb 10000)).toOuterMeasure
        {g | ¬(IsBoundaryExpander (fun i j => g j i = true)
            (10000 / (4 * pigeonholeDegree 10000) : ℕ) (pigeonholeDegree 10000 / 4) ∧
          (∀ i, #(univ.bipartiteAbove (fun i j => g j i = true) i) ≤
            2 * pigeonholeDegree 10000) ∧
          ∀ j, #(univ.bipartiteBelow (fun i j => g j i = true) j) ≤
            4 * pigeonholeDegree 10000)}).toReal ≤
      1 / 10 ^ 12 := by
  refine (toOuterMeasure_not_isPigeonholeExpander_le le_rfl).trans_eq ?_
  norm_num

end Cslib.Bipartite
