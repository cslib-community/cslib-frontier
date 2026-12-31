/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Fooling
public import CslibFrontier.Probability.Fooling.Sandwiching
public import CslibFrontier.Probability.Resilience
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.BazziRazborovDNF
import CslibFrontier.Foundations.BooleanAnalysis.DisjointProduct
import CslibFrontier.Foundations.Combinatorics.JansonUpper
import CslibFrontier.Foundations.Data.BitString.AgreeExpect
import CslibFrontier.Foundations.Data.Finset.PowersetCard
import CslibFrontier.Foundations.Data.Nat.Choose.Sum
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Design tribes and resilience under limited independence

Formalizes the partition-tribes framework of Raghu Meka (*Explicit resilient functions matching
Ajtai-Linial*, SODA 2017, arXiv:1509.00092, Sections 2, 4, and 5) for monotone resilient functions
under polylogarithmic independence [ChattopadhyayZuckerman2019]: the uniform Boolean-cube bridge
for standard Janson/Harris bounds (`Foundations.Combinatorics.JansonUpper`, [AlonSpencer2016],
Chapter 8), `λ`-independent read-once CNF fooling for all-negative clauses (Meka 2017, Theorem
3.8), uniform and `t`-wise independent design-tribes bias bounds in the non-asymptotic `d`-design
form (Theorem 2.3 and Corollary 4.2, proved via Bazzi-Razborov bounded-width DNF gap sandwiches
rather than Lemma 3.13 / Claim 4.3), and uniform and `t`-wise independent resilience (Theorem 2.5
and Corollary 5.1).

## Main definitions

* `Cslib.BitString.readOnceCNF`, `Cslib.BitString.EquiPartitionFamily`,
  `EquiPartitionFamily.partitionTribes`, `designTribes`, `missProb`, `targetBias`,
  `IsDesign`, `IsLoadBalancing`.

## Main results

* `Cslib.BitString.prod_le_expect_prod_one_sub_monomial_le`,
  `Cslib.BitString.fools_readOnceCNF_of_isKWiseIndependent`,
  `Cslib.BitString.fools_readOnceCNF_of_isKWiseIndependent_eps`,
  `Cslib.BitString.IsKWiseIndependent.map_comp_embedding`,
  `Cslib.BitString.EquiPartitionFamily.abs_bias_designTribes_le`,
  `Cslib.BitString.EquiPartitionFamily.abs_bias_designTribes_kWise_le`,
  `Cslib.BitString.EquiPartitionFamily.isResilient_designTribes`,
  `Cslib.BitString.EquiPartitionFamily.isKWiseResilient_designTribes`.

## References

* [N. Alon and J. H. Spencer, *The Probabilistic Method*][AlonSpencer2016], 4th ed. (2016),
  Chapter 8.
* [E. Chattopadhyay, D. Zuckerman, *Explicit two-source extractors and resilient
  functions*][ChattopadhyayZuckerman2019]
* R. Meka, *Explicit resilient functions matching Ajtai-Linial*, SODA 2017 (arXiv:1509.00092),
  Definitions 2.1-2.4, Theorems 2.3, 2.5, 3.8-3.10, and Corollaries 4.2, 5.1.
* Directly imported in-repo modules authored by Karn Seth (`Probability.Resilience`,
  `Probability.Fooling`, `Foundations.Data.BitString.AgreeExpect`), Vincent Liew
  (`Foundations.BooleanAnalysis.DisjointProduct`), and Renfei Zhou (`Probability.PMF.Expect`,
  `Foundations.Data.Finset.PowersetCard`), plus `Foundations.Combinatorics.BernoulliSubset`
  (authored by Swarat Chaudhuri, via `Foundations.Combinatorics.JansonUpper`).
-/

public section

namespace Cslib.BitString

open Finset Function
open Cslib.Combinatorics.BernoulliSubset
open scoped BigOperators

/-- Uniform Boolean-cube bridge for Janson's inequality and Harris's lower bound
(Meka 2017, Theorem 3.10). -/
theorem prod_le_expect_prod_one_sub_monomial_le {α ι : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq ι] (I : Finset ι) (S : ι → Finset α) {γ : ℝ} (hγ1 : γ < 1)
    (hγ : ∀ i ∈ I, (2⁻¹ : ℝ) ^ #(S i) ≤ γ) :
    (∏ i ∈ I, (1 - (2⁻¹ : ℝ) ^ #(S i))) ≤
        𝔼 x : α → Bool, ∏ i ∈ I, (1 - monomial ℝ (S i) x) ∧
      𝔼 x : α → Bool, ∏ i ∈ I, (1 - monomial ℝ (S i) x) ≤
        (∏ i ∈ I, (1 - (2⁻¹ : ℝ) ^ #(S i))) *
          Real.exp ((∑ i ∈ I, ∑ j ∈ (I.erase i).filter (fun j => ¬ Disjoint (S i) (S j)),
            (2⁻¹ : ℝ) ^ #(S i ∪ S j)) / (2 * (1 - γ))) := by
  have hbridge : 𝔼 x : α → Bool, ∏ i ∈ I, (1 - monomial ℝ (S i) x) =
      bernProb (univ : Finset α) (1 / 2) (fun R => ∀ i ∈ I, ¬ S i ⊆ R) := by
    rw [bernProb_half, powerset_univ, card_univ, Fintype.expect_eq_sum_div_card,
      Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
    congr 1
    let e : (α → Bool) ≃ Finset α :=
      { toFun := fun x => univ.filter fun a => x a = true
        invFun := fun R a => decide (a ∈ R)
        left_inv := fun x => funext fun a => by cases hx : x a <;> simp [hx]
        right_inv := fun R => Finset.ext fun a => by simp }
    refine (Fintype.sum_equiv e (fun x => ∏ i ∈ I, (1 - monomial ℝ (S i) x))
      (fun R => if ∀ i ∈ I, ¬ S i ⊆ R then (1 : ℝ) else 0) fun x => ?_).trans (by simp [sum_boole])
    by_cases h : ∀ i ∈ I, ¬ S i ⊆ e x
    · exact (prod_eq_one fun i hi => by
        rw [monomial_apply, ite_eq_right (fun hall => h i hi fun a ha => by simp [e, hall a ha]),
          sub_zero]).trans (ite_eq_left h).symm
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨i, hi, hsub⟩ := h
      exact prod_eq_zero hi (by
        rw [monomial_apply, ite_eq_left (fun a ha => by simpa [e] using hsub ha), sub_self])
  rw [hbridge]
  simpa only [one_div] using
    ⟨prod_one_sub_le_bernProb_avoid (s := (univ : Finset α)) (I := I) (S := S)
        (by norm_num) (by norm_num),
      bernProb_avoid_le_exp_delta (s := (univ : Finset α)) (I := I) (S := S)
        (by norm_num) (by norm_num) hγ1 (fun _ _ => subset_univ _) (by simpa [one_div] using hγ)⟩

/-! ### Elementary Bonferroni truncation helpers -/

/-- Counting `r`-element subsets contained in a predicate's indicator set. -/
private theorem sum_powersetCard_prod_ite {β : Type*} [Fintype β]
    (P : β → Prop) [DecidablePred P] (r : ℕ) :
    ∑ T ∈ (univ : Finset β).powersetCard r, (∏ j ∈ T, if P j then (1 : ℝ) else 0) =
      ((#(univ.filter P)).choose r : ℝ) := by
  classical
  set A := univ.filter P
  have hpt (T : Finset β) : (∏ j ∈ T, if P j then (1 : ℝ) else 0) = if T ⊆ A then 1 else 0 := by
    by_cases h : T ⊆ A
    · exact (prod_eq_one fun j hj => ite_eq_left (mem_filter.mp (h hj)).2).trans
        (ite_eq_left h).symm
    · obtain ⟨j, hjT, hjA⟩ := not_subset.mp h
      exact (prod_eq_zero hjT (ite_eq_right fun hp => hjA (mem_filter.mpr ⟨mem_univ j, hp⟩))).trans
        (ite_eq_right h).symm
  simp only [hpt, sum_boole, show ((univ : Finset β).powersetCard r).filter (· ⊆ A) =
    A.powersetCard r from ext fun T => by
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
      tauto, card_powersetCard]

/-- Exact truncated Bonferroni remainder for a Boolean conjunction `∏_α (1 - y α)`. -/
private theorem bonf_sum_sub_prod_one_sub_eq {u : ℕ} (d : ℕ) (y : Fin u → Bool) :
    let A := univ.filter fun α : Fin u => y α = true
    (∑ a ∈ range (d + 1), (-1 : ℝ) ^ a *
        ∑ I ∈ (univ : Finset (Fin u)).powersetCard a, ∏ α ∈ I, bitVal ℝ (y α)) -
      ∏ α : Fin u, (1 - bitVal ℝ (y α)) =
      if #A = 0 then 0 else (-1 : ℝ) ^ d * ((#A - 1).choose d : ℝ) := by
  intro A
  have hS (r : ℕ) :
      ∑ I ∈ (univ : Finset (Fin u)).powersetCard r, ∏ α ∈ I, bitVal ℝ (y α) = ((#A).choose r : ℝ) :=
    by simpa only [bitVal] using sum_powersetCard_prod_ite (fun α : Fin u => y α = true) r
  have hprod : ∏ α : Fin u, (1 - bitVal ℝ (y α)) = if #A = 0 then 1 else 0 := by
    by_cases h : #A = 0
    · exact (prod_eq_one fun α _ => by
        rw [Bool.eq_false_iff.mpr fun ht => notMem_empty α (card_eq_zero.mp h ▸
          mem_filter.mpr ⟨mem_univ α, ht⟩), bitVal_false, sub_zero]).trans (ite_eq_left h).symm
    · obtain ⟨α, hα⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
      exact (prod_eq_zero (mem_univ α) (by rw [(mem_filter.mp hα).2, bitVal_true, sub_self])).trans
        (ite_eq_right h).symm
  simp_rw [hS, hprod]
  rcases hA : #A with _ | m
  · rw [sum_range_succ']
    simp only [Nat.choose_zero_succ, Nat.cast_zero, mul_zero, sum_const_zero, pow_zero,
      Nat.choose_zero_right, Nat.cast_one, mul_one, zero_add, ↓reduceIte, sub_self]
  · rw [show ∑ a ∈ range (d + 1), (-1 : ℝ) ^ a * ((m + 1).choose a : ℝ) =
        (-1 : ℝ) ^ d * (m.choose d : ℝ) by
      simpa only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
        Int.cast_natCast] using congrArg (Int.cast (R := ℝ))
          (Int.alternating_sum_range_choose_eq_choose (n := m) (m := d))]
    simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero, Nat.add_sub_cancel]

/-- Pointwise truncated inclusion-exclusion bound for a Boolean conjunction. -/
private theorem abs_prod_one_sub_sub_bonf_le {u d : ℕ} (y : Fin u → Bool) :
    |(∏ α : Fin u, (1 - bitVal ℝ (y α))) -
        ∑ a ∈ range d, (-1 : ℝ) ^ a *
          ∑ I ∈ (univ : Finset (Fin u)).powersetCard a, ∏ α ∈ I, bitVal ℝ (y α)| ≤
      ∑ I ∈ (univ : Finset (Fin u)).powersetCard d, ∏ α ∈ I, bitVal ℝ (y α) := by
  cases d with
  | zero =>
    rw [range_zero, sum_empty, sub_zero, powersetCard_zero, sum_singleton, prod_empty,
      abs_of_nonneg (prod_nonneg fun α _ => by cases y α <;> norm_num)]
    calc ∏ α : Fin u, (1 - bitVal ℝ (y α))
        ≤ ∏ _α : Fin u, (1 : ℝ) := by
          gcongr with α _
          · intro i
            cases y i <;> norm_num
          · cases y α <;> norm_num
      _ = 1 := prod_const_one
  | succ d' =>
    rw [abs_sub_comm, bonf_sum_sub_prod_one_sub_eq d' y, show
        ∑ I ∈ (univ : Finset (Fin u)).powersetCard (d' + 1), ∏ α ∈ I, bitVal ℝ (y α) =
        ((#(univ.filter fun α : Fin u => y α = true)).choose (d' + 1) : ℝ) by
      simpa only [bitVal] using sum_powersetCard_prod_ite (fun α : Fin u => y α = true) (d' + 1)]
    split_ifs with h
    · simp [Nat.cast_nonneg]
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _),
        hm, Nat.succ_sub_one]
      exact Nat.cast_le.mpr (Nat.choose_succ_succ m d' ▸ Nat.le_add_right _ _)

/-- Independent-product Bonferroni truncation bound via `BernoulliSubset.bernExpect_choose`. -/
private theorem abs_one_sub_pow_sub_bonf_le (u d : ℕ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    |(1 - θ) ^ u - ∑ a ∈ range d, (-1 : ℝ) ^ a * (u.choose a : ℝ) * θ ^ a| ≤
      (u.choose d : ℝ) * θ ^ d := by
  let s : Finset (Fin u) := univ
  let F (R : Finset (Fin u)) : ℝ := ∏ α : Fin u, (1 - bitVal ℝ (decide (α ∈ R)))
  let G (r : ℕ) (R : Finset (Fin u)) : ℝ :=
    ∑ I ∈ s.powersetCard r, ∏ α ∈ I, bitVal ℝ (decide (α ∈ R))
  have hL : ∑ R ∈ s.powerset, bernWeight s θ R * F R = (1 - θ) ^ u := by
    rw [sum_eq_single ∅ (fun R _ hR => let ⟨α, hα⟩ := ne_empty_iff_nonempty.mp hR
      mul_eq_zero_of_right _ (prod_eq_zero (mem_univ α) (by simp [hα]))) (by simp)]
    simp [bernWeight, F, s]
  have hS (r : ℕ) : ∑ R ∈ s.powerset, bernWeight s θ R * G r R = (u.choose r : ℝ) * θ ^ r :=
    (sum_congr rfl fun R _ => congrArg _ (by
      simpa [G, s, bitVal, Finset.filter_mem_eq_inter] using sum_powersetCard_prod_ite (· ∈ R) r
      )).trans (by simpa [bernExpect, s, mul_comm] using bernExpect_choose s r θ)
  rw [← hL, ← hS d, show (∑ R ∈ s.powerset, bernWeight s θ R * F R) -
      ∑ a ∈ range d, (-1 : ℝ) ^ a * (u.choose a : ℝ) * θ ^ a =
      ∑ R ∈ s.powerset, bernWeight s θ R * (F R - ∑ a ∈ range d, (-1 : ℝ) ^ a * G a R) from by
    simp_rw [mul_assoc ((-1 : ℝ) ^ _), ← hS]
    sum_ring]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun R _ => (abs_mul ..).trans_le
    ((abs_of_nonneg (bernWeight_nonneg s hθ0 hθ1 R)).symm ▸ mul_le_mul_of_nonneg_left
      (abs_prod_one_sub_sub_bonf_le _) (bernWeight_nonneg s hθ0 hθ1 R)))

/-! ### Read-once CNF fooling via Bonferroni gap sandwiches -/

section ReadOnceCNF

variable {ι : Type*}

/-- All-negative CNF over `m` coordinate blocks `B`: true iff every block has a `false`
coordinate. Pairwise disjointness of the blocks (making the CNF read-once) is taken as an
explicit hypothesis on the expectation, sandwiching, and fooling theorems below. -/
@[expose] def readOnceCNF {m : ℕ} (B : Fin m → Finset ι) (x : ι → Bool) : Bool :=
  decide (∀ j : Fin m, ∃ i ∈ B j, x i = false)

/-- Characterization of `readOnceCNF B x = true`. -/
@[simp, scoped grind =]
theorem readOnceCNF_eq_true_iff {m : ℕ} (B : Fin m → Finset ι) (x : ι → Bool) :
    readOnceCNF B x = true ↔ ∀ j : Fin m, ∃ i ∈ B j, x i = false := decide_eq_true_iff

/-- Negation of `readOnceCNF B x` is the disjunction of the block conjunctions. -/
theorem not_readOnceCNF_eq_decide_exists {m : ℕ} (B : Fin m → Finset ι) (x : ι → Bool) :
    (!readOnceCNF B x) = decide (∃ j : Fin m, ∀ i ∈ B j, x i = true) := by
  rw [Bool.eq_iff_iff, Bool.not_eq_true', readOnceCNF, decide_eq_false_iff_not, decide_eq_true_iff]
  simp only [not_forall, not_exists, not_and, Bool.not_eq_false]

/-- Product representation `bitVal ℝ (readOnceCNF B x) = ∏ j, (1 - monomial ℝ (B j) x)`. -/
private theorem bitVal_readOnceCNF_eq_prod {m : ℕ} (B : Fin m → Finset ι) (x : ι → Bool) :
    bitVal ℝ (readOnceCNF B x) = ∏ j : Fin m, (1 - monomial ℝ (B j) x) := by
  by_cases h : ∀ j : Fin m, ∃ i ∈ B j, x i = false
  · rw [bitVal, ite_eq_left ((readOnceCNF_eq_true_iff B x).mpr h)]
    exact (prod_eq_one fun j _ => let ⟨i, hi, hxi⟩ := h j
      by rw [monomial_apply, ite_eq_right fun hall => Bool.noConfusion (hxi.symm.trans (hall i hi)),
        sub_zero]).symm
  · rw [bitVal, ite_eq_right fun ht => h ((readOnceCNF_eq_true_iff B x).mp ht)]
    simp only [not_forall, not_exists, not_and, Bool.not_eq_false] at h
    obtain ⟨j, hj⟩ := h
    exact (prod_eq_zero (mem_univ j) (by rw [monomial_apply, ite_eq_left hj, sub_self])).symm

/-- Flipping a coordinate outside `S` does not change `monomial ℝ S x`. -/
private theorem monomial_update_of_notMem [DecidableEq ι] {S : Finset ι} {i : ι} (hi : i ∉ S)
    (x : ι → Bool) (b : Bool) : monomial ℝ S (update x i b) = monomial ℝ S x := by
  have hiff : (∀ c ∈ S, update x i b c = true) ↔ ∀ c ∈ S, x c = true :=
    forall₂_congr fun c hc => by rw [update_of_ne (show c ≠ i from fun heq => hi (heq ▸ hc))]
  rw [monomial_apply, monomial_apply]
  by_cases h : ∀ c ∈ S, update x i b c = true
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]

/-- `bitVal ℝ (decide (∀ i ∈ S, x i = true)) = monomial ℝ S x`. -/
private theorem bitVal_decide_forall_eq_monomial (S : Finset ι) (x : ι → Bool) :
    bitVal ℝ (decide (∀ i ∈ S, x i = true)) = monomial ℝ S x := by
  rw [bitVal, monomial_apply]
  by_cases h : ∀ i ∈ S, x i = true
  · rw [ite_eq_left (decide_eq_true h), ite_eq_left h]
  · rw [ite_eq_right (fun ht => h (of_decide_eq_true ht)), ite_eq_right h]

/-- Pointwise Bonferroni upper-sandwich bound for `1 - ∑_{r < 2h+2} (-1)^r S_{r+1}`. -/
private theorem bitVal_readOnceCNF_le_bonfUpper {m h : ℕ} (B : Fin m → Finset ι) (x : ι → Bool) :
    let S_layer (r : ℕ) : ℝ :=
      ∑ T ∈ (univ : Finset (Fin m)).powersetCard r, ∏ j ∈ T, monomial ℝ (B j) x
    let Uval : ℝ := 1 - ∑ r ∈ range (2 * h + 2), (-1 : ℝ) ^ r * S_layer (r + 1)
    bitVal ℝ (readOnceCNF B x) ≤ Uval ∧
      Uval - bitVal ℝ (readOnceCNF B x) ≤ S_layer (2 * h + 2) := by
  intro S_layer Uval
  let y : Fin m → Bool := fun j => decide (∀ i ∈ B j, x i = true)
  have hy_bit (j : Fin m) : bitVal ℝ (y j) = monomial ℝ (B j) x :=
    bitVal_decide_forall_eq_monomial (B j) x
  have hUeq : Uval = ∑ a ∈ range (2 * h + 3), (-1 : ℝ) ^ a *
      ∑ T ∈ (univ : Finset (Fin m)).powersetCard a, ∏ j ∈ T, bitVal ℝ (y j) := by
    rw [sum_range_succ']
    simp only [pow_zero, one_mul, powersetCard_zero, sum_singleton, prod_empty, pow_succ', neg_mul,
      sum_neg_distrib, Uval, S_layer, hy_bit, sub_eq_add_neg, add_comm]
  have hdiff : Uval - bitVal ℝ (readOnceCNF B x) =
      if #(univ.filter fun j : Fin m => y j = true) = 0 then 0
      else ((#(univ.filter fun j : Fin m => y j = true) - 1).choose (2 * h + 2) : ℝ) := by
    rw [hUeq, bitVal_readOnceCNF_eq_prod]
    simp_rw [← hy_bit]
    have heven : (-1 : ℝ) ^ (2 * h + 2) = 1 := by
      rw [pow_add, pow_mul]
      norm_num
    simpa only [heven, one_mul] using bonf_sum_sub_prod_one_sub_eq (2 * h + 2) y
  rw [show S_layer (2 * h + 2) =
      ((#(univ.filter fun j : Fin m => y j = true)).choose (2 * h + 2) : ℝ) from by
    simp only [S_layer, ← hy_bit, bitVal]
    exact sum_powersetCard_prod_ite (fun j : Fin m => y j = true) (2 * h + 2)]
  refine ⟨sub_nonneg.mp ?_, ?_⟩
  · rw [hdiff]
    split_ifs <;> positivity
  · rw [hdiff]
    split_ifs
    · exact Nat.cast_nonneg _
    · exact Nat.cast_le.mpr (Nat.choose_le_choose _ (Nat.sub_le _ 1))

/-- `monomial ℝ S x` is nonnegative. -/
private theorem monomial_nonneg (S : Finset ι) (x : ι → Bool) : 0 ≤ monomial ℝ S x := by
  rw [monomial_apply]
  split_ifs <;> norm_num

variable [Fintype ι] [DecidableEq ι]

/-- Expectation of `monomial ℝ S` under the uniform Boolean cube is `2 ^ (-#S)`. -/
private theorem expect_monomial_eq_inv_two_pow (S : Finset ι) :
    𝔼 x : ι → Bool, monomial ℝ S x = (2⁻¹ : ℝ) ^ #S := by
  rw [← expect_ite_forall_mem_eq S (fun _ => true)]
  refine expect_congr rfl fun x _ => ?_
  rw [monomial_apply]
  split_ifs <;> simp_all

/-- Expectation of a Bonferroni layer on pairwise-disjoint blocks. -/
private theorem expect_bonfLayer_le {m : ℕ} {B : Fin m → Finset ι}
    (hdisj : Pairwise fun j₁ j₂ => Disjoint (B j₁) (B j₂)) (r : ℕ) :
    𝔼 x : ι → Bool, ∑ S ∈ (univ : Finset (Fin m)).powersetCard r, ∏ j ∈ S, monomial ℝ (B j) x ≤
      (∑ j : Fin m, (2⁻¹ : ℝ) ^ #(B j)) ^ r / (r.factorial : ℝ) := by
  have hprod (S : Finset (Fin m)) :
      𝔼 x : ι → Bool, ∏ j ∈ S, monomial ℝ (B j) x = ∏ j ∈ S, (2⁻¹ : ℝ) ^ #(B j) := by
    rw [show (fun x => ∏ j ∈ S, monomial ℝ (B j) x) = monomial ℝ (S.biUnion B) from funext fun x =>
      by
      by_cases h : ∀ i ∈ S.biUnion B, x i = true
      · exact (prod_eq_one fun j hj => by
          rw [monomial_apply, ite_eq_left fun i hi => h i (mem_biUnion.mpr ⟨j, hj, hi⟩)]).trans
          (by rw [monomial_apply, ite_eq_left h])
      · rw [monomial_apply, ite_eq_right h]
        simp only [mem_biUnion, not_forall] at h
        obtain ⟨i, ⟨j, hj, hij⟩, hxi⟩ := h
        exact prod_eq_zero hj (by rw [monomial_apply, ite_eq_right fun hall => hxi (hall i hij)]),
      expect_monomial_eq_inv_two_pow, card_biUnion fun j₁ _ j₂ _ hne => hdisj hne,
      ← prod_pow_eq_pow_sum]
  rw [expect_sum_comm, sum_congr rfl fun S _ => hprod S,
    le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _)), mul_comm]
  exact Cslib.ForMathlib.Finset.factorial_mul_sum_powersetCard_prod_le univ
    (fun j => (2⁻¹ : ℝ) ^ #(B j)) (fun _ _ => by positivity) r

/-- Uniform expectation of `readOnceCNF B` for pairwise-disjoint blocks `B` is
`∏ j, (1 - 2 ^ (-#(B j)))`. -/
theorem expect_bitVal_readOnceCNF {m : ℕ} {B : Fin m → Finset ι}
    (hdisj : Pairwise fun j₁ j₂ => Disjoint (B j₁) (B j₂)) :
    𝔼 x : ι → Bool, bitVal ℝ (readOnceCNF B x) = ∏ j : Fin m, (1 - (2⁻¹ : ℝ) ^ #(B j)) := by
  rw [expect_congr rfl fun x _ => bitVal_readOnceCNF_eq_prod B x]
  suffices ∀ S : Finset (Fin m),
      𝔼 x : ι → Bool, ∏ j ∈ S, (1 - monomial ℝ (B j) x) =
        ∏ j ∈ S, (1 - (2⁻¹ : ℝ) ^ #(B j)) from this univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty, Fintype.expect_const]
  | insert a S ha ih =>
    simp_rw [prod_insert ha]
    have hmul := fourierCoeff_mul_of_disjoint (A := B a)
      (f := fun x => 1 - monomial ℝ (B a) x) (g := fun x => ∏ j ∈ S, (1 - monomial ℝ (B j) x))
      (fun i hi x b => congrArg (1 - ·) (monomial_update_of_notMem hi x b))
      (fun i hi x b => prod_congr rfl fun j hj => congrArg (1 - ·)
        (monomial_update_of_notMem
          (disjoint_left.mp (hdisj (show a ≠ j from fun h => ha (h ▸ hj))) hi) x b)) ∅
    simp only [empty_inter, empty_sdiff, fourierCoeff_empty] at hmul
    rw [hmul, ih, expect_sub_distrib, Fintype.expect_const, expect_monomial_eq_inv_two_pow]

/-- **Bonferroni gap sandwich for read-once CNFs** of width at most `w`. -/
theorem isGapSandwiched_readOnceCNF {m w h : ℕ} {B : Fin m → Finset ι}
    (hdisj : Pairwise fun j₁ j₂ => Disjoint (B j₁) (B j₂)) (hw : ∀ j, #(B j) ≤ w) :
    IsGapSandwiched ((2 * h + 2) * w)
      ((∑ j : Fin m, (2⁻¹ : ℝ) ^ #(B j)) ^ (2 * h + 2) / ((2 * h + 2).factorial : ℝ))
      (fun x => bitVal ℝ (readOnceCNF B x)) := by
  let f : Fin m → (ι → Bool) → Bool := fun j x => decide (∀ i ∈ B j, x i = true)
  have hf_eq (j : Fin m) (x : ι → Bool) : bitVal ℝ (f j x) = monomial ℝ (B j) x := by
    convert bitVal_decide_forall_eq_monomial (B j) x
  have hbonf := (isGapSandwiched_or_bonferroni (h := h) f fun j =>
    (funext (hf_eq j) : (fun x => bitVal ℝ (f j x)) = monomial ℝ (B j)) ▸
      monomial_mem_lowDegree (hw j)).not_bool
  rw [show (fun x => bitVal ℝ (!decide (∃ j, f j x = true))) =
      fun x => bitVal ℝ (readOnceCNF B x) from funext fun x => congrArg (bitVal ℝ) <| by
    rw [← Bool.not_not (readOnceCNF B x), not_readOnceCNF_eq_decide_exists]
    exact congrArg (!·) (decide_eq_decide.mpr (exists_congr fun j => decide_eq_true_iff))] at hbonf
  obtain ⟨L, hL, U, hU, hLU, hexp⟩ := hbonf
  refine ⟨L, hL, U, hU, hLU, hexp.trans (by
    simp_rw [hf_eq]
    exact expect_bonfLayer_le hdisj (2 * h + 2))⟩

/-- Support-preserving Bonferroni upper sandwich for `readOnceCNF B`. -/
theorem exists_upperSandwich_readOnceCNF {m w h : ℕ} {B : Fin m → Finset ι}
    (hdisj : Pairwise fun j₁ j₂ => Disjoint (B j₁) (B j₂)) (hw : ∀ j, #(B j) ≤ w) :
    ∃ U ∈ lowDegree ℝ ι ((2 * h + 2) * w),
      (∀ i ∉ univ.biUnion B, ∀ x b, U (update x i b) = U x) ∧
      (∀ x, bitVal ℝ (readOnceCNF B x) ≤ U x) ∧
      𝔼 x, (U x - bitVal ℝ (readOnceCNF B x)) ≤
        (∑ j : Fin m, (2⁻¹ : ℝ) ^ #(B j)) ^ (2 * h + 2) / ((2 * h + 2).factorial : ℝ) := by
  let S_layer (r : ℕ) : (ι → Bool) → ℝ :=
    ∑ T ∈ (univ : Finset (Fin m)).powersetCard r, ∏ j ∈ T, monomial ℝ (B j)
  let U : (ι → Bool) → ℝ := 1 - ∑ r ∈ range (2 * h + 2), (-1 : ℝ) ^ r • S_layer (r + 1)
  have hS_app (r : ℕ) (x : ι → Bool) :
      S_layer r x = ∑ T ∈ (univ : Finset (Fin m)).powersetCard r, ∏ j ∈ T, monomial ℝ (B j) x :=
    (Finset.sum_apply x _ _).trans (sum_congr rfl fun T _ => Finset.prod_apply x T _)
  have hU_app (x : ι → Bool) :
      U x = 1 - ∑ r ∈ range (2 * h + 2), (-1 : ℝ) ^ r * S_layer (r + 1) x := by
    simp only [U, Pi.sub_apply, Pi.one_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hU_deg : U ∈ lowDegree ℝ ι ((2 * h + 2) * w) :=
    Submodule.sub_mem _ (one_mem_lowDegree _) (sum_mem_lowDegree _ fun r hr =>
      Submodule.smul_mem _ _ (sum_mem_lowDegree _ fun T hT => lowDegree_mono
        ((mem_powersetCard.mp hT).2 ▸ Nat.mul_le_mul_right w (Nat.succ_le_of_lt (mem_range.mp hr)))
        (prod_mem_lowDegree T fun j _ => monomial_mem_lowDegree (hw j))))
  have hU_supp : ∀ i ∉ univ.biUnion B, ∀ x b, U (update x i b) = U x := fun i hi x b => by
    simp only [hU_app, hS_app]
    exact congrArg (1 - ·) (sum_congr rfl fun r _ => congrArg (_ * ·) (sum_congr rfl fun T _ =>
      prod_congr rfl fun j _ =>
        monomial_update_of_notMem (fun h => hi (mem_biUnion.mpr ⟨j, mem_univ j, h⟩)) x b))
  exact ⟨U, hU_deg, hU_supp,
    fun x => by simpa only [hU_app, hS_app] using (bitVal_readOnceCNF_le_bonfUpper (h := h) B x).1,
    (expect_le_expect fun x _ => by
      simpa only [hU_app, hS_app] using (bitVal_readOnceCNF_le_bonfUpper (h := h) B x).2).trans
      (expect_bonfLayer_le hdisj (2 * h + 2))⟩

/-- **Read-once CNF fooling under limited independence** via Bonferroni gap sandwiches. -/
theorem fools_readOnceCNF_of_isKWiseIndependent {m w h t : ℕ} {B : Fin m → Finset ι}
    (hdisj : Pairwise fun j₁ j₂ => Disjoint (B j₁) (B j₂)) (hw : ∀ j, #(B j) ≤ w)
    (ht : (2 * h + 2) * w ≤ t) {D : PMF (ι → Bool)} (hD : IsKWiseIndependent t D) :
    Fools D ((∑ j : Fin m, (2⁻¹ : ℝ) ^ #(B j)) ^ (2 * h + 2) / ((2 * h + 2).factorial : ℝ))
      (fun x => bitVal ℝ (readOnceCNF B x)) :=
  let ⟨L, hL, U, hU, hLU, hexp⟩ := isGapSandwiched_readOnceCNF (h := h) hdisj hw
  isSandwiched_iff_forall_fools.mp
    ⟨⟨L, lowDegree_mono ht hL, fun x => (hLU x).1,
        (expect_le_expect fun x _ => by linarith [(hLU x).2]).trans hexp⟩,
      ⟨U, lowDegree_mono ht hU, fun x => (hLU x).2,
        (expect_le_expect fun x _ => by linarith [(hLU x).1]).trans hexp⟩⟩ D hD

/-- Bounded-`λ` Bonferroni step for `fools_readOnceCNF_of_isKWiseIndependent_eps`. -/
private theorem fools_readOnceCNF_of_sum_le {m w t : ℕ} {B : Fin m → Finset ι} {ε : ℝ}
    (hdisj : Pairwise fun j₁ j₂ => Disjoint (B j₁) (B j₂)) (hw : ∀ j, #(B j) ≤ w) (hε : 0 < ε)
    (ht : (4 * ⌈max 0 (Real.logb 2 (2 / ε))⌉₊ + 6) * w ≤ t)
    (hlam : ∑ j : Fin m, (2⁻¹ : ℝ) ^ #(B j) ≤ max 0 (Real.logb 2 (2 / ε)) + 2)
    {D : PMF (ι → Bool)} (hD : IsKWiseIndependent t D) :
    Fools D (ε / 2) (fun x => bitVal ℝ (readOnceCNF B x)) := by
  set lam := ∑ j : Fin m, (2⁻¹ : ℝ) ^ #(B j)
  set M := ⌈max 0 (Real.logb 2 (2 / ε))⌉₊
  have hlam0 : 0 ≤ lam := sum_nonneg fun _ _ => by positivity
  have he2 : Real.exp 2 ≤ (2 : ℝ) ^ (3 : ℝ) := by
    rw [show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num, show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hexp : Real.exp (2 * lam) ≤ (2 : ℝ) ^ (3 * lam) := by
    rw [show Real.exp (2 * lam) = (Real.exp 2) ^ lam by
        rw [Real.rpow_def_of_pos (Real.exp_pos 2), Real.log_exp],
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) 3 lam]
    exact Real.rpow_le_rpow (Real.exp_pos 2).le he2 hlam0
  have hK : 3 * lam + Real.logb 2 (2 / ε) ≤ ((2 * (2 * M + 2) + 2 : ℕ) : ℝ) := by
    cast_linarith [Nat.le_ceil (max 0 (Real.logb 2 (2 / ε))),
      le_max_right (0 : ℝ) (Real.logb 2 (2 / ε)), hlam]
  set k := 2 * (2 * M + 2) + 2
  have hfact : lam ^ k / (k.factorial : ℝ) ≤ Real.exp (2 * lam) * (2⁻¹ : ℝ) ^ k := by
    simpa only [div_mul_eq_mul_div, ← mul_pow, mul_right_comm _ lam,
      mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul] using
      mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp (2 * lam) (by linarith) k)
        (by positivity : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ k)
  refine (fools_readOnceCNF_of_isKWiseIndependent (h := 2 * M + 2) hdisj hw
    ((show (2 * (2 * M + 2) + 2) * w = (4 * M + 6) * w by ring) ▸ ht) hD).mono (hfact.trans ?_)
  have hpow : Real.exp (2 * lam) * (2⁻¹ : ℝ) ^ (2 * (2 * M + 2) + 2) ≤
      (2 : ℝ) ^ (3 * lam - ((2 * (2 * M + 2) + 2 : ℕ) : ℝ)) := by
    rw [inv_pow, ← Real.rpow_natCast, sub_eq_add_neg, Real.rpow_add (by norm_num),
      Real.rpow_neg (by norm_num)]
    exact mul_le_mul_of_nonneg_right hexp (by positivity)
  exact (hpow.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (show 3 * lam - ((2 * (2 * M + 2) + 2 : ℕ) : ℝ) ≤ -Real.logb 2 (2 / ε) by linarith))).trans_eq
    (by rw [Real.rpow_neg (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity), inv_div])

/-- **Read-once CNF fooling in `ε`-form** (Meka 2017, Theorem 3.8, for all-negative read-once CNFs
`readOnceCNF B`; general read-once CNFs reduce to this form by flipping negated variables, which
preserves `t`-wise independence): `t = (4 * ⌈max 0 (logb 2 (2 / ε))⌉₊ + 6) * w` suffices
independently of the clause count `m` and of `∑ j, 2 ^ (-#(B j))`. -/
theorem fools_readOnceCNF_of_isKWiseIndependent_eps {m w t : ℕ} {B : Fin m → Finset ι} {ε : ℝ}
    (hdisj : Pairwise fun j₁ j₂ => Disjoint (B j₁) (B j₂)) (hw : ∀ j, #(B j) ≤ w) (hε : 0 < ε)
    (ht : (4 * ⌈max 0 (Real.logb 2 (2 / ε))⌉₊ + 6) * w ≤ t)
    {D : PMF (ι → Bool)} (hD : IsKWiseIndependent t D) :
    Fools D ε (fun x => bitVal ℝ (readOnceCNF B x)) := by
  set L := max 0 (Real.logb 2 (2 / ε))
  by_cases hlam : ∑ j : Fin m, (2⁻¹ : ℝ) ^ #(B j) ≤ L + 1
  · exact (fools_readOnceCNF_of_sum_le hdisj hw hε ht (by linarith) hD).mono (by linarith)
  · let pref (k : ℕ) : ℝ := ∑ j ∈ range k, if h : j < m then (2⁻¹ : ℝ) ^ #(B ⟨j, h⟩) else 0
    have hpref {k' : ℕ} (hk' : k' ≤ m) :
        ∑ j : Fin k', (2⁻¹ : ℝ) ^ #(B ⟨j.val, lt_of_lt_of_le j.isLt hk'⟩) = pref k' := by
      dsimp only [pref]
      rw [← Fin.sum_univ_eq_sum_range]
      exact sum_congr rfl fun j _ => by simp only [dite_eq_left (lt_of_lt_of_le j.isLt hk')]
    have hpm : L + 1 ≤ pref m := by linarith [hpref le_rfl]
    have hex : ∃ k, L + 1 ≤ pref k := ⟨m, hpm⟩
    let k := Nat.find hex
    have hk_le : k ≤ m := Nat.find_min' hex hpm
    have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 => by
      have := Nat.find_spec hex
      simp only [k, hk0, pref, range_zero, sum_empty] at this
      linarith [le_max_left (0 : ℝ) (Real.logb 2 (2 / ε))]
    let B' : Fin k → Finset ι := fun j => B ⟨j.val, lt_of_lt_of_le j.isLt hk_le⟩
    have hsumB' : ∑ j : Fin k, (2⁻¹ : ℝ) ^ #(B' j) = pref k := hpref hk_le
    have hlam'_hi : ∑ j : Fin k, (2⁻¹ : ℝ) ^ #(B' j) ≤ L + 2 := by
      have hprev : pref (k - 1) < L + 1 := not_le.mp (Nat.find_min hex (Nat.sub_lt hk_pos one_pos))
      rw [hsumB', show k = (k - 1) + 1 by omega]
      dsimp only [pref] at hprev ⊢
      rw [sum_range_succ, dite_eq_left (by omega)]
      linarith [pow_le_one₀ (a := (2⁻¹ : ℝ)) (n := #(B ⟨k - 1, by omega⟩))
        (by norm_num) (by norm_num)]
    have hd' : Pairwise fun j₁ j₂ => Disjoint (B' j₁) (B' j₂) :=
      fun _ _ hne => hdisj fun h => hne (Fin.ext (Fin.mk.inj h))
    have hf' := fools_readOnceCNF_of_sum_le hd' (fun j => hw _) hε ht hlam'_hi hD
    have hexp_le : 𝔼 x, bitVal ℝ (readOnceCNF B' x) ≤ ε / 2 := by
      rw [expect_bitVal_readOnceCNF hd']
      have h1 : ∏ j : Fin k, (1 - (2⁻¹ : ℝ) ^ #(B' j)) ≤
          Real.exp (-∑ j : Fin k, (2⁻¹ : ℝ) ^ #(B' j)) := by
        rw [← sum_neg_distrib, Real.exp_sum]
        gcongr with j _
        · exact fun j _ => sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
        · linarith [Real.add_one_le_exp (-((2⁻¹ : ℝ) ^ #(B' j)))]
      have hl2 : Real.log 2 ≤ 1 :=
        (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])
      have h2 : Real.exp (-∑ j : Fin k, (2⁻¹ : ℝ) ^ #(B' j)) ≤ (2 : ℝ) ^ (-Real.logb 2 (2 / ε)) :=
        (Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) _).symm ▸ Real.exp_le_exp.mpr (by
          nlinarith [hsumB'.symm ▸ Nat.find_spec hex, le_max_left (0 : ℝ) (Real.logb 2 (2 / ε)),
            le_max_right (0 : ℝ) (Real.logb 2 (2 / ε)), Real.log_pos (by norm_num : (1 : ℝ) < 2)])
      exact (h1.trans h2).trans_eq (by
        rw [Real.rpow_neg (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
          inv_div])
    have hnn (b : Bool) : (0 : ℝ) ≤ bitVal ℝ b := by cases b <;> norm_num
    have hpt (x : ι → Bool) : bitVal ℝ (readOnceCNF B x) ≤ bitVal ℝ (readOnceCNF B' x) := by
      cases hB : readOnceCNF B x
      · exact (bitVal_false (R := ℝ)).symm ▸ hnn _
      · rw [bitVal_true, (readOnceCNF_eq_true_iff B' x).mpr fun j =>
          (readOnceCNF_eq_true_iff B x).mp hB _, bitVal_true]
    rw [Fools, abs_le] at hf' ⊢
    have hD_le : ∑ x, (D x).toReal * bitVal ℝ (readOnceCNF B x) ≤
        ∑ x, (D x).toReal * bitVal ℝ (readOnceCNF B' x) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) ENNReal.toReal_nonneg
    have hD0 : 0 ≤ ∑ x, (D x).toReal * bitVal ℝ (readOnceCNF B x) :=
      sum_nonneg fun x _ => mul_nonneg ENNReal.toReal_nonneg (hnn _)
    constructor <;> linarith [expect_le_expect (s := univ) fun x _ => hpt x,
      expect_nonneg (s := univ) fun x _ => hnn (readOnceCNF B x)]

end ReadOnceCNF

/-! ### Embedding pullback for `k`-wise independence -/

/-- Pulling back a `k`-wise independent distribution along an embedding `e : κ ↪ ι` preserves
`k`-wise independence. -/
theorem IsKWiseIndependent.map_comp_embedding {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {k : ℕ} {D : PMF (ι → Bool)} (hD : IsKWiseIndependent k D)
    (e : κ ↪ ι) : IsKWiseIndependent k (D.map fun x => x ∘ e) := fun S hS hSk =>
  bias_map_comp_embedding D e S ▸ hD _ hS.map (by simpa only [card_map] using hSk)

/-! ### Equi-partition families and design tribes -/

/-- A family of `numParts` equi-partitions of `ι` into `numBlocks` blocks of size `width`
(Meka 2017, Definition 2.1). -/
structure EquiPartitionFamily (ι : Type*) where
  /-- Number of partitions `u`. -/
  numParts : ℕ
  /-- Number of blocks `v` per partition. -/
  numBlocks : ℕ
  /-- Common block size `w`. -/
  width : ℕ
  /-- The `j`-th block of the `α`-th partition. -/
  block : Fin numParts → Fin numBlocks → Finset ι
  /-- Every block has cardinality `width`. -/
  card_block : ∀ α j, #(block α j) = width
  /-- Distinct blocks in the same partition are disjoint. -/
  disjoint_block : ∀ α, Pairwise fun j₁ j₂ => Disjoint (block α j₁) (block α j₂)
  /-- Each partition covers `ι`. -/
  cover : ∀ α (i : ι), ∃ j, i ∈ block α j

namespace EquiPartitionFamily

variable {ι : Type*} (P : EquiPartitionFamily ι)

attribute [simp, scoped grind =] card_block

/-- If `0 < P.numParts`, then `Fintype.card ι = P.numBlocks * P.width`. -/
theorem card_eq_mul_of_pos [Fintype ι] (hpos : 0 < P.numParts) :
    Fintype.card ι = P.numBlocks * P.width := by
  classical
  let α₀ : Fin P.numParts := ⟨0, hpos⟩
  rw [← card_univ, ← show (univ : Finset (Fin P.numBlocks)).biUnion (P.block α₀) = univ from
      ext fun i => by simpa only [mem_biUnion, mem_univ, true_and, iff_true] using P.cover α₀ i,
    card_biUnion fun j₁ _ j₂ _ hne => P.disjoint_block α₀ hne]
  simp only [P.card_block, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-- The Tribes DNF of partition `α` (Meka 2017, Definition 2.1). -/
@[expose] def partitionTribes (α : Fin P.numParts) (x : ι → Bool) : Bool :=
  decide (∃ j : Fin P.numBlocks, ∀ i ∈ P.block α j, x i = true)

/-- The design-tribes conjunction `f_P = ∧_α partitionTribes α` (Meka 2017, Definition 2.1). -/
@[expose] def designTribes (x : ι → Bool) : Bool :=
  decide (∀ α : Fin P.numParts, P.partitionTribes α x = true)

/-- Single-partition miss probability `θ = (1 - 2 ^ (-w)) ^ v`. -/
@[expose] noncomputable def missProb : ℝ := (1 - (2⁻¹ : ℝ) ^ P.width) ^ P.numBlocks

/-- Idealized independent bias `(1 - (1 - 2 ^ (-w)) ^ v) ^ u` (Meka 2017, Section 2). -/
@[expose] noncomputable def targetBias : ℝ := (1 - P.missProb) ^ P.numParts

/-- Characterization of `P.partitionTribes α x = true`. -/
@[simp, scoped grind =]
theorem partitionTribes_eq_true_iff (α : Fin P.numParts) (x : ι → Bool) :
    P.partitionTribes α x = true ↔ ∃ j : Fin P.numBlocks, ∀ i ∈ P.block α j, x i = true :=
  decide_eq_true_iff

/-- Characterization of `P.designTribes x = true`. -/
@[simp, scoped grind =]
theorem designTribes_eq_true_iff (x : ι → Bool) :
    P.designTribes x = true ↔ ∀ α : Fin P.numParts, P.partitionTribes α x = true :=
  decide_eq_true_iff

/-- Every single-partition Tribes function is monotone. -/
theorem monotone_partitionTribes (α : Fin P.numParts) : Monotone (P.partitionTribes α) :=
  fun _ _ hxy => Bool.le_iff_imp.mpr fun hx =>
    let ⟨j, hj⟩ := (P.partitionTribes_eq_true_iff α _).mp hx
    (P.partitionTribes_eq_true_iff α _).mpr ⟨j, fun i hi => Bool.le_iff_imp.mp (hxy i) (hj i hi)⟩

/-- `P.designTribes` is monotone. -/
theorem monotone_designTribes : Monotone P.designTribes :=
  fun _ _ hxy => Bool.le_iff_imp.mpr fun hx =>
    (P.designTribes_eq_true_iff _).mpr fun α =>
      Bool.le_iff_imp.mp (P.monotone_partitionTribes α hxy)
        ((P.designTribes_eq_true_iff _).mp hx α)

/-- `0 ≤ P.missProb` and `P.missProb ≤ 1`. -/
theorem missProb_mem_Icc : 0 ≤ P.missProb ∧ P.missProb ≤ 1 := by
  have h1 : (2⁻¹ : ℝ) ^ P.width ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  exact ⟨pow_nonneg (by linarith) _, pow_le_one₀ (by linarith) (sub_le_self _ (by positivity))⟩

variable [DecidableEq ι]

/-- `P` is a `d`-design if blocks of distinct partitions overlap in at most `width - d` coordinates
(Meka 2017, Definition 2.2). -/
@[expose] def IsDesign (d : ℕ) : Prop :=
  ∀ ⦃α β : Fin P.numParts⦄, α ≠ β → ∀ i j : Fin P.numBlocks,
    #(P.block α i ∩ P.block β j) ≤ P.width - d

/-- Monotonicity of `IsDesign` in decreasing `d`. -/
theorem IsDesign.mono {d₁ d₂ : ℕ} (h : P.IsDesign d₂) (hd : d₁ ≤ d₂) : P.IsDesign d₁ :=
  fun _ _ hne i j => (h hne i j).trans (Nat.sub_le_sub_left hd P.width)

/-- Division-free `(q, τ)`-load balancing (Meka 2017, Definition 2.4). -/
@[expose] def IsLoadBalancing (q : ℕ) (τ : ℝ) : Prop :=
  ∀ Q : Finset ι, #Q ≤ q → ∀ j : Fin P.numBlocks,
    (P.numBlocks : ℝ) *
        (∑ α : Fin P.numParts,
          if ¬ Disjoint Q (P.block α j) then (2 : ℝ) ^ #(Q ∩ P.block α j) else 0) ≤
      (P.numParts : ℝ) * (τ * (q : ℝ))

/-- Monotonicity of `IsLoadBalancing` in increasing `τ`. -/
theorem IsLoadBalancing.mono {q : ℕ} {τ₁ τ₂ : ℝ} (h : P.IsLoadBalancing q τ₁) (hτ : τ₁ ≤ τ₂) :
    P.IsLoadBalancing q τ₂ :=
  fun Q hQ j => (h Q hQ j).trans (by gcongr)

/-- Expectation-form characterization of `IsLoadBalancing` (Meka 2017, Definition 2.4). -/
theorem isLoadBalancing_iff_expect {q : ℕ} {τ : ℝ} (hu : 0 < P.numParts) :
    P.IsLoadBalancing q τ ↔
      ∀ Q : Finset ι, #Q ≤ q → ∀ j : Fin P.numBlocks,
        (𝔼 α : Fin P.numParts,
          if ¬ Disjoint Q (P.block α j) then (2 : ℝ) ^ #(Q ∩ P.block α j) else 0) ≤
          τ * ((q : ℝ) / P.numBlocks) :=
  forall₃_congr fun Q _ j => by
    have hv : 0 < P.numBlocks := Nat.zero_lt_of_lt j.isLt
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, mul_div_assoc',
      div_le_div_iff₀ (Nat.cast_pos.mpr hu) (Nat.cast_pos.mpr hv)]
    constructor <;> intro h <;> linarith

/-- At most `#Q` blocks of any partition `β` intersect a set `Q`. -/
theorem card_blocks_not_disjoint_le (β : Fin P.numParts) (Q : Finset ι) :
    #((univ : Finset (Fin P.numBlocks)).filter fun j => ¬ Disjoint Q (P.block β j)) ≤ #Q := by
  let H := (univ : Finset (Fin P.numBlocks)).filter fun j => ¬ Disjoint Q (P.block β j)
  choose f hfQ hfB using fun j (hj : j ∈ H) => not_disjoint_iff.mp (mem_filter.mp hj).2
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective
    (fun j : H => (⟨f j.val j.property, hfQ j.val j.property⟩ : Q)) fun a b h => by
      have heq : f a.val a.property = f b.val b.property := congrArg Subtype.val h
      exact Subtype.ext (by_contra fun hne => disjoint_left.mp (P.disjoint_block β hne)
        (hfB a.val a.property) (heq ▸ hfB b.val b.property))

/-! ### Bias of design tribes (uniform and `t`-wise independent) -/

/-- Ordered-pair overlap sum bound for a subset `I` of partitions in a `d_des`-design. -/
theorem sum_overlap_le_of_isDesign {d_des : ℕ} (hdes : P.IsDesign d_des)
    (I : Finset (Fin P.numParts)) :
    let J : Finset (Fin P.numParts × Fin P.numBlocks) := I ×ˢ univ
    ∑ p ∈ J, ∑ q ∈ (J.erase p).filter (fun q => ¬ Disjoint (P.block p.1 p.2) (P.block q.1 q.2)),
        (2⁻¹ : ℝ) ^ #(P.block p.1 p.2 ∪ P.block q.1 q.2) ≤
      ((#I : ℝ) ^ 2 * P.numBlocks * P.width) * (2⁻¹ : ℝ) ^ (P.width + d_des) := by
  intro J
  have hinner (p : Fin P.numParts × Fin P.numBlocks) :
      ∑ q ∈ (J.erase p).filter (fun q => ¬ Disjoint (P.block p.1 p.2) (P.block q.1 q.2)),
        (2⁻¹ : ℝ) ^ #(P.block p.1 p.2 ∪ P.block q.1 q.2) ≤
        (#I : ℝ) * P.width * (2⁻¹ : ℝ) ^ (P.width + d_des) := by
    have hsub : (J.erase p).filter (fun q => ¬ Disjoint (P.block p.1 p.2) (P.block q.1 q.2)) ⊆
        ((I.erase p.1) ×ˢ (univ : Finset (Fin P.numBlocks))).filter
          (fun q => ¬ Disjoint (P.block p.1 p.2) (P.block q.1 q.2)) := fun q hq => by
      obtain ⟨hqe, hnd⟩ := mem_filter.mp hq
      obtain ⟨hqne, hqJ⟩ := mem_erase.mp hqe
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_erase.mpr ⟨fun h => hnd
        (by simpa only [h] using P.disjoint_block p.1 fun h2 => hqne (Prod.ext h h2.symm)),
        (mem_product.mp hqJ).1⟩, mem_univ _⟩, hnd⟩
    have hle1 :
        ∑ q ∈ (J.erase p).filter (fun q => ¬ Disjoint (P.block p.1 p.2) (P.block q.1 q.2)),
          (2⁻¹ : ℝ) ^ #(P.block p.1 p.2 ∪ P.block q.1 q.2) ≤
        ∑ β ∈ I.erase p.1, ∑ j ∈ (univ : Finset (Fin P.numBlocks)).filter
            (fun j => ¬ Disjoint (P.block p.1 p.2) (P.block β j)),
            (2⁻¹ : ℝ) ^ #(P.block p.1 p.2 ∪ P.block β j) :=
      (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg (by norm_num) _).trans_eq <| by
        simp_rw [sum_filter]
        rw [Finset.sum_product]
    refine hle1.trans ((sum_le_sum (g := fun _ => (P.width : ℝ) * (2⁻¹ : ℝ) ^ (P.width + d_des))
      fun β hβ => (sum_le_sum fun j hj => by
        have hinter := hdes (mem_erase.mp hβ).1.symm p.2 j
        by_cases hdw : d_des ≤ P.width
        · exact pow_le_pow_of_le_one (m := P.width + d_des) (by norm_num) (by norm_num) (by
            have hu := card_union_add_card_inter (P.block p.1 p.2) (P.block β j)
            rw [P.card_block, P.card_block] at hu
            omega)
        · exact absurd (disjoint_iff_inter_eq_empty.mpr
            (card_eq_zero.mp (Nat.eq_zero_of_le_zero (by omega)))) (mem_filter.mp hj).2).trans (by
        rw [sum_const, nsmul_eq_mul]
        gcongr
        exact (P.card_blocks_not_disjoint_le β (P.block p.1 p.2)).trans_eq
          (P.card_block p.1 p.2))).trans
      (by
        rw [sum_const, nsmul_eq_mul, ← mul_assoc]
        gcongr
        exact erase_subset _ _))
  exact (sum_le_sum fun p _ => hinner p).trans_eq <| by
    rw [sum_const, nsmul_eq_mul, card_product, card_univ, Fintype.card_fin, Nat.cast_mul]
    ring

variable [Fintype ι]

omit [DecidableEq ι] [Fintype ι] in
/-- When `P.width = 0`, every block is empty and `∏ α ∈ I, (1 - bitVal (partitionTribes α x))`
equals `P.missProb ^ #I` pointwise. -/
private theorem prod_one_sub_partitionTribes_of_width_zero (hw0 : P.width = 0)
    (I : Finset (Fin P.numParts)) (x : ι → Bool) :
    ∏ α ∈ I, (1 - bitVal ℝ (P.partitionTribes α x)) = P.missProb ^ #I := by
  rcases Nat.eq_zero_or_pos P.numBlocks with hv0 | hvpos
  · simp [missProb, hv0, partitionTribes]
  · have hpt (α : Fin P.numParts) : P.partitionTribes α x = true :=
      (P.partitionTribes_eq_true_iff α x).mpr ⟨⟨0, hvpos⟩, fun i hi =>
        absurd (card_eq_zero.mp (hw0 ▸ P.card_block α ⟨0, hvpos⟩) ▸ hi) (notMem_empty i)⟩
    simp [missProb, hw0, zero_pow hvpos.ne', hpt]

/-- Janson and Harris bounds for the joint miss probability on a subset `I` of partitions
(Meka 2017, Lemma 4.1). -/
theorem janson_designTribes_miss_bounds {d_des : ℕ} (hdes : P.IsDesign d_des)
    (I : Finset (Fin P.numParts)) :
    P.missProb ^ #I ≤ 𝔼 x : ι → Bool, ∏ α ∈ I, (1 - bitVal ℝ (P.partitionTribes α x)) ∧
    𝔼 x : ι → Bool, ∏ α ∈ I, (1 - bitVal ℝ (P.partitionTribes α x)) ≤
      Real.exp (((#I : ℝ) ^ 2 * P.numBlocks * P.width) * (2⁻¹ : ℝ) ^ (P.width + d_des)) *
        P.missProb ^ #I := by
  rcases Nat.eq_zero_or_pos P.width with hw0 | hw
  · simp_rw [P.prod_one_sub_partitionTribes_of_width_zero hw0 I]
    rw [Fintype.expect_const]
    exact ⟨le_rfl, le_mul_of_one_le_left (pow_nonneg P.missProb_mem_Icc.1 _)
      (Real.one_le_exp (by positivity))⟩
  let J : Finset (Fin P.numParts × Fin P.numBlocks) := I ×ˢ univ
  let S : Fin P.numParts × Fin P.numBlocks → Finset ι := fun p => P.block p.1 p.2
  have hprod_eq (x : ι → Bool) :
      ∏ α ∈ I, (1 - bitVal ℝ (P.partitionTribes α x)) = ∏ p ∈ J, (1 - monomial ℝ (S p) x) := by
    rw [Finset.prod_product]
    refine prod_congr rfl fun α _ => ?_
    by_cases h : P.partitionTribes α x = true
    · obtain ⟨j, hj⟩ := (P.partitionTribes_eq_true_iff α x).mp h
      rw [h, bitVal_true, sub_self]
      exact (prod_eq_zero (mem_univ j) (by rw [monomial_apply, ite_eq_left hj, sub_self])).symm
    · rw [Bool.eq_false_iff.mpr h, bitVal_false, sub_zero]
      exact (prod_eq_one fun j _ => by
        rw [monomial_apply,
          ite_eq_right fun hall => h ((P.partitionTribes_eq_true_iff α x).mpr ⟨j, hall⟩),
          sub_zero]).symm
  have hjan := prod_le_expect_prod_one_sub_monomial_le J S (γ := 1 / 2) (by norm_num) fun p _ => by
    rw [show #(S p) = P.width from P.card_block p.1 p.2]
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hw).trans_eq (by norm_num)
  have hmiss : ∏ p ∈ J, (1 - (2⁻¹ : ℝ) ^ #(S p)) = P.missProb ^ #I := by
    simp only [J, S, P.card_block, prod_const, card_product, card_univ, Fintype.card_fin, missProb]
    rw [← pow_mul, mul_comm, pow_mul]
  rw [expect_congr rfl fun x _ => hprod_eq x]
  refine ⟨hmiss ▸ hjan.1, hjan.2.trans ?_⟩
  rw [hmiss, mul_comm (P.missProb ^ #I), show (2 : ℝ) * (1 - 1 / 2) = 1 by norm_num, div_one]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (P.sum_overlap_le_of_isDesign hdes I))
    (pow_nonneg P.missProb_mem_Icc.1 _)

/-- Elementary binomial partial-sum bound `∑_{a < d} C(u, a) * θ^a ≤ (1 + θ)^u` for `0 ≤ θ`. -/
private theorem sum_choose_mul_pow_le_one_add_pow (u d : ℕ) {θ : ℝ} (hθ0 : 0 ≤ θ) :
    ∑ a ∈ range d, (u.choose a : ℝ) * θ ^ a ≤ (1 + θ) ^ u := by
  rw [add_comm, add_pow, ← sum_subset (range_mono (min_le_left d (u + 1))) fun a ha ha' => by
    simp only [mem_range, not_lt, min_le_iff] at ha ha'
    simp [Nat.choose_eq_zero_of_lt (by omega : u < a)]]
  exact (sum_le_sum_of_subset_of_nonneg (range_mono (min_le_right d (u + 1)))
    fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hθ0 _)).trans_eq
    (sum_congr rfl fun _ _ => by ring)

/-- Moment-level bound comparing `𝔼_D[S_a(1 - partitionTribes)]` to `C(u, a) * missProb ^ a`. -/
private theorem abs_expect_symm_partitionMiss_sub_le {d_des d_trunc a : ℕ} {ε_sub : ℝ}
    (hdes : P.IsDesign d_des) (ha : a ≤ d_trunc) {D : PMF (ι → Bool)}
    (hfools : ∀ I : Finset (Fin P.numParts), #I ≤ d_trunc →
      |∑ x, (D x).toReal * (∏ α ∈ I, (1 - bitVal ℝ (P.partitionTribes α x))) -
        𝔼 x, ∏ α ∈ I, (1 - bitVal ℝ (P.partitionTribes α x))| ≤ ε_sub) :
    let γ := Real.exp (((d_trunc : ℝ) ^ 2 * P.numBlocks * P.width) *
      (2⁻¹ : ℝ) ^ (P.width + d_des))
    |∑ x, (D x).toReal * (∑ I ∈ (univ : Finset (Fin P.numParts)).powersetCard a,
        ∏ α ∈ I, (1 - bitVal ℝ (P.partitionTribes α x))) -
        (P.numParts.choose a : ℝ) * P.missProb ^ a| ≤
      (P.numParts.choose a : ℝ) * ((γ - 1) * P.missProb ^ a + ε_sub) := by
  intro γ
  let m I x := ∏ α ∈ I, (1 - bitVal ℝ (P.partitionTribes α x))
  let S := (univ : Finset (Fin P.numParts)).powersetCard a
  rw [show ∑ x, (D x).toReal * (∑ I ∈ S, m I x) - (P.numParts.choose a : ℝ) * P.missProb ^ a =
      ∑ I ∈ S, ((∑ x, (D x).toReal * m I x) - P.missProb ^ a)
      from by sum_ring [S, card_powersetCard, card_univ, Fintype.card_fin]]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (g := fun _ => (γ - 1) * P.missProb ^ a + ε_sub) fun I hI => ?_).trans_eq
    (by sum_ring [S, card_powersetCard, card_univ, Fintype.card_fin]))
  have hcard : #I = a := (mem_powersetCard.mp hI).2
  have hj := hcard ▸ P.janson_designTribes_miss_bounds hdes I
  have hγa : Real.exp (((a : ℝ) ^ 2 * P.numBlocks * P.width) * (2⁻¹ : ℝ) ^ (P.width + d_des)) ≤
      γ := Real.exp_le_exp.mpr (by gcongr)
  nlinarith [hfools I (hcard.le.trans ha), abs_of_nonneg (sub_nonneg.mpr hj.1),
    pow_nonneg P.missProb_mem_Icc.1 a, abs_sub_le (∑ x, (D x).toReal * m I x) (𝔼 x, m I x)
      (P.missProb ^ a)]

/-- Truncated Bonferroni error under a distribution `D` for `P.designTribes`. -/
private theorem abs_expect_designTribes_sub_bonf_le (d_trunc : ℕ) (D : PMF (ι → Bool)) :
    let Sa (a : ℕ) (x : ι → Bool) : ℝ :=
      ∑ I ∈ (univ : Finset (Fin P.numParts)).powersetCard a,
        ∏ α ∈ I, (1 - bitVal ℝ (P.partitionTribes α x))
    |∑ x, (D x).toReal * bitVal ℝ (P.designTribes x) -
        ∑ a ∈ range d_trunc, (-1 : ℝ) ^ a * ∑ x, (D x).toReal * Sa a x| ≤
      ∑ x, (D x).toReal * Sa d_trunc x := by
  intro Sa
  rw [show ∑ x, (D x).toReal * bitVal ℝ (P.designTribes x) -
      ∑ a ∈ range d_trunc, (-1 : ℝ) ^ a * ∑ x, (D x).toReal * Sa a x =
      ∑ x, (D x).toReal * (bitVal ℝ (P.designTribes x) -
        ∑ a ∈ range d_trunc, (-1 : ℝ) ^ a * Sa a x) from by sum_ring]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ =>
    (abs_mul ..).trans_le ((abs_of_nonneg ENNReal.toReal_nonneg).symm ▸
      mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg))
  rw [show bitVal ℝ (P.designTribes x) =
      ∏ α : Fin P.numParts, (1 - bitVal ℝ (!P.partitionTribes α x)) from by
    by_cases h : P.designTribes x = true
    · simp [h, (P.designTribes_eq_true_iff x).mp h]
    · obtain ⟨α, hα⟩ := not_forall.mp (mt (P.designTribes_eq_true_iff x).mpr h)
      exact (by simp [Bool.eq_false_iff.mpr h] : bitVal ℝ (P.designTribes x) = 0).trans
        (prod_eq_zero (mem_univ α) (by simp [Bool.eq_false_iff.mpr hα])).symm]
  simpa only [Sa, show ∀ b : Bool, 1 - bitVal ℝ b = bitVal ℝ (!b) from fun b => by
    cases b <;> norm_num] using abs_prod_one_sub_sub_bonf_le (fun α => !P.partitionTribes α x)

/-- Abstract bias bound for `P.designTribes` under any distribution `D` that `ε_sub`-fools every
conjunction of at most `d_trunc` partition misses. -/
theorem abs_bias_designTribes_pmf_le_of_fools {d_des d_trunc : ℕ} {ε_sub : ℝ}
    (hdes : P.IsDesign d_des) {D : PMF (ι → Bool)}
    (hfools : ∀ I : Finset (Fin P.numParts), #I ≤ d_trunc →
      |∑ x, (D x).toReal * (∏ α ∈ I, (1 - bitVal ℝ (P.partitionTribes α x))) -
        𝔼 x, ∏ α ∈ I, (1 - bitVal ℝ (P.partitionTribes α x))| ≤ ε_sub) :
    let γ := Real.exp (((d_trunc : ℝ) ^ 2 * P.numBlocks * P.width) *
      (2⁻¹ : ℝ) ^ (P.width + d_des))
    |∑ x, (D x).toReal * bitVal ℝ (P.designTribes x) - P.targetBias| ≤
      (γ + 1) * (P.numParts.choose d_trunc : ℝ) * P.missProb ^ d_trunc +
        (γ - 1) * (1 + P.missProb) ^ P.numParts +
        ((P.numParts + 1 : ℕ) : ℝ) ^ d_trunc * ε_sub := by
  intro γ
  let Sa a x := ∑ I ∈ (univ : Finset (Fin P.numParts)).powersetCard a,
    ∏ α ∈ I, (1 - bitVal ℝ (P.partitionTribes α x))
  let B := ∑ a ∈ range d_trunc, (-1 : ℝ) ^ a * ∑ x, (D x).toReal * Sa a x
  let C := ∑ a ∈ range d_trunc, (-1 : ℝ) ^ a * (P.numParts.choose a : ℝ) * P.missProb ^ a
  have hSa_b (a : ℕ) (ha : a ≤ d_trunc) := P.abs_expect_symm_partitionMiss_sub_le hdes ha hfools
  have hsum_diff : |B - C| ≤ (γ - 1) * (∑ a ∈ range d_trunc, (P.numParts.choose a : ℝ) *
      P.missProb ^ a) + (∑ a ∈ range d_trunc, (P.numParts.choose a : ℝ)) * ε_sub :=
    (show B - C = ∑ a ∈ range d_trunc, (-1 : ℝ) ^ a * ((∑ x, (D x).toReal * Sa a x) -
        (P.numParts.choose a : ℝ) * P.missProb ^ a) from by sum_ring [B, C]) ▸
      ((abs_sum_le_sum_abs _ _).trans (sum_le_sum
        (g := fun a => (P.numParts.choose a : ℝ) * ((γ - 1) * P.missProb ^ a + ε_sub)) fun a ha =>
        ((abs_mul ((-1 : ℝ) ^ a) _).trans (by simp [Sa])).trans_le
          (hSa_b a (Nat.le_of_lt (mem_range.mp ha))))).trans_eq (by sum_ring)
  have hSd_le : _ ≤ (P.numParts.choose d_trunc : ℝ) * ((γ - 1) * P.missProb ^ d_trunc + ε_sub) :=
    (abs_le.mp (hSa_b d_trunc le_rfl)).2
  have hγ1 : 1 ≤ γ := Real.one_le_exp (by positivity)
  have hcs : (∑ a ∈ range d_trunc, (P.numParts.choose a : ℝ)) + (P.numParts.choose d_trunc : ℝ) ≤
      ((P.numParts + 1 : ℕ) : ℝ) ^ d_trunc := sum_range_succ (fun a => (P.numParts.choose a : ℝ))
    d_trunc ▸ by exact_mod_cast Cslib.sum_range_choose_le_add_one_pow P.numParts d_trunc
  rw [targetBias]
  nlinarith [P.abs_expect_designTribes_sub_bonf_le d_trunc D, hsum_diff,
    (abs_sub_comm ..).trans_le (abs_one_sub_pow_sub_bonf_le P.numParts d_trunc
      P.missProb_mem_Icc.1 P.missProb_mem_Icc.2), hSd_le,
    mul_le_mul_of_nonneg_left (sum_choose_mul_pow_le_one_add_pow P.numParts d_trunc
      P.missProb_mem_Icc.1) (sub_nonneg.mpr hγ1),
    mul_le_mul_of_nonneg_right hcs ((abs_nonneg _).trans (hfools ∅ (Nat.zero_le _))),
    abs_sub_le (∑ x, (D x).toReal * bitVal ℝ (P.designTribes x)) B ((1 - P.missProb) ^ P.numParts),
    abs_sub_le B C ((1 - P.missProb) ^ P.numParts)]

/-- **Uniform bias of design tribes** (non-asymptotic `d`-design form of Meka 2017, Theorem 2.3;
Meka states Theorem 2.3 for `(d, k, δ)`-designs, while the `d`-design specialization here suffices
for Meka's Section 7.1 construction). -/
theorem abs_bias_designTribes_le {d_des d_trunc : ℕ} (hdes : P.IsDesign d_des) :
    let γ := Real.exp (((d_trunc : ℝ) ^ 2 * P.numBlocks * P.width) *
      (2⁻¹ : ℝ) ^ (P.width + d_des))
    |𝔼 x : ι → Bool, bitVal ℝ (P.designTribes x) - P.targetBias| ≤
      (γ + 1) * (P.numParts.choose d_trunc : ℝ) * P.missProb ^ d_trunc +
        (γ - 1) * (1 + P.missProb) ^ P.numParts := by
  simpa only [sum_uniformOfFintype_mul, mul_zero, add_zero] using
    P.abs_bias_designTribes_pmf_le_of_fools (ε_sub := 0) hdes
      (D := Probability.PMF.uniformOfFintype (ι → Bool)) fun I _ => by
        rw [sum_uniformOfFintype_mul, sub_self, abs_zero]

/-- **Bazzi-Razborov fooling of a disjunction of `|I|` partition tribes**. -/
theorem fools_prod_one_sub_partitionTribes_of_isKWiseIndependent {d_trunc t : ℕ} {ε_sub : ℝ}
    (hε : 0 < ε_sub)
    (ht : (136 * max 4 (Nat.ceil (Real.logb 2
        (((d_trunc * P.numBlocks : ℕ) : ℝ) ^ 3 / ε_sub))) + 3) * P.width ≤ t)
    {D : PMF (ι → Bool)} (hD : IsKWiseIndependent t D)
    {I : Finset (Fin P.numParts)} (hI : #I ≤ d_trunc) :
    |∑ x, (D x).toReal * (∏ α ∈ I, (1 - bitVal ℝ (P.partitionTribes α x))) -
      𝔼 x, ∏ α ∈ I, (1 - bitVal ℝ (P.partitionTribes α x))| ≤ ε_sub := by
  have hconst (c : ℝ) (hc : ∀ x, ∏ α ∈ I, (1 - bitVal ℝ (P.partitionTribes α x)) = c) :
      |∑ x, (D x).toReal * (∏ α ∈ I, (1 - bitVal ℝ (P.partitionTribes α x))) -
        𝔼 x, ∏ α ∈ I, (1 - bitVal ℝ (P.partitionTribes α x))| ≤ ε_sub := by
    simp only [hc, ← sum_mul, Probability.PMF.sum_toReal, one_mul, Fintype.expect_const,
      sub_self, abs_zero, hε.le]
  rcases Nat.eq_zero_or_pos P.width with hw0 | hw
  · exact hconst (P.missProb ^ #I) (P.prod_one_sub_partitionTribes_of_width_zero hw0 I)
  rcases Nat.eq_zero_or_pos d_trunc with hd0 | hdpos
  · exact hconst 1 fun _ => by simp [card_eq_zero.mp (by omega : #I = 0)]
  rcases Nat.eq_zero_or_pos P.numBlocks with hv0 | hvpos
  · exact hconst 1 fun _ => by simp [partitionTribes, hv0]
  let n := Fintype.card ι
  let e : ι ≃ Fin n := Fintype.equivFin ι
  let mkTerm (α : Fin P.numParts) (j : Fin P.numBlocks) : Cslib.Logic.PL.Term (Fin n) :=
    (P.block α j).toList.map fun i => (e i, true)
  let φ : Cslib.Logic.PL.DNF (Fin n) :=
    (I ×ˢ (univ : Finset (Fin P.numBlocks))).toList.map fun p => mkTerm p.1 p.2
  obtain ⟨L, hL, U, hU, hLU, hexp⟩ :=
    (Cslib.Circuits.Boolean.Unbounded.isGapSandwiched_dnf_of_width_le φ
      (by simp only [φ, List.length_map, length_toList, card_product, card_univ, Fintype.card_fin]
          exact Nat.mul_le_mul_right P.numBlocks hI) (Nat.mul_pos hdpos hvpos) hw hε
      fun c hc _ => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc
        exact (List.dedup_sublist _).length_le.trans
          (by simp only [mkTerm, List.length_map, length_toList, P.card_block, le_refl])).not_bool
  have hf := isSandwiched_iff_forall_fools.mp
    ⟨⟨L, lowDegree_mono ht hL, fun y => (hLU y).1,
        (expect_le_expect fun y _ => by linarith [(hLU y).2]).trans hexp⟩,
      ⟨U, lowDegree_mono ht hU, fun y => (hLU y).2,
        (expect_le_expect fun y _ => by linarith [(hLU y).1]).trans hexp⟩⟩
    _ (hD.map_comp_embedding e.symm.toEmbedding)
  rw [Fools, Probability.PMF.sum_map_mul] at hf
  have heval (x : ι → Bool) :
      bitVal ℝ (!φ.eval (x ∘ e.symm.toEmbedding)) =
        ∏ α ∈ I, (1 - bitVal ℝ (P.partitionTribes α x)) := by
    have hiff : φ.eval (x ∘ e.symm.toEmbedding) = true ↔
        ∃ α ∈ I, P.partitionTribes α x = true := by
      simp only [φ, mkTerm, Cslib.Logic.PL.DNF.eval_eq_true_iff, List.mem_map, mem_toList,
        mem_product, mem_univ, and_true, Prod.exists, Cslib.Logic.PL.Term.eval_eq_true_iff,
        Function.comp_apply, Equiv.toEmbedding_apply, P.partitionTribes_eq_true_iff]
      refine ⟨fun ⟨_, ⟨α, j, hα, rfl⟩, h⟩ => ⟨α, hα, j, fun i hi => by
          simpa only [Equiv.symm_apply_apply] using
            h (e i, true) (List.mem_map.mpr ⟨i, mem_toList.mpr hi, rfl⟩)⟩,
        fun ⟨α, hα, j, hj⟩ => ⟨_, ⟨α, j, hα, rfl⟩, fun _ hl => by
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
          simpa only [Equiv.symm_apply_apply] using hj i (mem_toList.mp hi)⟩⟩
    by_cases h : ∃ α ∈ I, P.partitionTribes α x = true
    · obtain ⟨α, hα, ht⟩ := h
      rw [hiff.mpr ⟨α, hα, ht⟩, Bool.not_true, bitVal_false]
      exact (prod_eq_zero hα (by rw [ht, bitVal_true, sub_self])).symm
    · rw [Bool.eq_false_iff.mpr fun ht => h (hiff.mp ht), Bool.not_false, bitVal_true]
      exact (prod_eq_one fun α hα => by
        rw [Bool.eq_false_iff.mpr fun ht => h ⟨α, hα, ht⟩, bitVal_false, sub_zero]).symm
  have hexp_eq : 𝔼 y : BitString n, bitVal ℝ (!φ.eval y) =
      𝔼 x : ι → Bool, ∏ α ∈ I, (1 - bitVal ℝ (P.partitionTribes α x)) :=
    (Fintype.expect_equiv (Equiv.arrowCongr e (Equiv.refl Bool))
      (fun x => bitVal ℝ (!φ.eval (x ∘ e.symm.toEmbedding))) _ fun _ => rfl).symm.trans
      (expect_congr rfl fun x _ => heval x)
  simpa only [heval, hexp_eq] using hf

/-- **`t`-wise independent bias of design tribes** (non-asymptotic `d`-design form of Meka 2017,
Corollary 4.2, proved via Bazzi-Razborov bounded-width DNF fooling; Meka states Corollary 4.2 for
`(d, k, δ)`-designs, while the `d`-design specialization suffices for Section 7.1). -/
theorem abs_bias_designTribes_kWise_le {d_des d_trunc t : ℕ} {ε_sub : ℝ}
    (hε : 0 < ε_sub) (hdes : P.IsDesign d_des)
    (ht : (136 * max 4 (Nat.ceil (Real.logb 2
        (((d_trunc * P.numBlocks : ℕ) : ℝ) ^ 3 / ε_sub))) + 3) * P.width ≤ t)
    {D : PMF (ι → Bool)} (hD : IsKWiseIndependent t D) :
    let γ := Real.exp (((d_trunc : ℝ) ^ 2 * P.numBlocks * P.width) *
      (2⁻¹ : ℝ) ^ (P.width + d_des))
    |∑ x, (D x).toReal * bitVal ℝ (P.designTribes x) - P.targetBias| ≤
      (γ + 1) * (P.numParts.choose d_trunc : ℝ) * P.missProb ^ d_trunc +
        (γ - 1) * (1 + P.missProb) ^ P.numParts +
        ((P.numParts + 1 : ℕ) : ℝ) ^ d_trunc * ε_sub :=
  P.abs_bias_designTribes_pmf_le_of_fools hdes fun _ hI =>
    P.fools_prod_one_sub_partitionTribes_of_isKWiseIndependent hε ht hD hI

/-! ### Resilience of design tribes (uniform and `t`-wise independent) -/

omit [Fintype ι] in
/-- Pointwise decomposition of `IsUndetermined Q P.designTribes x`. -/
private theorem isUndetermined_designTribes_imp {Q : Finset ι} {x : ι → Bool}
    (hu : IsUndetermined Q P.designTribes x) :
    ∃ (α : Fin P.numParts) (j : Fin P.numBlocks), ¬ Disjoint Q (P.block α j) ∧
      (∀ j' : Fin P.numBlocks, Disjoint Q (P.block α j') → ∃ i ∈ P.block α j', x i = false) ∧
      ∀ i ∈ P.block α j \ Q, x i = true := by
  rw [isUndetermined_iff_of_monotone P.monotone_designTribes, P.designTribes_eq_true_iff,
    ← Bool.not_eq_true, P.designTribes_eq_true_iff, not_forall] at hu
  obtain ⟨h1, α, hα0⟩ := hu
  have hdisj_fail : ∀ j' : Fin P.numBlocks, Disjoint Q (P.block α j') →
      ∃ i ∈ P.block α j', x i = false := fun j' hj' => by
    by_contra hall
    push Not at hall
    exact hα0 ((P.partitionTribes_eq_true_iff α _).mpr ⟨j', fun i hi => by
      rw [piecewise_eq_of_notMem _ _ _ (disjoint_right.mp hj' hi)]
      exact Bool.eq_true_of_not_eq_false (hall i hi)⟩)
  obtain ⟨j, hj_true⟩ := (P.partitionTribes_eq_true_iff α _).mp (h1 α)
  refine ⟨α, j, fun hdj => ?_, hdisj_fail, fun i hi => ?_⟩
  · obtain ⟨i, hi, hxi⟩ := hdisj_fail j hdj
    have := hj_true i hi
    rw [piecewise_eq_of_notMem _ _ _ (disjoint_right.mp hdj hi), hxi] at this
    exact Bool.noConfusion this
  · simpa only [piecewise_eq_of_notMem _ _ _ (mem_sdiff.mp hi).2] using
      hj_true i (mem_sdiff.mp hi).1

/-- Pointwise indicator upper bound for `IsUndetermined Q P.designTribes x`. -/
private theorem ind_isUndetermined_designTribes_le (Q : Finset ι) (x : ι → Bool) :
    (if IsUndetermined Q P.designTribes x then (1 : ℝ) else 0) ≤
      ∑ α : Fin P.numParts, ∑ j ∈ (univ : Finset (Fin P.numBlocks)).filter
          (fun j => ¬ Disjoint Q (P.block α j)),
        (if ∀ j' : Fin P.numBlocks, Disjoint Q (P.block α j') →
            ∃ i ∈ P.block α j', x i = false then (1 : ℝ) else 0) *
          monomial ℝ (P.block α j \ Q) x := by
  let g (α : Fin P.numParts) (j : Fin P.numBlocks) : ℝ :=
    (if ∀ j' : Fin P.numBlocks, Disjoint Q (P.block α j') →
        ∃ i ∈ P.block α j', x i = false then (1 : ℝ) else 0) *
      monomial ℝ (P.block α j \ Q) x
  have hnn (α : Fin P.numParts) (j : Fin P.numBlocks) : 0 ≤ g α j :=
    mul_nonneg (by split_ifs <;> norm_num) (monomial_nonneg _ _)
  by_cases hu : IsUndetermined Q P.designTribes x
  · rw [ite_eq_left hu]
    obtain ⟨α, j, hj_hit, hfail, hall⟩ := P.isUndetermined_designTribes_imp hu
    exact (show (1 : ℝ) ≤ g α j by
      simp only [g, ite_eq_left hfail, monomial_apply, ite_eq_left hall, mul_one, le_refl]).trans <|
      (single_le_sum (f := g α) (fun j' _ => hnn α j') (mem_filter.mpr ⟨mem_univ j, hj_hit⟩)).trans
        (single_le_sum (f := fun α' => ∑ j' ∈ (univ : Finset (Fin P.numBlocks)).filter
          (fun j' => ¬ Disjoint Q (P.block α' j')), g α' j')
          (fun α' _ => sum_nonneg fun j' _ => hnn α' j') (mem_univ α))
  · rw [ite_eq_right hu]
    exact sum_nonneg fun α _ => sum_nonneg fun j _ => hnn α j

/-- Shared coalition-influence reduction for `P.designTribes` under load balancing. -/
private theorem coalitionInfluence_designTribes_le_of_term_bound {q : ℕ} {τ B : ℝ}
    (hB : 0 ≤ B) (hlb : P.IsLoadBalancing q τ) {Q : Finset ι} (hQ : #Q = q) {D : PMF (ι → Bool)}
    (hterm : ∀ (α : Fin P.numParts) (j : Fin P.numBlocks), ¬ Disjoint Q (P.block α j) →
      ∑ x, (D x).toReal *
          ((if ∀ j' : Fin P.numBlocks, Disjoint Q (P.block α j') →
              ∃ i ∈ P.block α j', x i = false then (1 : ℝ) else 0) *
            monomial ℝ (P.block α j \ Q) x) ≤
        B * (2⁻¹ : ℝ) ^ #(P.block α j \ Q)) :
    coalitionInfluence D Q P.designTribes ≤
      (P.numParts : ℝ) * B * ((2⁻¹ : ℝ) ^ P.width * (τ * (q : ℝ))) := by
  rcases Nat.eq_zero_or_pos P.numParts with hu0 | hupos
  · have hconst : P.designTribes = fun _ => true := funext fun x =>
      (P.designTribes_eq_true_iff x).mpr fun α => absurd α.isLt (by omega)
    rw [hconst, coalitionInfluence_eq_zero_of_forall_not D fun _ => not_isUndetermined_const true,
      hu0, Nat.cast_zero, zero_mul, zero_mul]
  rcases Nat.eq_zero_or_pos q with rfl | hqpos
  · rw [coalitionInfluence_eq_zero_of_forall_not D fun x ⟨y, z, hy, hz, hne⟩ =>
      hne (congrArg P.designTribes (funext fun i =>
        (hy i (by simp [card_eq_zero.mp hQ])).trans (hz i (by simp [card_eq_zero.mp hQ])).symm)),
      Nat.cast_zero, mul_zero, mul_zero, mul_zero]
  rcases Nat.eq_zero_or_pos P.numBlocks with hv0 | hvpos
  · have := (hQ ▸ card_le_univ Q).trans_eq (by rw [P.card_eq_mul_of_pos hupos, hv0, zero_mul])
    omega
  have hpow_rew (α : Fin P.numParts) (j : Fin P.numBlocks) :
      (2⁻¹ : ℝ) ^ #(P.block α j \ Q) = (2⁻¹ : ℝ) ^ P.width * (2 : ℝ) ^ #(Q ∩ P.block α j) := by
    have hcard : #(P.block α j \ Q) + #(Q ∩ P.block α j) = P.width := by
      rw [inter_comm, card_sdiff_add_card_inter, P.card_block]
    rw [← hcard, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, mul_one]
  have hsum_lb := le_of_mul_le_mul_left ((mul_sum ..).trans_le
    ((sum_le_sum fun j _ => hlb Q hQ.le j).trans_eq
      (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]))) (Nat.cast_pos.mpr hvpos)
  calc coalitionInfluence D Q P.designTribes
      ≤ ∑ α : Fin P.numParts, ∑ j ∈ (univ : Finset (Fin P.numBlocks)).filter
          (fun j => ¬ Disjoint Q (P.block α j)),
          ∑ x, (D x).toReal * ((if ∀ j' : Fin P.numBlocks, Disjoint Q (P.block α j') →
              ∃ i ∈ P.block α j', x i = false then (1 : ℝ) else 0) *
            monomial ℝ (P.block α j \ Q) x) := by
        refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          (P.ind_isUndetermined_designTribes_le Q x) ENNReal.toReal_nonneg).trans_eq ?_
        simp_rw [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ B * (2⁻¹ : ℝ) ^ P.width * ∑ j : Fin P.numBlocks, ∑ α : Fin P.numParts,
          if ¬ Disjoint Q (P.block α j) then (2 : ℝ) ^ #(Q ∩ P.block α j) else 0 := by
        refine (sum_le_sum fun α _ => sum_le_sum fun j hj =>
          (hterm α j (mem_filter.mp hj).2).trans_eq (by rw [hpow_rew α j])).trans_eq ?_
        simp_rw [sum_filter]
        rw [sum_comm, mul_sum]
        exact sum_congr rfl fun j _ => by
          rw [mul_sum]
          exact sum_congr rfl fun α _ => by split_ifs <;> ring
    _ ≤ (P.numParts : ℝ) * B * ((2⁻¹ : ℝ) ^ P.width * (τ * (q : ℝ))) :=
        (mul_le_mul_of_nonneg_left hsum_lb (by positivity)).trans_eq (by ring)

/-- Helper packaging the `Q`-disjoint blocks of partition `α` as a read-once CNF family. -/
private theorem disjoint_blocks_readOnceCNF (Q : Finset ι) (α : Fin P.numParts)
    (j : Fin P.numBlocks) (hj : ¬ Disjoint Q (P.block α j)) :
    let J := (univ : Finset (Fin P.numBlocks)).filter fun j' => Disjoint Q (P.block α j')
    let BJ : Fin #J → Finset ι := fun k => P.block α (J.equivFin.symm k).val
    (Pairwise fun k₁ k₂ => Disjoint (BJ k₁) (BJ k₂)) ∧
    (∀ k, #(BJ k) = P.width) ∧
    (∀ x : ι → Bool,
      (if ∀ j' : Fin P.numBlocks, Disjoint Q (P.block α j') →
          ∃ i ∈ P.block α j', x i = false then (1 : ℝ) else 0) = bitVal ℝ (readOnceCNF BJ x)) ∧
    (∀ i ∈ univ.biUnion BJ, ∀ x b,
      monomial ℝ (P.block α j \ Q) (update x i b) = monomial ℝ (P.block α j \ Q) x) ∧
    𝔼 x : ι → Bool, bitVal ℝ (readOnceCNF BJ x) ≤
      (1 - (2⁻¹ : ℝ) ^ P.width) ^ (P.numBlocks - #Q) := by
  intro J BJ
  have hdisj : Pairwise fun k₁ k₂ => Disjoint (BJ k₁) (BJ k₂) := fun k₁ k₂ hne =>
    P.disjoint_block α fun h => hne (J.equivFin.symm.injective (Subtype.ext h))
  have hf_eq (x : ι → Bool) :
      (if ∀ j' : Fin P.numBlocks, Disjoint Q (P.block α j') →
          ∃ i ∈ P.block α j', x i = false then (1 : ℝ) else 0) = bitVal ℝ (readOnceCNF BJ x) := by
    have hiff : (∀ j' : Fin P.numBlocks, Disjoint Q (P.block α j') →
        ∃ i ∈ P.block α j', x i = false) ↔ readOnceCNF BJ x = true :=
      Iff.trans
        ⟨fun h k => h _ (mem_filter.mp (J.equivFin.symm k).property).2,
          fun h j' hj' => by
            simpa only [BJ, Equiv.symm_apply_apply] using
              h (J.equivFin ⟨j', mem_filter.mpr ⟨mem_univ j', hj'⟩⟩)⟩
        (readOnceCNF_eq_true_iff BJ x).symm
    rw [bitVal]
    by_cases h : readOnceCNF BJ x = true
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
  have hmon : ∀ i ∈ univ.biUnion BJ, ∀ x b,
      monomial ℝ (P.block α j \ Q) (update x i b) = monomial ℝ (P.block α j \ Q) x := by
    intro i hi x b
    obtain ⟨k, _, hik⟩ := mem_biUnion.mp hi
    exact monomial_update_of_notMem (fun h => disjoint_left.mp
      (P.disjoint_block α fun (heq : (J.equivFin.symm k).val = j) =>
        hj (heq ▸ (mem_filter.mp (J.equivFin.symm k).property).2))
      hik (mem_sdiff.mp h).1) x b
  have hJ_card : P.numBlocks - #Q ≤ #J := by
    have hhit := P.card_blocks_not_disjoint_le α Q
    have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin P.numBlocks)))
      (fun j' => Disjoint Q (P.block α j'))
    rw [card_univ, Fintype.card_fin] at hsum
    change P.numBlocks - #Q ≤ #{j' | Disjoint Q (P.block α j')}
    omega
  refine ⟨hdisj, fun k => P.card_block α _, hf_eq, hmon, ?_⟩
  rw [expect_bitVal_readOnceCNF hdisj]
  simp only [BJ, P.card_block, prod_const, card_univ, Fintype.card_fin]
  exact pow_le_pow_of_le_one (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))
    (sub_le_self _ (by positivity)) hJ_card

/-- **Uniform resilience of design tribes** (Meka 2017, Theorem 2.5). -/
theorem isResilient_designTribes {q : ℕ} {τ : ℝ} (hlb : P.IsLoadBalancing q τ) :
    IsResilient q
      ((P.numParts : ℝ) * (1 - (2⁻¹ : ℝ) ^ P.width) ^ (P.numBlocks - q) *
        ((2⁻¹ : ℝ) ^ P.width * (τ * (q : ℝ)))) P.designTribes := by
  intro Q hQ
  have hB0 : 0 ≤ (1 - (2⁻¹ : ℝ) ^ P.width) ^ (P.numBlocks - q) :=
    pow_nonneg (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))) _
  refine P.coalitionInfluence_designTribes_le_of_term_bound hB0 hlb hQ fun α j hj => ?_
  rw [sum_uniformOfFintype_mul]
  obtain ⟨_, _, hf_eq, hmon, hexp⟩ := P.disjoint_blocks_readOnceCNF Q α j hj
  let J := (univ : Finset (Fin P.numBlocks)).filter fun j' => Disjoint Q (P.block α j')
  let BJ : Fin #J → Finset ι := fun k => P.block α (J.equivFin.symm k).val
  have hcnf_supp : ∀ i ∉ univ.biUnion BJ, ∀ x b,
      bitVal ℝ (readOnceCNF BJ (update x i b)) = bitVal ℝ (readOnceCNF BJ x) := fun i hi x b => by
    rw [bitVal_readOnceCNF_eq_prod, bitVal_readOnceCNF_eq_prod]
    exact prod_congr rfl fun k _ => congrArg (1 - ·)
      (monomial_update_of_notMem (fun h => hi (mem_biUnion.mpr ⟨k, mem_univ k, h⟩)) x b)
  have hmul := fourierCoeff_mul_of_disjoint (A := univ.biUnion BJ)
    (f := fun x => bitVal ℝ (readOnceCNF BJ x)) hcnf_supp hmon ∅
  simp only [empty_inter, empty_sdiff, fourierCoeff_empty] at hmul
  rw [expect_congr rfl fun x _ => congrArg (· * _) (hf_eq x), hmul, expect_monomial_eq_inv_two_pow]
  exact mul_le_mul_of_nonneg_right (hQ ▸ hexp) (by positivity)

/-- **`t`-wise independent resilience of design tribes** (Meka 2017, Corollary 5.1, strengthened
via the support-preserving Bonferroni upper sandwich on disjoint blocks). -/
theorem isKWiseResilient_designTribes {q h t : ℕ} {τ : ℝ}
    (hlb : P.IsLoadBalancing q τ) (ht : (2 * h + 3) * P.width ≤ t) :
    let err := ((P.numBlocks : ℝ) * (2⁻¹ : ℝ) ^ P.width) ^ (2 * h + 2) /
      ((2 * h + 2).factorial : ℝ)
    IsKWiseResilient t q
      ((P.numParts : ℝ) * ((1 - (2⁻¹ : ℝ) ^ P.width) ^ (P.numBlocks - q) + err) *
        ((2⁻¹ : ℝ) ^ P.width * (τ * (q : ℝ)))) P.designTribes := by
  intro err Q hQ D hD
  have hB0 : 0 ≤ (1 - (2⁻¹ : ℝ) ^ P.width) ^ (P.numBlocks - q) + err :=
    add_nonneg (pow_nonneg (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))) _)
      (by positivity)
  refine P.coalitionInfluence_designTribes_le_of_term_bound hB0 hlb hQ fun α j hj => ?_
  obtain ⟨hBJ_disj, hBJ_card, hf_eq, hmon, hexp_cnf⟩ := P.disjoint_blocks_readOnceCNF Q α j hj
  let J := (univ : Finset (Fin P.numBlocks)).filter fun j' => Disjoint Q (P.block α j')
  let BJ : Fin #J → Finset ι := fun k => P.block α (J.equivFin.symm k).val
  obtain ⟨U, hU_deg, hU_supp, hU_ge, hU_exp⟩ :=
    exists_upperSandwich_readOnceCNF (h := h) hBJ_disj fun k => (hBJ_card k).le
  have hprod_deg : U * monomial ℝ (P.block α j \ Q) ∈ lowDegree ℝ ι t :=
    lowDegree_mono ((show (2 * h + 2) * P.width + P.width = (2 * h + 3) * P.width by ring) ▸ ht)
      (mul_mem_lowDegree hU_deg (monomial_mem_lowDegree
        ((card_le_card sdiff_subset).trans_eq (P.card_block α j))))
  have hfac := fourierCoeff_mul_of_disjoint hU_supp hmon ∅
  simp only [empty_inter, empty_sdiff, fourierCoeff_empty] at hfac
  have hU_mean : 𝔼 x, U x ≤ (1 - (2⁻¹ : ℝ) ^ P.width) ^ (P.numBlocks - q) + err := by
    rw [expect_sub_distrib] at hU_exp
    have hlam_le : ∑ k : Fin #J, (2⁻¹ : ℝ) ^ #(BJ k) ≤ (P.numBlocks : ℝ) * (2⁻¹ : ℝ) ^ P.width := by
      rw [sum_congr rfl fun k _ => by rw [hBJ_card k], sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      gcongr
      exact_mod_cast (card_le_univ J).trans_eq (Fintype.card_fin P.numBlocks)
    have hpow2 : (∑ k : Fin #J, (2⁻¹ : ℝ) ^ #(BJ k)) ^ (2 * h + 2) /
        ((2 * h + 2).factorial : ℝ) ≤ err :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) hlam_le _)
        (Nat.cast_nonneg _)
    dsimp only [BJ] at hU_exp hpow2
    linarith [hQ ▸ hexp_cnf]
  calc ∑ x, (D x).toReal * ((if ∀ j' : Fin P.numBlocks, Disjoint Q (P.block α j') →
          ∃ i ∈ P.block α j', x i = false then (1 : ℝ) else 0) * monomial ℝ (P.block α j \ Q) x)
      ≤ ∑ x, (D x).toReal * (U * monomial ℝ (P.block α j \ Q)) x :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hf_eq x ▸ hU_ge x) (monomial_nonneg _ _))
          ENNReal.toReal_nonneg
    _ = (𝔼 x, U x) * (2⁻¹ : ℝ) ^ #(P.block α j \ Q) := by
        rw [hD.sum_mul_eq_expect_of_mem_lowDegree hprod_deg, show 𝔼 x,
          (U * monomial ℝ (P.block α j \ Q)) x = 𝔼 x, U x * monomial ℝ (P.block α j \ Q) x from
            rfl, hfac, expect_monomial_eq_inv_two_pow]
    _ ≤ ((1 - (2⁻¹ : ℝ) ^ P.width) ^ (P.numBlocks - q) + err) * (2⁻¹ : ℝ) ^ #(P.block α j \ Q) :=
        mul_le_mul_of_nonneg_right hU_mean (by positivity)

end EquiPartitionFamily

/-! ### Non-vacuity and negative boundary witnesses -/

/-- Positive witness: `2 × 2` rows vs columns form a `1`-design and `(1, 4)`-load balancing
family on `Fin 4`. -/
private example :
    ∃ P : EquiPartitionFamily (Fin 4),
      P.numParts = 2 ∧ P.numBlocks = 2 ∧ P.width = 2 ∧
      P.IsDesign 1 ∧ P.IsLoadBalancing 1 4 := by
  let blk : Fin 2 → Fin 2 → Finset (Fin 4)
    | 0, 0 => {0, 1} | 0, 1 => {2, 3} | 1, 0 => {0, 2} | 1, 1 => {1, 3}
  refine ⟨⟨2, 2, 2, blk, fun α j => by fin_cases α <;> fin_cases j <;> decide,
    fun α j₁ j₂ hne => by fin_cases α <;> fin_cases j₁ <;> fin_cases j₂ <;> simp_all [blk],
    fun α i => by fin_cases α <;> fin_cases i <;> decide⟩, rfl, rfl, rfl,
    fun α β hne i j => by fin_cases α <;> fin_cases β <;> fin_cases i <;> fin_cases j <;>
      simp_all [blk], fun Q hQ j => ?_⟩
  have hterm (α : Fin 2) :
      (if ¬ Disjoint Q (blk α j) then (2 : ℝ) ^ #(Q ∩ blk α j) else 0) ≤ 2 := by
    split_ifs
    · norm_num
    · exact (pow_le_pow_right₀ (by norm_num) ((card_le_card inter_subset_left).trans hQ)).trans_eq
        (pow_one 2)
  change (2 : ℝ) * (∑ α : Fin 2, if ¬ Disjoint Q (blk α j) then (2 : ℝ) ^ #(Q ∩ blk α j) else 0) ≤
    (2 : ℝ) * (4 * (1 : ℕ))
  rw [Fin.sum_univ_two, Nat.cast_one]
  linarith [hterm 0, hterm 1]

/-- Negative witness: duplicating a partition of `Fin 4` violates `IsDesign 1`. -/
private example :
    ∃ P : EquiPartitionFamily (Fin 4),
      P.numParts = 2 ∧ P.numBlocks = 2 ∧ P.width = 2 ∧ ¬ P.IsDesign 1 := by
  let blk : Fin 2 → Fin 2 → Finset (Fin 4) | _, 0 => {0, 1} | _, 1 => {2, 3}
  refine ⟨⟨2, 2, 2, blk, fun α j => by fin_cases α <;> fin_cases j <;> decide,
    fun α j₁ j₂ hne => by fin_cases α <;> fin_cases j₁ <;> fin_cases j₂ <;> simp_all [blk],
    fun α i => by fin_cases α <;> fin_cases i <;> decide⟩,
    rfl, rfl, rfl, fun hdes => absurd (hdes (by decide : (0 : Fin 2) ≠ 1) 0 0) (by decide)⟩

end Cslib.BitString
