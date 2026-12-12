/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.SignApproximation
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.MachineLearning.StatisticalQuery.Basic
public import CslibFrontier.MachineLearning.UniformLearning.Basic
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.SuppCases

/-!
# The low-degree algorithm from statistical queries

The low-degree algorithm of Linial, Mansour and Nisan [LinialMansourNisan1993] estimates the
Fourier coefficients `f̂(S) = E_x [f(x) χ_S(x)]` of the target, read as signs, on the sets `S` of
at most `t` coordinates, and outputs the sign of the truncated expansion `∑_{#S ≤ t} c_S χ_S`.
Each coefficient is the expectation of the statistical query `(x, y) ↦ y χ_S(x)` under the
uniform distribution (`StatisticalQuery.expect_uniformOfFintype_charQuery`), so the algorithm
is a non-adaptive statistical query learner (`StatisticalQuery.lowDegree`) making one query for
each of the `N` sets of at most `t` coordinates; Kearns notes that it falls into the statistical
query model without modification [Kearns1998, Section 1] and lists it among the applications of
Section 6. With tolerance `τ` every estimate is within `τ` of its coefficient, so the hypothesis has
error at most `N τ² + κ` for every target whose Fourier weight above degree `t` is at most `κ`
(`StatisticalQuery.learns_lowDegree`). In particular the parities on at most `t` coordinates,
whose weight above degree `t` is zero, are learned with error `N τ²`
(`StatisticalQuery.learns_lowDegree_parityOn`), in contrast to the parities on all coordinates
(`StatisticalQuery.LearnsStateless.two_pow_card_le_of_parityOn_mem`).

The queries are asked through `StatisticalQuery.askAll`, which asks a list of indexed queries in
order and returns the answers as a function of the index.

## Main definitions

* `Cslib.MachineLearning.StatisticalQuery.askAll`: asking a list of queries.
* `Cslib.MachineLearning.StatisticalQuery.charQuery`: the query whose expectation is a Fourier
  coefficient.
* `Cslib.MachineLearning.StatisticalQuery.lowDegree`: the low-degree algorithm.

## Main results

* `exists_optimal_spectral_levels` chooses whole Fourier levels at a fixed query budget,
  charging the omitted energy envelope and the selected level tolerances.

* `Cslib.MachineLearning.StatisticalQuery.disagreement_uniformOfFintype`: under the uniform
  distribution the disagreement is the uniform error.
* `Cslib.MachineLearning.StatisticalQuery.isQueryBounded_lowDegree`: the low-degree algorithm makes
  one query for each set of at most `t` coordinates.
* `Cslib.MachineLearning.StatisticalQuery.learns_lowDegree`: the low-degree algorithm learns the
  functions with Fourier weight at most `κ` above degree `t` with error `N τ² + κ`.
* `Cslib.MachineLearning.StatisticalQuery.learns_lowDegree_parityOn`: it learns the parities on at
  most `t` coordinates with error `N τ²`.

## References

* [N. Linial, Y. Mansour, N. Nisan, *Constant depth circuits, Fourier transform, and
  learnability*][LinialMansourNisan1993]
* [M. Kearns, *Efficient noise-tolerant learning from statistical queries*][Kearns1998]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

@[expose] public section

namespace Cslib.MachineLearning.StatisticalQuery

open BitString Finset PACLearning Cslib.Probability
open scoped BigOperators

/-! ### Asking a list of queries -/

section AskAll

variable {X κ : Type} [DecidableEq κ]

/-- Ask the queries `Q k` for the indices `k` of the list `ks`, in order, and return the answers as
a function of the index; the indices not in the list get `0`. -/
def askAll (Q : κ → Query X) : List κ → OracleComp (spec X) (κ → ℝ)
  | [] => pure fun _ => 0
  | k :: ks => do
    let a ← OracleComp.query (Q k)
    let rest ← askAll Q ks
    pure (Function.update rest k a)

/-- Asking a list of queries makes one call for each entry. -/
theorem isQueryBounded_askAll (Q : κ → Query X) (ks : List κ) :
    OracleComp.IsQueryBounded (askAll Q ks) ks.length := by
  induction ks with
  | nil => exact .pure _ 0
  | cons k ks ih =>
    rw [List.length_cons, Nat.add_comm]
    exact (OracleComp.IsCostBounded.query (cost := fun _ => 1) (spec := spec X) (Q k)).bind
      fun a => ih.bind fun rest => .pure (Function.update rest k a) 0

/-- Every answer returned by `askAll` is a possible answer to its query. -/
theorem apply_mem_of_mem_supportWith_askAll {Q : κ → Query X} {possible : Query X → Set ℝ}
    {ks : List κ} {r : κ → ℝ} (hr : r ∈ OracleComp.supportWith possible (askAll Q ks)) :
    ∀ k ∈ ks, r k ∈ possible (Q k) := by
  induction ks generalizing r with
  | nil => simp
  | cons k ks ih =>
    supp_cases hr [askAll] with ⟨a, ha, rest, hrest, rfl⟩
    intro k' hk'
    rcases eq_or_ne k' k with rfl | hkk
    · simpa only [Function.update_self] using ha
    · simpa only [Function.update_of_ne hkk] using
        ih hrest k' ((List.mem_cons.1 hk').resolve_left hkk)

end AskAll

/-! ### The low-degree algorithm -/

variable {ι : Type}

/-- The statistical query `(x, y) ↦ y χ_S(x)` reading the label `y` as a sign: its expectation
under the uniform distribution is the Fourier coefficient of the target on `S`. -/
noncomputable def charQuery (S : Finset ι) : Query (ι → Bool) where
  toFun x y := signVal y * chi ℝ S x
  abs_le_one' x y := by rw [abs_mul, abs_signVal, abs_chi, one_mul]

@[simp] theorem charQuery_apply (S : Finset ι) (x : ι → Bool) (y : Bool) :
    charQuery S x y = signVal y * chi ℝ S x :=
  rfl

variable [Fintype ι] [DecidableEq ι]

/-- Under the uniform distribution the expectation of `charQuery S` is the Fourier coefficient on
`S` of the target read as signs. -/
theorem expect_uniformOfFintype_charQuery (c : (ι → Bool) → Bool) (S : Finset ι) :
    expect (PMF.uniformOfFintype (ι → Bool)) c (charQuery S) =
      fourierCoeff (fun x => signVal (c x)) S := by
  simp only [expect, charQuery_apply, fourierCoeff, PMF.sum_uniformOfFintype_toReal_mul_eq_div,
    Fintype.expect_eq_sum_div_card]

/-- Under the uniform distribution the disagreement of `f` and `g` is the fraction of the points
where they differ, the uniform error of `g` for the target `f`. -/
theorem disagreement_uniformOfFintype (f g : (ι → Bool) → Bool) :
    disagreement (PMF.uniformOfFintype (ι → Bool)) f g = UniformLearning.uniformError f g := by
  rw [UniformLearning.uniformError, disagreement, hammingDist,
    PMF.sum_uniformOfFintype_toReal_mul_eq_div, Finset.card_filter, Nat.cast_sum,
    Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  exact congrArg (· / _) (sum_congr rfl fun x _ => by cases f x <;> cases g x <;> simp)

/-- Query the specified Fourier coefficients and round the sign of their expansion. -/
noncomputable def spectralQueries (T : Finset (Finset ι)) :
    OracleComp (spec (ι → Bool)) ((ι → Bool) → Bool) :=
  (fun a : Finset ι → ℝ => signRound fun x : ι → Bool => ∑ S ∈ T, a S * chi ℝ S x) <$>
    askAll charQuery T.toList

/-- One query per retained coefficient. -/
theorem isQueryBounded_spectralQueries (T : Finset (Finset ι)) :
    OracleComp.IsQueryBounded (spectralQueries T) #T :=
  (OracleComp.isCostBounded_map_iff _ _ _).2 (Finset.length_toList _ ▸ isQueryBounded_askAll _ _)

/-- Charge the squared tolerance on each queried set and the exact omitted energy. -/
private theorem disagreement_spectralQueries_le (T : Finset (Finset ι)) (τ : ℕ → ℝ)
    (c : (ι → Bool) → Bool) {possible : Query (ι → Bool) → Set ℝ}
    (hvalid : ∀ S ∈ T, possible (charQuery S) ⊆
      valid (PMF.uniformOfFintype (ι → Bool)) c (τ (#S)) (charQuery S))
    {h} (hh : h ∈ OracleComp.supportWith possible (spectralQueries T)) :
    disagreement (PMF.uniformOfFintype (ι → Bool)) c h ≤
      (∑ S ∈ T, τ (#S) ^ 2) + ∑ S ∈ Tᶜ, fourierCoeff (fun x => signVal (c x)) S ^ 2 := by
  supp_cases hh [spectralQueries] with ⟨a, ha, rfl⟩
  rw [disagreement_uniformOfFintype, UniformLearning.uniformError]
  refine (hammingDist_signRound_sum_mul_chi_div_le c T a).trans (add_le_add ?_ le_rfl)
  refine sum_le_sum fun S hS => ?_
  have hv := hvalid S hS (apply_mem_of_mem_supportWith_askAll ha S (mem_toList.mpr hS))
  rw [valid, Set.mem_ofPred_eq, expect_uniformOfFintype_charQuery] at hv
  rw [← sq_abs, abs_sub_comm]
  exact pow_le_pow_left₀ (abs_nonneg _) hv 2

variable (ι) in
/-- Original budgeted level selection. Fix tolerances and the energy envelope before
choosing a target. A single optimal set of levels works for every target under that
envelope and every adaptive oracle respecting the tolerances on the selected levels. -/
theorem exists_optimal_spectral_levels (B : ℕ) (τ U : ℕ → NNReal) :
    let levels := range (Fintype.card ι + 1)
    let terms := fun L : Finset ℕ => ({S : Finset ι | #S ∈ L} : Finset (Finset ι))
    let loss := fun L => (∑ S ∈ terms L, (τ (#S) : ℝ) ^ 2) + ∑ j ∈ levels \ L, (U j : ℝ)
    ∃ L ⊆ levels, #(terms L) ≤ B ∧
      (∀ J ⊆ levels, #(terms J) ≤ B → loss L ≤ loss J) ∧
      ∀ c : (ι → Bool) → Bool,
        (∀ j ∈ levels, ∑ S with #S = j, fourierCoeff (fun x => signVal (c x)) S ^ 2 ≤ U j) →
        ∀ possible : Query (ι → Bool) → Set ℝ,
          (∀ S ∈ terms L, possible (charQuery S) ⊆
            valid (PMF.uniformOfFintype (ι → Bool)) c (τ (#S)) (charQuery S)) →
          ∀ h ∈ OracleComp.supportWith possible (spectralQueries (terms L)),
            disagreement (PMF.uniformOfFintype (ι → Bool)) c h ≤ loss L := by
  intro levels terms loss
  let menus := levels.powerset.filter (fun L => #(terms L) ≤ B)
  have hmenus : menus.Nonempty := ⟨∅, by simp [menus, terms]⟩
  obtain ⟨L, hL, hmin⟩ := exists_min_image menus loss hmenus
  obtain ⟨hsub, hB⟩ := mem_filter.mp hL
  refine ⟨L, mem_powerset.mp hsub, hB,
    fun J hJ hsize => hmin J (mem_filter.mpr ⟨mem_powerset.mpr hJ, hsize⟩), ?_⟩
  intro c hU possible hvalid h hh
  refine (disagreement_spectralQueries_le (terms L) (fun j => τ j) c hvalid hh).trans
    (add_le_add le_rfl ?_)
  let energy (S : Finset ι) := fourierCoeff (fun x => signVal (c x)) S ^ 2
  have hmaps (S : Finset ι) (hS : S ∈ (terms L)ᶜ) : #S ∈ levels \ L := by
    have hc : #S ≤ Fintype.card ι := card_le_univ S
    exact mem_sdiff.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hc), by simpa [terms] using hS⟩
  rw [← sum_fiberwise_of_maps_to (g := Finset.card) (f := energy) hmaps]
  refine sum_le_sum fun j hj => le_trans ?_ (hU j (mem_sdiff.mp hj).1)
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
  exact fun S hS => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hS).2⟩

variable (ι) in
/-- **The low-degree algorithm** of degree `t` from statistical queries: ask the correlation with
`χ_S` for every set `S` of at most `t` coordinates, and output the sign of the truncated expansion
`∑_{#S ≤ t} c_S χ_S` with the answers `c_S`. -/
noncomputable def lowDegree (t : ℕ) : OracleComp (spec (ι → Bool)) ((ι → Bool) → Bool) :=
  spectralQueries {S : Finset ι | #S ≤ t}

/-- The low-degree algorithm makes one query for each set of at most `t` coordinates. -/
theorem isQueryBounded_lowDegree (t : ℕ) :
    OracleComp.IsQueryBounded (lowDegree ι t) #{S : Finset ι | #S ≤ t} :=
  isQueryBounded_spectralQueries _

/-- **The low-degree algorithm learns from statistical queries** [LinialMansourNisan1993]
[Kearns1998, Section 6]. Let `N` be the number of sets of at most `t` coordinates. Under the
uniform distribution with tolerance `τ`, the low-degree algorithm of degree `t` learns, with error
`N τ² + κ`, every class of Boolean functions whose Fourier weight, read as signs, on the sets of
more than `t` coordinates is at most `κ`. -/
theorem learns_lowDegree (t : ℕ) {C : ConceptClass (ι → Bool) Bool} {τ κ : ℝ}
    (hC : ∀ c ∈ C, ∑ S with t < #S, fourierCoeff (fun x => signVal (c x)) S ^ 2 ≤ κ) :
    Learns (lowDegree ι t) (PMF.uniformOfFintype (ι → Bool)) C τ
      (#{S : Finset ι | #S ≤ t} * τ ^ 2 + κ) := by
  intro c hc h hh
  set T : Finset (Finset ι) := {S : Finset ι | #S ≤ t} with hT
  have hcompl : Tᶜ = ({S : Finset ι | t < #S} : Finset (Finset ι)) := by
    simp only [hT, compl_filter, not_le]
  refine (disagreement_spectralQueries_le T (fun _ => τ) c
    (possible := valid (PMF.uniformOfFintype (ι → Bool)) c τ)
    (fun _ _ => Set.Subset.rfl) hh).trans ?_
  rw [hcompl, sum_const, nsmul_eq_mul]
  exact add_le_add le_rfl (hC c hc)

/-- **Parities on at most `t` coordinates are learnable from statistical queries.** Under the
uniform distribution with tolerance `τ`, the low-degree algorithm of degree `t` learns the parities
on at most `t` coordinates with error `N τ²`, where `N` is the number of sets of at most `t`
coordinates: about `n ^ t` queries of tolerance about `n ^ {-t/2}` suffice, whereas the parities on
all `n` coordinates need `2 ^ {Ω(n)}` queries or tolerance `2 ^ {-Ω(n)}`
(`LearnsStateless.two_pow_card_le_of_parityOn_mem`). -/
theorem learns_lowDegree_parityOn (t : ℕ) {τ : ℝ} :
    Learns (lowDegree ι t) (PMF.uniformOfFintype (ι → Bool))
      {c | ∃ S : Finset ι, #S ≤ t ∧ c = parityOn S} τ (#{S : Finset ι | #S ≤ t} * τ ^ 2) := by
  rw [← add_zero ((#{S : Finset ι | #S ≤ t} : ℝ) * τ ^ 2)]
  refine learns_lowDegree t ?_
  rintro c ⟨S, hS, rfl⟩
  refine (sum_eq_zero fun U hU => ?_).le
  have hUS : U ≠ S := fun h => (mem_filter.1 hU).2.not_ge (h ▸ hS)
  rw [fourierCoeff_signVal_parityOn, ite_eq_right hUS]
  norm_num

end Cslib.MachineLearning.StatisticalQuery
