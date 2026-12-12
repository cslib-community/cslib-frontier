/-
Copyright (c) 2026 Karn Seth, Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.NIH.Hellinger
public import CslibFrontier.Probability.MutualInformation
public import Mathlib.Basic.Real.ENatENNReal
import CslibFrontier.Probability.JensenShannon
import CslibFrontier.Probability.MutualInformation.DataProcessing
import CslibFrontier.Probability.MutualInformation.DirectSum
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal `Ω(n / t)` multiparty number-in-hand set disjointness lower bounds

This module proves the optimal `Ω(n / t)` randomized communication-complexity lower bound for
`t`-party number-in-hand (NIH) set disjointness (`DISJ_{n, t}`), even under the strict
unique-intersection promise (`UniqueDisjointDomain t n`), over the canonical `ViewProtocol` /
`NIH.view` layer in `CslibFrontier.Computability.Communication.NIH.Protocol`. It combines the
information-statistics direct-sum framework of Bar-Yossef, Jayram, Kumar and Sivakumar
[BarYossefJayramKumarSivakumar2004, Section 5 (Theorem 5.6, Corollary 5.7); Section 6,
Lemmas 6.2–6.5; Section 7, Theorem 7.1] with Jayram's *Hellinger Strikes Back* multiparty
Hellinger inequality [Jayram2009], sharpening the `Ω(n / t²)` bound of
[BarYossefJayramKumarSivakumar2004, Section 7, Theorem 7.1] to the optimal `Ω(n / t)`:

1. **External information cost (`externalInfoCost_le_depth`, `condExternalInfoCost_le_depth`):**
   - For every deterministic NIH protocol `p : ViewProtocol X Z`,
     `I(X; p.leaf view X) ≤ p.depth`, and for any finite mixture of input slice distributions, the
     conditional external information cost of a public-coin NIH protocol `π` is at most `π.depth`.
2. **Multiparty Cut-and-Paste & Jayram's Hellinger theorem:**
   - Under any product input distribution `ν`, the leaf-transcript law `leafDist p ν` factors
     across players (`∏ i, ν i (p.leafSide l i)`), giving exact multiparty Hellinger Cut-and-Paste
     for disjoint player subsets `A, B` (`bhattacharyya_leafDist_cutAndPaste`,
     `hellingerSq_leafDist_cutAndPaste`).
   - Iterating the Hilbert-space variance bound over the `2 ^ m - 1` XOR-induced perfect matchings
     of `BitString m` and padding arbitrary `t` with empty subsets proves Jayram's optimal
     star-vs-diagonal Hellinger inequality (`hellingerSq_leafDist_le_four_mul_sum`):
     `h²(leafDist p μ₀, leafDist p μ₁) ≤ 4 * ∑ j, h²(leafDist p μ₀, leafDist p (update μ₀ j _))`
     for every `t : ℕ` [Jayram2009], and at `t = 2` the sharp constant `2`
     (`hellingerSq_leafDist_le_two_mul_sum`, [BarYossefJayramKumarSivakumar2004, Section 6,
     Lemma 6.4]).
3. **Collapsing direct sum & optimal `Ω(n / t)` unique-disjointness lower bounds:**
   - Using the `t`-party collapsing distribution (`collapsingBitDist`, `collapsingSlice`) and
     super-additivity of mutual information over independent coordinates
     [BarYossefJayramKumarSivakumar2004, Section 5, Theorem 5.6, Corollary 5.7], every public-coin
     NIH protocol solving `t`-party disjointness on `UniqueDisjointDomain t n` (`2 ≤ t`) with error
     `0 ≤ ε ≤ 1 / 2` satisfies:
     * conditional information bound
       `n * (√(1 - ε) - √ε)² / (4 * t) ≤ condExternalInfoCost π ...`
       (`uniqueDisjoint_condExternalInfoCost_ge`);
     * worst-case communication bound
       `n * (√(1 - ε) - √ε)² / (4 * t) ≤ ViewProtocol.PublicCoin.ecomplexity view ...`
       (`uniqueDisjoint_ecomplexity_ge`, `le_depth_of_solves_uniqueDisjoint`);
     * explicit `1 / 3`-error natural-number bound `n ≤ 72 * t * c`
       (`le_depth_of_solves_uniqueDisjoint_one_third`);
     * and the corresponding total-domain lower bounds for `disjointness t n`
       (`disjointness_ecomplexityFun_ge`, `le_depth_of_solves_disjointness_one_third`).

## Main definitions

* `Cslib.Communication.NIH.condExternalInfoCost`: conditional external information cost of a
  public-coin NIH protocol over a mixture of input slice distributions.
* `Cslib.Communication.NIH.leafDist`: leaf-transcript distribution of an NIH protocol under
  independent player input distributions.
* `Cslib.Communication.NIH.mixDist`: subset-indexed product distribution interpolating `μ₀` and
  `μ₁`.
* `Cslib.Communication.NIH.disjointness`, `Cslib.Communication.NIH.UniqueDisjointDomain`: `t`-party
  set disjointness on `BitString n` and its unique-intersection promise domain
  [BarYossefJayramKumarSivakumar2004, Section 7].
* `Cslib.Communication.NIH.collapsingBitDist`, `Cslib.Communication.NIH.collapsingSlice`,
  `Cslib.Communication.NIH.collapsingIndexDist`: the `t`-party collapsing coordinate,
  `n`-coordinate slice, and uniform index distributions.

## Main results

* `Cslib.Communication.NIH.externalInfoCost_le_depth`,
  `Cslib.Communication.NIH.condExternalInfoCost_le_depth`: external information cost is bounded by
  protocol depth.
* `Cslib.Communication.NIH.bhattacharyya_leafDist_cutAndPaste`,
  `Cslib.Communication.NIH.hellingerSq_leafDist_cutAndPaste`: multiparty Hellinger Cut-and-Paste
  for disjoint player subsets.
* `Cslib.Communication.NIH.hellingerSq_leafDist_le_four_mul_sum`,
  `Cslib.Communication.NIH.hellingerSq_leafDist_le_two_mul_sum`: Jayram's multiparty
  star-vs-diagonal squared Hellinger inequality
  (`h²(μ₀, μ₁) ≤ 4 * ∑ j, h²(μ₀, update μ₀ j (μ₁ j))`) [Jayram2009] and the sharp `t = 2` constant
  `2` [BarYossefJayramKumarSivakumar2004, Section 6, Lemma 6.4].
* `Cslib.Communication.NIH.uniqueDisjoint_condExternalInfoCost_ge_of_hellingerSq_le`: parameterized
  direct-sum step yielding `n * (√(1 - ε) - √ε)² / (C * t)` from any constant-`C` star-vs-diagonal
  squared Hellinger bound.
* `Cslib.Communication.NIH.uniqueDisjoint_condExternalInfoCost_ge`,
  `Cslib.Communication.NIH.uniqueDisjoint_ecomplexity_ge`,
  `Cslib.Communication.NIH.le_depth_of_solves_uniqueDisjoint`,
  `Cslib.Communication.NIH.le_depth_of_solves_uniqueDisjoint_one_third`: optimal `Ω(n / t)`
  information and communication lower bounds for `t`-party unique set disjointness
  [BarYossefJayramKumarSivakumar2004, Section 5 (Theorem 5.6, Corollary 5.7); Section 7,
  Theorem 7.1], [Jayram2009].
* `Cslib.Communication.NIH.disjointness_ecomplexityFun_ge`,
  `Cslib.Communication.NIH.le_depth_of_solves_disjointness_one_third`: total-domain `Ω(n / t)`
  lower bounds for `t`-party set disjointness.

## References

* [Z. Bar-Yossef, T. S. Jayram, R. Kumar, and D. Sivakumar, *An information statistics approach
  to data stream and communication complexity*, Section 5 (Theorem 5.6, Corollary 5.7); Section 6,
  Lemmas 6.2–6.5; Section 7, Theorem 7.1][BarYossefJayramKumarSivakumar2004].
* [T. S. Jayram, *Hellinger strikes back: a note on the multi-party information complexity of
  AND*][Jayram2009].
-/

public section

namespace Cslib.Communication.NIH

open Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators ENNReal

private lemma prod_one_sub_inv_two_pow_ge (m : ℕ) :
    (1 : ℝ) / 4 ≤ ∏ k ∈ Finset.range m, (1 - ((2 : ℝ)⁻¹) ^ (k + 1)) := by
  cases m with
  | zero => norm_num
  | succ m =>
    have htail : ∀ r : ℕ, (1 : ℝ) / 2 + ((2 : ℝ)⁻¹) ^ (r + 1) ≤
        ∏ k ∈ Finset.range r, (1 - ((2 : ℝ)⁻¹) ^ (k + 2)) := by
      intro r
      induction r with
      | zero => norm_num
      | succ r ih =>
        rw [Finset.prod_range_succ]
        have hpos : 0 ≤ 1 - ((2 : ℝ)⁻¹) ^ (r + 2) := by
          have : ((2 : ℝ)⁻¹) ^ (r + 2) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
          linarith
        have h1 : ((1 : ℝ) / 2 + ((2 : ℝ)⁻¹) ^ (r + 1)) * (1 - ((2 : ℝ)⁻¹) ^ (r + 2)) ≤
            (∏ k ∈ Finset.range r, (1 - ((2 : ℝ)⁻¹) ^ (k + 2))) *
              (1 - ((2 : ℝ)⁻¹) ^ (r + 2)) :=
          mul_le_mul_of_nonneg_right ih hpos
        have hpow : ((2 : ℝ)⁻¹) ^ (r + 1) = 2 * ((2 : ℝ)⁻¹) ^ (r + 2) := by
          rw [pow_succ]
          ring
        have hsq : ((2 : ℝ)⁻¹) ^ (r + 2) ≤ 1 / 4 := by
          have : ((2 : ℝ)⁻¹) ^ (r + 2) ≤ ((2 : ℝ)⁻¹) ^ 2 :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
          linarith [show ((2 : ℝ)⁻¹) ^ 2 = (1 : ℝ) / 4 by norm_num]
        have hnn : 0 ≤ ((2 : ℝ)⁻¹) ^ (r + 2) := by positivity
        nlinarith
    rw [Finset.prod_range_succ']
    have h0 : 1 - ((2 : ℝ)⁻¹) ^ (0 + 1) = 1 / 2 := by norm_num
    rw [h0]
    have ht := htail m
    have hnn : 0 ≤ ((2 : ℝ)⁻¹) ^ (m + 1) := by positivity
    nlinarith

/-- **Jayram's multiparty Hellinger inequality (*Hellinger Strikes Back*):** for every `t : ℕ`,
every deterministic `t`-party NIH protocol `p`, and all product input distributions `μ₀, μ₁`,
`h²(leafDist p μ₀, leafDist p μ₁) ≤ 4 * ∑ j, h²(leafDist p μ₀, leafDist p (update μ₀ j (μ₁ j)))`
[Jayram2009]. -/
theorem hellingerSq_leafDist_le_four_mul_sum {Z : Type*}
    {t : ℕ} {X : Fin t → Type*} [∀ i, Finite (X i)]
    (p : ViewProtocol X Z) (μ₀ μ₁ : ∀ i, PMF (X i)) :
    hellingerSq (leafDist p μ₀) (leafDist p μ₁) ≤
      4 * ∑ j : Fin t, hellingerSq (leafDist p μ₀) (leafDist p (Function.update μ₀ j (μ₁ j))) := by
  have h1 := prod_mul_hellingerSq_leafDist_le p μ₀ μ₁
  have h2 := mul_le_mul_of_nonneg_right (prod_one_sub_inv_two_pow_ge (Nat.clog 2 t))
    (hellingerSq_nonneg (leafDist p μ₀) (leafDist p μ₁))
  linarith

universe u v w

variable {ι : Type u} {X : ι → Type v} {Z : Type w}

/-! ### Section 1: External information cost bound by protocol depth -/

/-- The external information cost `I(X; p.leaf view X)` of a deterministic NIH protocol is at most
its depth `p.depth`. -/
theorem externalInfoCost_le_depth [Finite (∀ i, X i)]
    (p : ViewProtocol X Z) (μ : PMF (∀ i, X i)) :
    mutualInfo (μ.map fun x => (x, p.leaf view x)) ≤ p.depth := by
  have h1 : mutualInfo (μ.map fun x => (x, p.leaf view x)) ≤
      entropy ((μ.map fun x => (x, p.leaf view x)).map Prod.snd) :=
    mutualInfo_le_entropy_map_snd _
  have h2 : entropy ((μ.map fun x => (x, p.leaf view x)).map Prod.snd) ≤
      Real.logb 2 (Fintype.card (Fin p.leafCount)) :=
    entropy_le_log_card _
  have hcard : (Fintype.card (Fin p.leafCount) : ℝ) ≤ (2 : ℝ) ^ p.depth := by
    rw [Fintype.card_fin]
    exact_mod_cast p.leafCount_le_two_pow_depth
  have hpos : (0 : ℝ) < (Fintype.card (Fin p.leafCount) : ℝ) := by
    rw [Fintype.card_fin]
    exact_mod_cast p.leafCount_pos
  have h3 : Real.logb 2 (Fintype.card (Fin p.leafCount)) ≤ p.depth := by
    calc Real.logb 2 (Fintype.card (Fin p.leafCount))
        ≤ Real.logb 2 ((2 : ℝ) ^ p.depth) := Real.logb_le_logb_of_le (by norm_num) hpos hcard
      _ = p.depth := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  linarith

/-- Conditional external information cost of a public-coin NIH protocol `π` over a finite mixture of
input slice distributions `slice : κ → PMF (∀ i, X i)` weighted by `ζ : PMF κ`:
`∑ d, ζ d * ∑' p, π p * I(X; p.leaf view X | D = d)`. -/
noncomputable def condExternalInfoCost {κ : Type*} [Fintype κ] [Finite (∀ i, X i)]
    (π : ViewProtocol.PublicCoin X Z) (ζ : PMF κ) (slice : κ → PMF (∀ i, X i)) : ℝ≥0∞ :=
  ∑ d, ζ d * ∑' p, π p * ENNReal.ofReal (mutualInfo ((slice d).map fun x => (x, p.leaf view x)))

theorem condExternalInfoCost_eq {κ : Type*} [Fintype κ] [Finite (∀ i, X i)]
    (π : ViewProtocol.PublicCoin X Z) (ζ : PMF κ) (slice : κ → PMF (∀ i, X i)) :
    condExternalInfoCost π ζ slice =
      ∑ d, ζ d * ∑' p, π p *
        ENNReal.ofReal (mutualInfo ((slice d).map fun x => (x, p.leaf view x))) := by
  rw [condExternalInfoCost]

/-- The conditional external information cost of a public-coin NIH protocol is at most its depth. -/
theorem condExternalInfoCost_le_depth {κ : Type*} [Fintype κ] [Finite (∀ i, X i)]
    (π : ViewProtocol.PublicCoin X Z) (ζ : PMF κ) (slice : κ → PMF (∀ i, X i)) :
    condExternalInfoCost π ζ slice ≤ (π.depth : ℝ≥0∞) := by
  rw [condExternalInfoCost]
  calc ∑ d, ζ d * ∑' p, π p *
          ENNReal.ofReal (mutualInfo ((slice d).map fun x => (x, p.leaf view x)))
      ≤ ∑ d, ζ d * ∑' p, π p * (π.depth : ℝ≥0∞) := by
        refine Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left ?_ zero_le
        refine Summable.tsum_le_tsum (fun p => ?_) CompleteLattice.summable CompleteLattice.summable
        by_cases hp : p ∈ π.support
        · refine mul_le_mul_of_nonneg_left ?_ zero_le
          have hd : (p.depth : ℝ≥0∞) ≤ (π.depth : ℝ≥0∞) := by
            have := ViewProtocol.PublicCoin.depth_le_depth hp
            exact_mod_cast this
          have hle : ENNReal.ofReal (mutualInfo ((slice d).map fun x => (x, p.leaf view x))) ≤
              (p.depth : ℝ≥0∞) := by
            calc ENNReal.ofReal (mutualInfo ((slice d).map fun x => (x, p.leaf view x)))
                ≤ ENNReal.ofReal (p.depth : ℝ) :=
                  ENNReal.ofReal_le_ofReal (externalInfoCost_le_depth p (slice d))
              _ = (p.depth : ℝ≥0∞) := ENNReal.ofReal_natCast p.depth
          exact hle.trans hd
        · simp [(PMF.apply_eq_zero_iff π p).mpr hp]
    _ = ∑ d, ζ d * (π.depth : ℝ≥0∞) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [ENNReal.tsum_mul_right, π.tsum_coe, one_mul]
    _ = (π.depth : ℝ≥0∞) := by
        have hζ : ∑ d, ζ d = 1 := by simpa only [tsum_fintype] using ζ.tsum_coe
        rw [← Finset.sum_mul, hζ, one_mul]

/-! ### Section 2: Multiparty set disjointness and `Ω(n / t)` lower bounds -/

/-- `t`-party set disjointness on `n`-bit strings: returns `true` iff no coordinate `i : Fin n`
is `true` for all `t` players simultaneously. -/
@[expose] def disjointness (t n : ℕ) (x : Fin t → BitString n) : Bool :=
  decide (∀ i : Fin n, ∃ j : Fin t, x j i = false)

/-- The **unique-intersection promise domain** for `t`-party set disjointness on `n`-bit strings:
every coordinate has either at most one `true` bit across the `t` players or all `t` bits `true`,
and at most one coordinate has all `t` bits `true`
[BarYossefJayramKumarSivakumar2004, Section 7]. -/
@[expose] def UniqueDisjointDomain (t n : ℕ) : Set (Fin t → BitString n) :=
  {x | (∀ i : Fin n,
          (∀ j₁ j₂ : Fin t, x j₁ i = true → x j₂ i = true → j₁ = j₂) ∨
            (∀ j : Fin t, x j i = true)) ∧
       (∀ i₁ i₂ : Fin n,
          (∀ j : Fin t, x j i₁ = true) → (∀ j : Fin t, x j i₂ = true) → i₁ = i₂)}

/-- Single-coordinate `t`-party collapsing distribution: player `d` receives a uniform random bit
while every other player `j ≠ d` deterministically receives `false`. -/
noncomputable def collapsingBitDist (t : ℕ) (d : Fin t) : PMF (Fin t → Bool) :=
  (PMF.uniformOfFintype Bool).map fun b j => if j = d then b else false

/-- `n`-coordinate `t`-party collapsing slice distribution for player-assignment vector
`d : Fin n → Fin t`. -/
noncomputable def collapsingSlice (t n : ℕ) (d : Fin n → Fin t) : PMF (Fin t → BitString n) :=
  (PMF.pi fun i => collapsingBitDist t (d i)).map fun w j i => w i j

/-- Uniform distribution over collapsing player-assignment vectors `Fin n → Fin t` for `0 < t`. -/
noncomputable def collapsingIndexDist {t : ℕ} (ht : 0 < t) (n : ℕ) : PMF (Fin n → Fin t) :=
  @PMF.uniformOfFintype (Fin n → Fin t) _ ⟨fun _ => ⟨0, ht⟩⟩

theorem collapsingIndexDist_apply {t : ℕ} (ht : 0 < t) (n : ℕ) (d : Fin n → Fin t) :
    collapsingIndexDist ht n d = (Fintype.card (Fin n → Fin t) : ℝ≥0∞)⁻¹ := by
  rw [collapsingIndexDist, PMF.uniformOfFintype_apply]

private lemma collapsingBitDist_eq_pi (t : ℕ) (d : Fin t) :
    collapsingBitDist t d =
      PMF.pi fun j => if j = d then PMF.uniformOfFintype Bool else PMF.pure false := by
  ext v
  rw [pi_apply, collapsingBitDist, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  by_cases hall : ∀ j ≠ d, v j = false
  · have hprod :
        (∏ j : Fin t, (if j = d then PMF.uniformOfFintype Bool else PMF.pure false) (v j)) =
        PMF.uniformOfFintype Bool (v d) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d)]
      simp only [↓reduceIte]
      have hrest : ∏ j ∈ Finset.univ.erase d,
            (if j = d then PMF.uniformOfFintype Bool else PMF.pure false) (v j) = 1 := by
        refine Finset.prod_eq_one fun j hj => ?_
        have hne : j ≠ d := Finset.ne_of_mem_erase hj
        simp [hne, hall j hne]
      rw [hrest, mul_one]
    rw [hprod]
    cases hvd : v d
    · have h1 : v = fun j => if j = d then false else false := by
        funext j; by_cases h : j = d <;> simp [h, hvd, hall]
      have h2 : v ≠ fun j => if j = d then true else false := fun heq => by
        have := congrFun heq d; simp [hvd] at this
      rw [ite_eq_right h2, ite_eq_left h1, zero_add]
    · have h1 : v ≠ fun j => if j = d then false else false := fun heq => by
        have := congrFun heq d; simp [hvd] at this
      have h2 : v = fun j => if j = d then true else false := by
        funext j; by_cases h : j = d <;> simp [h, hvd, hall]
      rw [ite_eq_right h1, ite_eq_left h2, add_zero]
  · push Not at hall
    obtain ⟨j₀, hj₀ne, hj₀⟩ := hall
    have hprod :
        ∏ j : Fin t, (if j = d then PMF.uniformOfFintype Bool else PMF.pure false) (v j) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      simp [hj₀ne, hj₀]
    rw [hprod]
    have hne (b : Bool) : v ≠ fun j => if j = d then b else false := fun heq => by
      have := congrFun heq j₀
      simp [hj₀ne, hj₀] at this
    rw [ite_eq_right (hne true), ite_eq_right (hne false), add_zero]

/-- For a fixed assignment vector `d`, the collapsing slice factors across players and coordinates:
player `j` gets a uniform bit at coordinates `i` with `j = d i` and `false` elsewhere. -/
theorem collapsingSlice_eq_pi (t n : ℕ) (d : Fin n → Fin t) :
    collapsingSlice t n d =
      PMF.pi fun j : Fin t =>
        PMF.pi fun i : Fin n =>
          if j = d i then PMF.uniformOfFintype Bool else PMF.pure false := by
  ext x
  let e : (Fin n → Fin t → Bool) ≃ (Fin t → BitString n) := Equiv.piComm _
  change (PMF.pi fun i => collapsingBitDist t (d i)).map e x = _
  rw [map_equiv_apply, pi_apply, pi_apply]
  simp_rw [collapsingBitDist_eq_pi, pi_apply]
  exact Finset.prod_comm

private lemma mutualInfo_bitVec_le {t : ℕ} {β : Type*} [Finite β]
    (ν : PMF ((Fin t → Bool) × β)) : mutualInfo ν ≤ t := by
  refine (mutualInfo_le_entropy_map_fst ν).trans ((entropy_le_log_card _).trans ?_)
  have hcard : (Fintype.card (Fin t → Bool) : ℝ) = (2 : ℝ) ^ t := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; rfl
  rw [hcard, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

private noncomputable def coordBitDist {t n : ℕ} (j : Fin n) (dRest : Fin n → Fin t) (b : Bool) :
    ∀ _ : Fin t, PMF (BitString n) :=
  fun k => PMF.pi fun i =>
    if i = j then PMF.pure b
    else if k = dRest i then PMF.uniformOfFintype Bool else PMF.pure false

private lemma mem_support_coordBitDist {t n : ℕ} (j : Fin n) (dRest : Fin n → Fin t) (b : Bool)
    {x : Fin t → BitString n} (hx : x ∈ (PMF.pi (coordBitDist j dRest b)).support) :
    (∀ k, x k j = b) ∧ (∀ i ≠ j, ∀ k, k ≠ dRest i → x k i = false) := by
  rw [mem_support_pi_iff] at hx
  refine ⟨fun k => ?_, fun i hij k hkd => ?_⟩
  · have hk := hx k
    simp only [coordBitDist, mem_support_pi_iff] at hk
    simpa using hk j
  · have hk := hx k
    simp only [coordBitDist, mem_support_pi_iff] at hk
    simpa [hij, hkd] using hk i

private lemma coord_err_le {t n : ℕ}
    (π : ViewProtocol.PublicCoin (fun _ : Fin t => BitString n) Bool) {ε : ℝ}
    (hsolves : π.Solves view ε (fun x b => disjointness t n x = b) (UniqueDisjointDomain t n))
    (ν : ∀ _ : Fin t, PMF (BitString n)) (target : Bool)
    (htarg : ∀ x ∈ (PMF.pi ν).support,
      x ∈ UniqueDisjointDomain t n ∧ disjointness t n x = target) :
    ((π.bind fun p => (leafDist p ν).map p.leafOutput) (!target)).toReal ≤ ε := by
  let outOf (p : ViewProtocol (fun _ : Fin t => BitString n) Bool) : PMF Bool :=
    (leafDist p ν).map p.leafOutput
  have hout_eq (p : ViewProtocol (fun _ : Fin t => BitString n) Bool) :
      outOf p = (PMF.pi ν).map (p.run view) := by
    dsimp only [outOf]
    rw [leafDist_eq, PMF.map_comp]
    congr 1
    funext x
    exact (p.run_eq_leafOutput_leaf view x).symm
  have hswap : (π.bind outOf) (!target) =
      ∑ x : Fin t → BitString n,
        (PMF.pi ν x) * π.toOuterMeasure {p | p.run view x ≠ target} := by
    rw [PMF.bind_apply]
    have h1 (p : ViewProtocol (fun _ : Fin t => BitString n) Bool) :
        outOf p (!target) =
          ∑ x : Fin t → BitString n, (PMF.pi ν x) * if p.run view x = !target then 1 else 0 := by
      rw [hout_eq, PMF.map_apply, tsum_fintype]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hr : p.run view x = !target
      · rw [ite_eq_left hr, ite_eq_left hr.symm, mul_one]
      · rw [ite_eq_right hr, ite_eq_right (Ne.symm hr), mul_zero]
    simp_rw [h1, Finset.mul_sum]
    rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [toOuterMeasure_eq_tsum_mul_indicator, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun p => ?_
    have hne_iff : p.run view x ≠ target ↔ p.run view x = !target := by
      cases p.run view x <;> cases target <;> decide
    by_cases hr : p.run view x = !target
    · have hmem : p ∈ {q : ViewProtocol (fun _ : Fin t => BitString n) Bool |
          q.run view x ≠ target} :=
        hne_iff.mpr hr
      rw [ite_eq_left hr, Set.indicator_of_mem hmem, Pi.one_apply, mul_one, mul_one]
      ring
    · have hnot : p ∉ {q : ViewProtocol (fun _ : Fin t => BitString n) Bool |
          q.run view x ≠ target} :=
        fun h => hr (hne_iff.mp h)
      rw [ite_eq_right hr, Set.indicator_of_notMem hnot, mul_zero, mul_zero, mul_zero]
  change ((π.bind outOf) (!target)).toReal ≤ ε
  rw [hswap, ENNReal.toReal_sum (fun _ _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (toOuterMeasure_ne_top _ _))]
  simp_rw [ENNReal.toReal_mul]
  refine sum_toReal_mul_le_of_support (PMF.pi ν) fun x hx => ?_
  obtain ⟨hdom, hval⟩ := htarg x hx
  have hs := (ViewProtocol.PublicCoin.solves_iff.mp hsolves) x hdom
  have hset : {p : ViewProtocol (fun _ : Fin t => BitString n) Bool |
      p.run view x ≠ target} = {p | ¬target = p.run view x} := by ext p; simp [eq_comm]
  rw [hset]
  simpa only [ViewProtocol.PublicCoin.errorProb_eq, PMF.errorProb, hval] using hs

private lemma coord_jensenShannon_eq {t n : ℕ} (j : Fin n) (dRest : Fin n → Fin t) (a : Fin t)
    (p : ViewProtocol (fun _ : Fin t => BitString n) Bool) :
    jensenShannon (leafDist p (coordBitDist j dRest false))
        (leafDist p
          (Function.update (coordBitDist j dRest false) a (coordBitDist j dRest true a))) =
      mutualInfo ((collapsingSlice t n (Function.update dRest j a)).map
        fun x => ((fun k => x k j), p.leaf view x)) := by
  let μ0 := coordBitDist j dRest false
  let μ1 := coordBitDist j dRest true
  let law := (PMF.uniformOfFintype Bool).bind fun b =>
    (leafDist p (if b then Function.update μ0 a (μ1 a) else μ0)).map (b, ·)
  have hslice : collapsingSlice t n (Function.update dRest j a) =
      (PMF.uniformOfFintype Bool).bind fun b =>
        PMF.pi (if b then Function.update μ0 a (μ1 a) else μ0) := by
    ext x
    rw [collapsingSlice_eq_pi, pi_apply, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    have hsplit_q (q : PMF Bool) :
        (∏ k : Fin t, (PMF.pi fun i : Fin n =>
            if i = j then (if k = a then q else PMF.pure false)
            else if k = dRest i then PMF.uniformOfFintype Bool else PMF.pure false) (x k)) =
          q (x a j) *
            (∏ i ∈ Finset.univ.erase j,
              (if a = dRest i then PMF.uniformOfFintype Bool else PMF.pure false) (x a i)) *
            ∏ k ∈ Finset.univ.erase a,
              ∏ i : Fin n,
                (if i = j then PMF.pure false
                 else if k = dRest i then PMF.uniformOfFintype Bool else PMF.pure false)
                  (x k i) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
      congr 1
      · rw [pi_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        simp only [↓reduceIte]
        congr 1
        exact Finset.prod_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
      · refine Finset.prod_congr rfl fun k hk => ?_
        rw [pi_apply]
        exact Finset.prod_congr rfl fun i _ => by simp [Finset.ne_of_mem_erase hk]
    have hlhs_eq :
        (∏ k : Fin t, (PMF.pi fun i : Fin n =>
            if k = Function.update dRest j a i then PMF.uniformOfFintype Bool else PMF.pure false)
              (x k)) =
          ∏ k : Fin t, (PMF.pi fun i : Fin n =>
            if i = j then (if k = a then PMF.uniformOfFintype Bool else PMF.pure false)
            else if k = dRest i then PMF.uniformOfFintype Bool else PMF.pure false) (x k) :=
      Finset.prod_congr rfl fun k _ => congrArg (fun ν => PMF.pi ν (x k)) (funext fun i => by
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij])
    have hrhs_eq (b : Bool) :
        (PMF.pi (if b then Function.update μ0 a (μ1 a) else μ0)) x =
          ∏ k : Fin t, (PMF.pi fun i : Fin n =>
            if i = j then (if k = a then PMF.pure b else PMF.pure false)
            else if k = dRest i then PMF.uniformOfFintype Bool else PMF.pure false) (x k) := by
      rw [pi_apply]
      refine Finset.prod_congr rfl fun k _ => ?_
      congr 1
      cases b <;> by_cases hka : k = a <;>
        simp [hka, μ0, μ1, coordBitDist, Function.update_of_ne]
    rw [hlhs_eq, hsplit_q, hrhs_eq true, hsplit_q, hrhs_eq false, hsplit_q]
    cases hxaj : x a j <;> simp [PMF.pure_apply, PMF.uniformOfFintype_apply] <;> ring
  have hlaw_eq :
      ((collapsingSlice t n (Function.update dRest j a)).map
        fun x => ((fun k => x k j), p.leaf view x)) =
      law.map (Prod.map (fun b k => if k = a then b else false) id) := by
    rw [hslice]
    simp only [law, leafDist_eq, PMF.map_bind, PMF.map_comp, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun b _ => ?_
    refine PMF.map_congr_on_support _ _ _ fun x hx => ?_
    congr 1
    ext k
    rw [mem_support_pi_iff] at hx
    have hk := hx k
    by_cases hka : k = a
    · subst hka
      cases b <;>
      · simp only [Bool.false_eq_true, ↓reduceIte, Function.update_self, μ0, μ1, coordBitDist,
          mem_support_pi_iff] at hk
        have hkj := hk j
        simpa using hkj
    · cases b <;>
      · simp only [Bool.false_eq_true, ↓reduceIte, Function.update_of_ne hka, μ0, coordBitDist,
          mem_support_pi_iff] at hk
        have hkj := hk j
        simpa [hka] using hkj
  have hlaw_if :
      ((PMF.uniformOfFintype Bool).bind fun b =>
        (cond b (leafDist p (Function.update μ0 a (μ1 a))) (leafDist p μ0)).map (b, ·)) = law :=
    PMF.bind_congr_on_support _ _ _ fun b _ => by cases b <;> rfl
  have hinj : Function.Injective (fun b : Bool => fun k : Fin t => if k = a then b else false) :=
    fun b₁ b₂ h => by simpa using congrFun h a
  rw [jensenShannon_eq_mutualInfo, hlaw_if, hlaw_eq,
    mutualInfo_map_prodMap law hinj Function.injective_id]

private lemma summable_coord_info_avg {t n : ℕ} (ht : 0 < t)
    (π : ViewProtocol.PublicCoin (fun _ : Fin t => BitString n) Bool)
    (j : Fin n) (d : Fin n → Fin t) :
    Summable fun p => (π p).toReal *
      ((∑ a : Fin t, mutualInfo ((collapsingSlice t n (Function.update d j a)).map
        fun x => ((fun k => x k j), p.leaf view x))) / t) := by
  have htpos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  exact Summable.of_nonneg_of_le
    (fun _ => mul_nonneg ENNReal.toReal_nonneg
      (div_nonneg (Finset.sum_nonneg fun _ _ => mutualInfo_nonneg _) htpos.le))
    (fun p => mul_le_mul_of_nonneg_left ((div_le_iff₀ htpos).mpr <| by
      simpa using Finset.sum_le_sum fun (a : Fin t) (_ : a ∈ Finset.univ) =>
        mutualInfo_bitVec_le (t := t) _) ENNReal.toReal_nonneg)
    ((summable_toReal π).mul_right (t : ℝ))

/-- Single-coordinate embedding lower bound: fixing coordinate `j` and the other players'
collapsing assignments `dRest`, any constant-`C` star-vs-diagonal squared Hellinger inequality
forces the average coordinate-`j` mutual information over the `t` choices of active player to be
at least `(√(1 - ε) - √ε)² / (C * t)`. -/
private lemma coord_info_avg_ge {t n : ℕ} (ht : 2 ≤ t) {C : ℝ} (hC : 0 < C)
    (hhell : ∀ (p : ViewProtocol (fun _ : Fin t => BitString n) Bool)
      (μ₀ μ₁ : Fin t → PMF (BitString n)),
      hellingerSq (leafDist p μ₀) (leafDist p μ₁) ≤
        C * ∑ a : Fin t, hellingerSq (leafDist p μ₀) (leafDist p (Function.update μ₀ a (μ₁ a))))
    (j : Fin n)
    (π : ViewProtocol.PublicCoin (fun _ : Fin t => BitString n) Bool) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (hsolves : π.Solves view ε (fun x b => disjointness t n x = b) (UniqueDisjointDomain t n))
    (dRest : Fin n → Fin t) :
    (Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 / (C * t) ≤
      ∑' p, (π p).toReal *
        ((∑ a : Fin t, mutualInfo ((collapsingSlice t n (Function.update dRest j a)).map
          fun x => ((fun k => x k j), p.leaf view x))) / t) := by
  have htpos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  let μ0 := coordBitDist j dRest false
  let μ1 := coordBitDist j dRest true
  have hex_ne (i : Fin n) : ∃ k : Fin t, k ≠ dRest i :=
    if h0 : (⟨0, by omega⟩ : Fin t) = dRest i then
      ⟨⟨1, by omega⟩, fun heq => by simpa [Fin.ext_iff] using heq.trans h0.symm⟩
    else ⟨⟨0, by omega⟩, h0⟩
  have hdom (b : Bool) (x : Fin t → BitString n)
      (hx : x ∈ (PMF.pi (coordBitDist j dRest b)).support) :
      x ∈ UniqueDisjointDomain t n ∧ disjointness t n x = !b := by
    obtain ⟨hjb, hrest⟩ := mem_support_coordBitDist j dRest b hx
    have huniq {i : Fin n} (hij : i ≠ j) {k₁ k₂ : Fin t} (h1 : x k₁ i = true)
        (h2 : x k₂ i = true) : k₁ = k₂ := by
      have hk (k : Fin t) (h : x k i = true) : k = dRest i :=
        by_contra fun hne => Bool.false_ne_true (hrest i hij k hne ▸ h)
      exact (hk k₁ h1).trans (hk k₂ h2).symm
    have hnot_all {i : Fin n} (hij : i ≠ j) : ∃ k : Fin t, x k i = false :=
      let ⟨k, hkne⟩ := hex_ne i
      ⟨k, hrest i hij k hkne⟩
    cases b
    · refine ⟨⟨fun i => Or.inl fun k₁ k₂ h1 h2 => ?_, fun i₁ _ hall => ?_⟩, ?_⟩
      · by_cases hij : i = j
        · exact (Bool.false_ne_true ((hij ▸ hjb k₁) ▸ h1)).elim
        · exact huniq hij h1 h2
      · obtain ⟨k, hk⟩ : ∃ k, x k i₁ = false :=
          if hij : i₁ = j then ⟨⟨0, by omega⟩, hij ▸ hjb ⟨0, by omega⟩⟩ else hnot_all hij
        exact (Bool.false_ne_true (hk.symm.trans (hall k))).elim
      · simp only [disjointness, Bool.not_false, decide_eq_true_eq]
        exact fun i => if hij : i = j then ⟨⟨0, by omega⟩, hij ▸ hjb _⟩ else hnot_all hij
    · have hall_eq {i : Fin n} (hall : ∀ k, x k i = true) : i = j := by
        by_contra hij
        obtain ⟨k, hk⟩ := hnot_all hij
        exact Bool.false_ne_true (hk.symm.trans (hall k))
      refine ⟨⟨fun i => if hij : i = j then Or.inr (hij ▸ hjb) else Or.inl fun _ _ => huniq hij,
        fun _ _ h1 h2 => (hall_eq h1).trans (hall_eq h2).symm⟩, ?_⟩
      simp only [disjointness, Bool.not_true, decide_eq_false_iff_not, not_forall]
      exact ⟨j, fun ⟨k, hk⟩ => Bool.false_ne_true (hk.symm.trans (hjb k))⟩
  let outOf (ν : ∀ _ : Fin t, PMF (BitString n))
      (p : ViewProtocol (fun _ : Fin t => BitString n) Bool) : PMF Bool :=
    (leafDist p ν).map p.leafOutput
  have h12 : (Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 ≤
      ∑' p, (π p).toReal * hellingerSq (outOf μ0 p) (outOf μ1 p) :=
    (sq_sqrt_sub_le_hellingerSq_bool hε0 hε (coord_err_le π hsolves μ0 true (hdom false))
      (coord_err_le π hsolves μ1 false (hdom true))).trans
      (hellingerSq_bind_le_sum π (outOf μ0) (outOf μ1))
  have hpt (p : ViewProtocol (fun _ : Fin t => BitString n) Bool) :
      hellingerSq (outOf μ0 p) (outOf μ1 p) ≤
        C * t * ((∑ a : Fin t, mutualInfo ((collapsingSlice t n (Function.update dRest j a)).map
          fun x => ((fun k => x k j), p.leaf view x))) / t) := by
    rw [mul_assoc, mul_div_cancel₀ _ htpos.ne']
    exact (hellingerSq_map_le _ _ p.leafOutput).trans <| (hhell p μ0 μ1).trans <|
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
        coord_jensenShannon_eq j dRest a p ▸ hellingerSq_le_jensenShannon _ _) hC.le
  have hs_lhs : Summable fun p => (π p).toReal * hellingerSq (outOf μ0 p) (outOf μ1 p) :=
    Summable.of_nonneg_of_le
      (fun _ => mul_nonneg ENNReal.toReal_nonneg (hellingerSq_nonneg _ _))
      (fun p => mul_le_of_le_one_right ENNReal.toReal_nonneg (hellingerSq_le_one _ _))
      (summable_toReal π)
  rw [div_le_iff₀' (mul_pos hC htpos)]
  refine h12.trans ?_
  rw [← tsum_mul_left]
  exact hs_lhs.tsum_le_tsum
    (fun p => (mul_le_mul_of_nonneg_left (hpt p) ENNReal.toReal_nonneg).trans_eq
      (mul_left_comm _ _ _))
    ((summable_coord_info_avg (by omega) π j dRest).mul_left (C * t))

private lemma sum_update_fin_avg {t n : ℕ} (ht : 0 < t) (j : Fin n)
    (f : (Fin n → Fin t) → ℝ) :
    ∑ d : Fin n → Fin t, (collapsingIndexDist ht n d).toReal *
        ((∑ a : Fin t, f (Function.update d j a)) / t) =
      ∑ d : Fin n → Fin t, (collapsingIndexDist ht n d).toReal * f d := by
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht
  have hconst (d : Fin n → Fin t) : (collapsingIndexDist ht n d).toReal = ((t : ℝ) ^ n)⁻¹ := by
    simp [collapsingIndexDist, PMF.uniformOfFintype_apply, Fintype.card_fin]
  simp_rw [hconst]
  let swapAt : (Fin n → Fin t) × Fin t ≃ (Fin n → Fin t) × Fin t :=
    { toFun := fun da => (Function.update da.1 j da.2, da.1 j)
      invFun := fun da => (Function.update da.1 j da.2, da.1 j)
      left_inv := fun ⟨d, a⟩ => by
        ext i
        · by_cases hi : i = j <;> simp [hi]
        · simp
      right_inv := fun ⟨d, a⟩ => by
        ext i
        · by_cases hi : i = j <;> simp [hi]
        · simp }
  have hsum_eq : ∑ d : Fin n → Fin t, ∑ a : Fin t, f (Function.update d j a) =
      (t : ℝ) * ∑ d : Fin n → Fin t, f d := by
    have h1 := Fintype.sum_equiv swapAt
      (fun da : (Fin n → Fin t) × Fin t => f (Function.update da.1 j da.2))
      (fun da : (Fin n → Fin t) × Fin t => f da.1)
      (fun _ => rfl)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h1
    rw [h1]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
  rw [← Finset.mul_sum, ← Finset.sum_div, hsum_eq, mul_div_cancel_left₀ _ htpos.ne',
    Finset.mul_sum]

private lemma condExternalInfoCost_eq_tsum {t : ℕ} {X : Fin t → Type*} [∀ i, Finite (X i)]
    {ι : Type*} [Fintype ι] (π : ViewProtocol.PublicCoin X Z) (ζ : PMF ι)
    (slice : ι → PMF (∀ i, X i)) :
    condExternalInfoCost π ζ slice =
      ∑' p, π p * ∑ d : ι, ζ d *
        ENNReal.ofReal (mutualInfo ((slice d).map fun x => (x, p.leaf view x))) := by
  rw [condExternalInfoCost]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine tsum_congr fun p => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => by ring

/-- Conditional direct-sum step for `t`-party unique set disjointness (parameterized by a
star-vs-diagonal Hellinger constant `C > 0`; see `uniqueDisjoint_condExternalInfoCost_ge` for the
unconditional `C = 4` theorem and `hellingerSq_leafDist_le_two_mul_sum` for `t = 2, C = 2`):
assuming every deterministic `t`-party NIH protocol on `BitString n` satisfies
`h²(leafDist p μ₀, leafDist p μ₁) ≤ C * ∑ a, h²(leafDist p μ₀, leafDist p (update μ₀ a (μ₁ a)))`,
every public-coin protocol solving `disjointness t n` on `UniqueDisjointDomain t n` with error
`0 ≤ ε ≤ 1 / 2` has conditional external information cost at least
`n * (√(1 - ε) - √ε)² / (C * t)`
[BarYossefJayramKumarSivakumar2004, Section 5 (Theorem 5.6, Corollary 5.7)]. -/
theorem uniqueDisjoint_condExternalInfoCost_ge_of_hellingerSq_le
    {t : ℕ} (ht : 2 ≤ t) (n : ℕ) {C : ℝ} (hC : 0 < C)
    (hhell : ∀ (p : ViewProtocol (fun _ : Fin t => BitString n) Bool)
      (μ₀ μ₁ : Fin t → PMF (BitString n)),
      hellingerSq (leafDist p μ₀) (leafDist p μ₁) ≤
        C * ∑ a : Fin t, hellingerSq (leafDist p μ₀) (leafDist p (Function.update μ₀ a (μ₁ a))))
    (π : ViewProtocol.PublicCoin (fun _ : Fin t => BitString n) Bool) {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (hsolves : π.Solves view ε (fun x b => disjointness t n x = b) (UniqueDisjointDomain t n)) :
    ENNReal.ofReal ((n : ℝ) * ((Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 / (C * t))) ≤
      condExternalInfoCost π (collapsingIndexDist (by omega : 0 < t) n) (collapsingSlice t n) := by
  let ζ := collapsingIndexDist (by omega : 0 < t) n
  let coordMI (j : Fin n) (d : Fin n → Fin t)
      (p : ViewProtocol (fun _ : Fin t => BitString n) Bool) : ℝ :=
    mutualInfo ((collapsingSlice t n d).map fun x => ((fun k => x k j), p.leaf view x))
  have hsup (p : ViewProtocol (fun _ : Fin t => BitString n) Bool) (d : Fin n → Fin t) :
      ∑ j : Fin n, coordMI j d p ≤
        mutualInfo ((collapsingSlice t n d).map fun x => (x, p.leaf view x)) := by
    let e : (Fin n → Fin t → Bool) ≃ (Fin t → BitString n) := Equiv.piComm _
    let ν : PMF ((Fin n → Fin t → Bool) × Fin p.leafCount) :=
      (PMF.pi fun i => collapsingBitDist t (d i)).map fun w => (w, p.leaf view (e w))
    have hfst : ν.map Prod.fst = PMF.pi fun i => collapsingBitDist t (d i) := by
      simp only [ν, PMF.map_comp, Function.comp_def]
      exact PMF.map_id _
    have hle : ∑ j : Fin n, mutualInfo (ν.map fun q => (q.1 j, q.2)) ≤ mutualInfo ν := by
      have hid : (ν.map fun ω => (ω.1, ω.2)) = ν := PMF.map_id ν
      simpa only [hid] using MutualInformation.mutualInfo_pi_ge_sum ν Prod.fst Prod.snd
        (fun i => collapsingBitDist t (d i)) hfst
    have hcoord (j : Fin n) : mutualInfo (ν.map fun q => (q.1 j, q.2)) = coordMI j d p := by
      simp only [coordMI, collapsingSlice, ν, PMF.map_comp]
      rfl
    have htot : mutualInfo ν =
        mutualInfo ((collapsingSlice t n d).map fun x => (x, p.leaf view x)) := by
      have hmap : ((collapsingSlice t n d).map fun x => (x, p.leaf view x)) =
          ν.map (Prod.map e id) := by
        simp only [collapsingSlice, ν, PMF.map_comp]
        rfl
      rw [hmap, mutualInfo_map_prodMap ν e.injective Function.injective_id]
    simp_rw [hcoord] at hle
    exact hle.trans_eq htot
  rw [condExternalInfoCost_eq_tsum]
  exact MutualInformation.ofReal_natCast_mul_le_tsum_sum_of_coord_avg π ζ coordMI
    (fun j d p => (∑ a : Fin t, coordMI j (Function.update d j a) p) / t)
    (fun p d => mutualInfo ((collapsingSlice t n d).map fun x => (x, p.leaf view x)))
    (M := (t : ℝ))
    (fun _ _ _ => mutualInfo_nonneg _)
    (fun _ _ _ => mutualInfo_bitVec_le _)
    (summable_coord_info_avg (by omega) π)
    (fun j p => sum_update_fin_avg (by omega : 0 < t) j (fun d => coordMI j d p))
    (fun j d => coord_info_avg_ge ht hC hhell j π hε₀ hε hsolves d)
    hsup

/-- **Optimal `Ω(n / t)` conditional external information lower bound for `t`-party unique set
disjointness:** for every `2 ≤ t`, `n : ℕ`, `0 ≤ ε ≤ 1 / 2`, and every public-coin NIH protocol `π`
solving `disjointness t n` on `UniqueDisjointDomain t n` with error at most `ε`,
`n * (√(1 - ε) - √ε)² / (4 * t) ≤ condExternalInfoCost π (collapsingIndexDist _ n)
 (collapsingSlice t n)`
[BarYossefJayramKumarSivakumar2004, Section 5 (Theorem 5.6, Corollary 5.7); Section 7,
Theorem 7.1], [Jayram2009]. -/
theorem uniqueDisjoint_condExternalInfoCost_ge {t : ℕ} (ht : 2 ≤ t) (n : ℕ)
    (π : ViewProtocol.PublicCoin (fun _ : Fin t => BitString n) Bool) {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (hsolves : π.Solves view ε (fun x b => disjointness t n x = b) (UniqueDisjointDomain t n)) :
    ENNReal.ofReal ((n : ℝ) * ((Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 / (4 * t))) ≤
      condExternalInfoCost π (collapsingIndexDist (by omega : 0 < t) n) (collapsingSlice t n) :=
  uniqueDisjoint_condExternalInfoCost_ge_of_hellingerSq_le ht n (by norm_num)
    hellingerSq_leafDist_le_four_mul_sum π hε₀ hε hsolves

/-- **Optimal `Ω(n / t)` public-coin NIH communication complexity lower bound for unique set
disjointness:** for every `2 ≤ t`, `n : ℕ`, and `0 ≤ ε ≤ 1 / 2`,
`n * (√(1 - ε) - √ε)² / (4 * t) ≤ ViewProtocol.PublicCoin.ecomplexity view ε
 (fun x b => disjointness t n x = b) (UniqueDisjointDomain t n)`
[BarYossefJayramKumarSivakumar2004, Section 5 (Theorem 5.6, Corollary 5.7); Section 7,
Theorem 7.1], [Jayram2009]. -/
theorem uniqueDisjoint_ecomplexity_ge {t : ℕ} (ht : 2 ≤ t) (n : ℕ) {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / 2) :
    ENNReal.ofReal ((n : ℝ) * ((Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 / (4 * t))) ≤
      (ViewProtocol.PublicCoin.ecomplexity view ε (fun x b => disjointness t n x = b)
        (UniqueDisjointDomain t n) : ℝ≥0∞) := by
  cases hc : ViewProtocol.PublicCoin.ecomplexity view ε (fun x b => disjointness t n x = b)
      (UniqueDisjointDomain t n) with
  | top => exact le_top
  | coe c =>
    obtain ⟨π, hπ, hdepth⟩ := ViewProtocol.PublicCoin.ecomplexity_le_iff.mp (le_of_eq hc)
    have h1 := (uniqueDisjoint_condExternalInfoCost_ge ht n π hε₀ hε hπ).trans
      (condExternalInfoCost_le_depth π _ _)
    have h2 : (π.depth : ℝ≥0∞) ≤ (c : ℝ≥0∞) := by exact_mod_cast hdepth
    exact h1.trans h2

/-- Real-valued depth lower bound for any public-coin NIH protocol solving `t`-party unique set
disjointness with error `0 ≤ ε ≤ 1 / 2` and worst-case depth at most `c`. -/
theorem le_depth_of_solves_uniqueDisjoint {t n c : ℕ} (ht : 2 ≤ t) {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (π : ViewProtocol.PublicCoin (fun _ : Fin t => BitString n) Bool)
    (hsolves : π.Solves view ε (fun x b => disjointness t n x = b) (UniqueDisjointDomain t n))
    (hdepth : π.depth ≤ c) :
    (n : ℝ) * ((Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 / (4 * t)) ≤ c := by
  have h1 := uniqueDisjoint_ecomplexity_ge ht n hε₀ hε
  have h2 : (ViewProtocol.PublicCoin.ecomplexity view ε (fun x b => disjointness t n x = b)
        (UniqueDisjointDomain t n) : ℝ≥0∞) ≤ (c : ℝ≥0∞) := by
    have := (ViewProtocol.PublicCoin.ecomplexity_le_depth hsolves).trans hdepth
    exact_mod_cast this
  have h3 : ENNReal.ofReal ((n : ℝ) * ((Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 / (4 * t))) ≤
      ENNReal.ofReal (c : ℝ) := by
    rw [ENNReal.ofReal_natCast]; exact h1.trans h2
  exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg c)).mp h3

private lemma one_div_eighteen_le_sq_sqrt_one_third :
    (1 : ℝ) / 18 ≤ (Real.sqrt (1 - 1 / 3) - Real.sqrt (1 / 3)) ^ 2 := by
  have hlt : 2 * Real.sqrt 2 < 17 / 6 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hexp : (Real.sqrt (1 - 1 / 3) - Real.sqrt (1 / 3)) ^ 2 = (3 - 2 * Real.sqrt 2) / 3 := by
    rw [sub_sq, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num), mul_assoc 2,
      ← Real.sqrt_mul (by norm_num)]
    have h9 : Real.sqrt ((1 - 1 / 3 : ℝ) * (1 / 3)) = Real.sqrt 2 / 3 := by
      rw [show (1 - 1 / 3 : ℝ) * (1 / 3) = 2 / 3 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [h9]
    ring
  linarith

/-- **Explicit `1 / 3`-error `Ω(n / t)` lower bound for `t`-party unique set disjointness:**
every public-coin NIH protocol solving `disjointness t n` on `UniqueDisjointDomain t n` (`2 ≤ t`)
with error at most `1 / 3` and depth at most `c` satisfies `n ≤ 72 * t * c`
[Jayram2009]. -/
theorem le_depth_of_solves_uniqueDisjoint_one_third {t n c : ℕ} (ht : 2 ≤ t)
    (π : ViewProtocol.PublicCoin (fun _ : Fin t => BitString n) Bool)
    (hsolves : π.Solves view (1 / 3) (fun x b => disjointness t n x = b) (UniqueDisjointDomain t n))
    (hdepth : π.depth ≤ c) :
    n ≤ 72 * t * c := by
  have hreal := le_depth_of_solves_uniqueDisjoint ht
    (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 : ℝ) / 3 ≤ 1 / 2)
    π hsolves hdepth
  have h18 := one_div_eighteen_le_sq_sqrt_one_third
  have htpos : (0 : ℝ) < 4 * t := by positivity
  have hdiv : (1 : ℝ) / (72 * t) ≤ (Real.sqrt (1 - 1 / 3) - Real.sqrt (1 / 3)) ^ 2 / (4 * t) := by
    rw [show (72 * t : ℝ) = 18 * (4 * t) by ring, div_le_div_iff₀ (by positivity) htpos]
    nlinarith
  have hmul : (n : ℝ) / (72 * t) ≤ c := by
    have := mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg n)
    linarith [show (n : ℝ) * ((1 : ℝ) / (72 * t)) = (n : ℝ) / (72 * t) by ring]
  have h72 : (n : ℝ) ≤ (72 * t * c : ℕ) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 72 * t)] at hmul
    cast_linarith
  exact_mod_cast h72

/-- **Optimal `Ω(n / t)` public-coin NIH communication complexity lower bound for total `t`-party
set disjointness:** for every `2 ≤ t`, `n : ℕ`, and `0 ≤ ε ≤ 1 / 2`,
`n * (√(1 - ε) - √ε)² / (4 * t) ≤ ViewProtocol.PublicCoin.ecomplexityFun view ε (disjointness t n)`
[BarYossefJayramKumarSivakumar2004, Section 7, Theorem 7.1],
[Jayram2009]. -/
theorem disjointness_ecomplexityFun_ge {t : ℕ} (ht : 2 ≤ t) (n : ℕ) {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / 2) :
    ENNReal.ofReal ((n : ℝ) * ((Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 / (4 * t))) ≤
      (ViewProtocol.PublicCoin.ecomplexityFun view ε (disjointness t n) : ℝ≥0∞) := by
  refine (uniqueDisjoint_ecomplexity_ge ht n hε₀ hε).trans ?_
  have hmono : ViewProtocol.PublicCoin.ecomplexity view ε (fun x b => disjointness t n x = b)
      (UniqueDisjointDomain t n) ≤
      ViewProtocol.PublicCoin.ecomplexityFun view ε (disjointness t n) :=
    ViewProtocol.PublicCoin.ecomplexity_mono (Set.subset_univ _)
  exact_mod_cast hmono

/-- Explicit `1 / 3`-error `Ω(n / t)` lower bound for total `t`-party set disjointness:
`n ≤ 72 * t * c` whenever `π` computes `disjointness t n` with error at most `1 / 3` and depth
at most `c`. -/
theorem le_depth_of_solves_disjointness_one_third {t n c : ℕ} (ht : 2 ≤ t)
    (π : ViewProtocol.PublicCoin (fun _ : Fin t => BitString n) Bool)
    (hsolves : π.Solves view (1 / 3) (fun x b => disjointness t n x = b) Set.univ)
    (hdepth : π.depth ≤ c) :
    n ≤ 72 * t * c :=
  le_depth_of_solves_uniqueDisjoint_one_third ht π (hsolves.mono le_rfl (Set.subset_univ _)) hdepth

end Cslib.Communication.NIH
