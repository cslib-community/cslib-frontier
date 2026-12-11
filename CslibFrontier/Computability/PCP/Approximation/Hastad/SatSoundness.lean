/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.Approximation.Hastad.SatTest
public import CslibFrontier.Computability.PCP.Approximation.LabelCover.Smooth
import CslibFrontier.Computability.PCP.Approximation.Hastad
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Multi-scale soundness of Håstad's 3-bit SAT test on smooth Label Cover

This module proves the multi-edge completeness and multi-scale soundness dichotomy of Håstad's
perfect-completeness 3-bit SAT test `3S_δ` (`Cslib.PCP.Hastad.satProb`) on smooth Label Cover
instances (`Cslib.PCP.Encoded.Graph.IsSmooth`). This is an intermediate analytic step toward
Håstad's Theorem 6.5 (NP-hardness of approximating satisfiable MAX-E3SAT within `8 / 7 - ε`,
tracked in `#8364`): it proves the multi-scale acceptance dichotomy for folded Long Code tables,
without constructing the polynomial-time E3-CNF reduction or proving NP-hardness.

1. **Graph-level and multi-scale acceptance (`graphSatProb`, `multiScaleSatProb`)**: averaging
   `satProb`, `pairCorr`, and `tripleCorr` over the edges of `g : Graph (β → γ)` and across a list
   of rational noise rates `a / q` (`a ∈ scales`). Matching Long Code tables for a satisfying
   labelling pass with probability `1` (`graphSatProb_longCode_of_satisfies`,
   `multiScaleSatProb_longCode_of_satisfies`).
2. **Smooth high-degree injection bound (`expect_highDegree_smallImage_le`)**: on any `ζ`-smooth
   graph (without requiring regularity), any per-vertex sub-probability distribution `w u` on
   characters `T : Finset β` puts at most `b ^ 2 * ζ` average mass on pairs `(i, T)` with
   `b ≤ #T` and `#(T.image π_i) < b`.
3. **Per-scale correlation bounds (`abs_graphPairCorr_le`, `abs_graphTripleCorr_le`)**: combining
   `CslibFrontier.Computability.PCP.Approximation.Hastad.SatTest` with
   `expect_highDegree_smallImage_le` and spectral decoding
   (`Cslib.PCP.Hastad.exists_labelling_of_spectralWeight`) bounds `|graphPairCorr g δ A|` by
   `kLow * δ + (1 - δ) ^ kHigh + kHigh ^ 2 * ζ` plus the middle-band Fourier weight in
   `(kLow, kHigh)`, and bounds `|graphTripleCorr g δ B A|` by
   `√(b * (1 - unsatVal)) + √((1 - δ) ^ b) + b ^ 2 * ζ`.
4. **Dyadic multi-scale schedule and dichotomy (`exists_dyadic_sat_params`,
   `gapSmoothLabelCover_sat_dichotomy`)**: adapting the multi-scale averaging of
   [Håstad, Section 6][Hastad2001] to smooth Label Cover with an explicit dyadic rational noise
   schedule `a / q = 2 ^ (-e j)` and pairwise disjoint middle bands `(kLow j, kHigh j)` collapses
   the averaged middle-band weight by Parseval's identity, showing that for every `τ > 0` there
   exist `q, scales, ζ, η` separating completeness `1` from soundness `7 / 8 + τ`.

## Main definitions

* `Cslib.PCP.Hastad.graphSatProb`, `Cslib.PCP.Hastad.graphPairCorr`,
  `Cslib.PCP.Hastad.graphTripleCorr`: edge-averaged acceptance probability and pair/triple
  correlations of `3S_δ` on a Label Cover instance.
* `Cslib.PCP.Hastad.multiScaleSatProb`: multi-scale average of `graphSatProb` across rational
  noise rates `a / q` (`a ∈ scales`).

## Main results

* `Cslib.PCP.Hastad.graphSatProb_longCode_of_satisfies`,
  `Cslib.PCP.Hastad.multiScaleSatProb_longCode_of_satisfies`: perfect completeness `= 1` on
  satisfiable Label Cover instances.
* `Cslib.PCP.Hastad.expect_highDegree_smallImage_le`: smooth high-degree image-collapse bound
  `≤ b ^ 2 * ζ` without regularity.
* `Cslib.PCP.Hastad.abs_graphPairCorr_le`, `Cslib.PCP.Hastad.abs_graphTripleCorr_le`: per-scale
  smooth Label Cover bounds on pair and triple correlations.
* `Cslib.PCP.Hastad.exists_dyadic_sat_params`: existence of a dyadic rational scale schedule and
  smoothness/soundness thresholds forcing `multiScaleSatProb ≤ 7 / 8 + τ`.
* `Cslib.PCP.Hastad.gapSmoothLabelCover_sat_dichotomy`: completeness `1` vs. soundness `7 / 8 + τ`
  dichotomy on smooth `GapLabelCover` instances.

## References

* [J. Håstad, *Some optimal inapproximability results*][Hastad2001], Section 6, Theorem 6.5 and
  Lemmas 6.6, 6.8, and 6.11 (author PDF pp. 42–48).
-/

public section

open Finset
open scoped BigOperators

namespace Cslib.PCP.Hastad

open Cslib.BitString Cslib.Complexity Cslib.PCP.Encoded

/-! ### Graph-level and multi-scale definitions -/

section Definitions

variable {β γ : Type} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

/-- Average acceptance probability of Håstad's 3-bit SAT test `3S_δ` across the edges of a Label
Cover instance `g : Graph (β → γ)`. -/
@[expose] noncomputable def graphSatProb (g : Graph (β → γ)) (δ : ℝ)
    (B : ℕ → (γ → Bool) → Bool) (A : ℕ → (β → Bool) → Bool) : ℝ :=
  𝔼 i : Fin g.edges.length,
    satProb g.edges[i].constraint δ (B g.edges[i].dst) (A g.edges[i].src)

/-- Average pair correlation of `3S_δ` across the edges of a Label Cover instance
`g : Graph (β → γ)`. -/
@[expose] noncomputable def graphPairCorr (g : Graph (β → γ)) (δ : ℝ)
    (A : ℕ → (β → Bool) → Bool) : ℝ :=
  𝔼 i : Fin g.edges.length, pairCorr g.edges[i].constraint δ (A g.edges[i].src)

/-- Average triple correlation of `3S_δ` across the edges of a Label Cover instance
`g : Graph (β → γ)`. -/
@[expose] noncomputable def graphTripleCorr (g : Graph (β → γ)) (δ : ℝ)
    (B : ℕ → (γ → Bool) → Bool) (A : ℕ → (β → Bool) → Bool) : ℝ :=
  𝔼 i : Fin g.edges.length,
    tripleCorr g.edges[i].constraint δ (B g.edges[i].dst) (A g.edges[i].src)

/-- Multi-scale average acceptance probability of `3S_{a / q}` over rational noise denominator `q`
and numerator list `scales`. -/
@[expose] noncomputable def multiScaleSatProb (g : Graph (β → γ)) (q : ℕ) (scales : List ℕ)
    (B : ℕ → (γ → Bool) → Bool) (A : ℕ → (β → Bool) → Bool) : ℝ :=
  (scales.map fun a : ℕ => graphSatProb g ((a : ℝ) / q) B A).sum / scales.length

/-- For folded (odd) tables on a nonempty Label Cover instance,
`graphSatProb g δ B A = 7 / 8 - graphPairCorr g δ A / 8 - graphTripleCorr g δ B A / 8`. -/
private theorem graphSatProb_eq_of_isOdd {g : Graph (β → γ)} (hg : g.edges ≠ []) (δ : ℝ)
    {B : ℕ → (γ → Bool) → Bool} (hB : ∀ w, IsOdd (B w))
    {A : ℕ → (β → Bool) → Bool} (hA : ∀ u, IsOdd (A u)) :
    graphSatProb g δ B A = 7 / 8 - graphPairCorr g δ A / 8 - graphTripleCorr g δ B A / 8 := by
  have hne : (univ : Finset (Fin g.edges.length)).Nonempty :=
    univ_nonempty_iff.2 ⟨⟨0, List.length_pos_of_ne_nil hg⟩⟩
  simp only [graphSatProb, graphPairCorr, graphTripleCorr,
    satProb_eq_of_isOdd _ _ (hB _) (hA _), expect_sub_distrib, expect_const hne, expect_div]

/-- **Multi-edge perfect completeness of `3S_δ`**: if `(ℓ, r)` satisfies every edge of a nonempty
Label Cover instance `g`, the matching Long Code tables pass `3S_δ` with probability `1`. -/
theorem graphSatProb_longCode_of_satisfies {g : Graph (β → γ)} (hg : g.edges ≠ []) (δ : ℝ)
    {ℓ : ℕ → β} {r : ℕ → γ} (hℓr : ∀ d ∈ g.edges, d.constraint (ℓ d.src) = r d.dst) :
    graphSatProb g δ (fun w => longCode (r w)) (fun u => longCode (ℓ u)) = 1 := by
  have hne : (univ : Finset (Fin g.edges.length)).Nonempty :=
    univ_nonempty_iff.2 ⟨⟨0, List.length_pos_of_ne_nil hg⟩⟩
  have hterm (i : Fin g.edges.length) :
      satProb g.edges[i].constraint δ (longCode (r g.edges[i].dst))
        (longCode (ℓ g.edges[i].src)) = 1 := by
    rw [← hℓr g.edges[i] (List.getElem_mem i.isLt), satProb_longCode]
  simp only [graphSatProb, hterm, expect_const hne]

/-- **Multi-scale perfect completeness of `3S_δ`**: if `(ℓ, r)` satisfies every edge of a nonempty
Label Cover instance `g` and `scales ≠ []`, the matching Long Code tables pass the multi-scale test
with probability `1`. -/
theorem multiScaleSatProb_longCode_of_satisfies {g : Graph (β → γ)} (hg : g.edges ≠ [])
    (q : ℕ) {scales : List ℕ} (hs : scales ≠ [])
    {ℓ : ℕ → β} {r : ℕ → γ} (hℓr : ∀ d ∈ g.edges, d.constraint (ℓ d.src) = r d.dst) :
    multiScaleSatProb g q scales (fun w => longCode (r w)) (fun u => longCode (ℓ u)) = 1 := by
  have hlen : (scales.length : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (List.length_pos_of_ne_nil hs).ne'
  simp only [multiScaleSatProb, graphSatProb_longCode_of_satisfies hg _ hℓr, List.map_const',
    List.sum_replicate, nsmul_eq_mul, mul_one, div_self hlen]

end Definitions

/-! ### Smooth high-degree injection bound -/

section SmoothInjection

/-- At a fixed left vertex `u` of a `ζ`-smooth graph `g`, any character `T : Finset β` with
`b ≤ T.card` suffers image collapse `(T.image π).card < b` on at most `b ^ 2 * ζ` times the
out-degree of `u` incident edges. -/
private theorem sum_smallImage_fiber_le {β γ : Type} [DecidableEq γ]
    (g : Graph (β → γ)) {ζ : ℝ} (hζ : 0 ≤ ζ) (hg : g.IsSmooth ζ) (u b : ℕ)
    {T : Finset β} (hTb : b ≤ T.card) :
    (∑ i ∈ univ.filter (fun i : Fin g.edges.length => g.edges[i].src = u),
      if (T.image g.edges[i].constraint).card < b then (1 : ℝ) else 0) ≤
      (b : ℝ) ^ 2 * ζ *
        ((univ.filter (fun i : Fin g.edges.length => g.edges[i].src = u)).card : ℝ) := by
  classical
  obtain ⟨T', hT'sub, hT'card⟩ := exists_subset_card_eq hTb
  set Eu := univ.filter (fun i : Fin g.edges.length => g.edges[i].src = u)
  have hpt (i : Fin g.edges.length) :
      (if (T.image g.edges[i].constraint).card < b then (1 : ℝ) else 0) ≤
        ∑ p ∈ T'.offDiag,
          if g.edges[i].constraint p.1 = g.edges[i].constraint p.2 then (1 : ℝ) else 0 := by
    split_ifs with hlt
    · have hnotinj : ¬ Set.InjOn g.edges[i].constraint T' := fun hinj => by
        have := (card_image_of_injOn hinj).symm.trans_le (card_le_card (image_subset_image hT'sub))
        omega
      rw [Set.InjOn] at hnotinj
      push Not at hnotinj
      obtain ⟨x₁, hx₁, x₂, hx₂, heq, hne⟩ := hnotinj
      have hmem : (x₁, x₂) ∈ T'.offDiag := mem_offDiag.2 ⟨hx₁, hx₂, hne⟩
      simpa only [heq, ↓reduceIte] using single_le_sum
        (f := fun p : β × β =>
          if g.edges[i].constraint p.1 = g.edges[i].constraint p.2 then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) hmem
    · exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hdeg : Eu.card = g.edges.countP (fun d => decide (d.src = u)) := by
    rw [List.countP_eq_card_filter_getElem]
    refine congrArg Finset.card (Finset.ext fun i => ?_)
    simp [Eu]
  have hpair (p : β × β) (hp : p ∈ T'.offDiag) :
      (∑ i ∈ Eu, if g.edges[i].constraint p.1 = g.edges[i].constraint p.2 then (1 : ℝ) else 0) ≤
        ζ * (Eu.card : ℝ) := by
    rw [sum_boole, hdeg]
    obtain ⟨_, _, hne⟩ := mem_offDiag.1 hp
    refine (le_of_eq ?_).trans (hg u p.1 p.2 hne)
    congr 1
    rw [List.countP_eq_card_filter_getElem]
    refine congrArg Finset.card (Finset.ext fun i => ?_)
    simp [Eu]
  have hoff : (T'.offDiag.card : ℝ) ≤ (b : ℝ) ^ 2 := by
    have hsub : T'.offDiag.card ≤ (T' ×ˢ T').card :=
      card_le_card fun p hp =>
        match mem_offDiag.1 hp with
        | ⟨h1, h2, _⟩ => mem_product.2 ⟨h1, h2⟩
    rw [card_product, hT'card, ← sq] at hsub
    exact_mod_cast hsub
  have hle : (T'.offDiag.card : ℝ) * (ζ * (Eu.card : ℝ)) ≤ (b : ℝ) ^ 2 * ζ * (Eu.card : ℝ) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hoff (mul_nonneg hζ (Nat.cast_nonneg _))
  exact ((sum_le_sum fun i _ => hpt i).trans_eq sum_comm).trans
    (((sum_le_sum hpair).trans_eq (by simp only [sum_const, nsmul_eq_mul])).trans hle)

/-- **Smooth high-degree image-collapse bound** (without regularity): on any `ζ`-smooth Label Cover
instance (`0 ≤ ζ`), any nonnegative per-vertex weight distribution `w u` summing to at most `1`
assigns average mass at most `b ^ 2 * ζ` to characters `T` with `b ≤ T.card` whose projection image
has size `< b`. -/
theorem expect_highDegree_smallImage_le {β γ : Type} [Fintype β] [DecidableEq γ]
    (g : Graph (β → γ)) {ζ : ℝ} (hζ : 0 ≤ ζ) (hg : g.IsSmooth ζ) (b : ℕ)
    {w : ℕ → Finset β → ℝ} (hw0 : ∀ u T, 0 ≤ w u T) (hw1 : ∀ u, ∑ T : Finset β, w u T ≤ 1) :
    (𝔼 i : Fin g.edges.length,
      ∑ T ∈ univ.filter (fun T : Finset β => b ≤ T.card),
        w g.edges[i].src T * (if (T.image g.edges[i].constraint).card < b then (1 : ℝ) else 0)) ≤
      (b : ℝ) ^ 2 * ζ := by
  rcases eq_or_ne g.edges [] with hnil | hne
  · have : IsEmpty (Fin g.edges.length) := by simp [hnil]
    rw [univ_eq_empty, expect_empty]
    positivity
  have hm_pos : (0 : ℝ) < g.edges.length := Nat.cast_pos.2 (List.length_pos_of_ne_nil hne)
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, div_le_iff₀ hm_pos]
  set U : Finset ℕ := univ.image fun i : Fin g.edges.length => g.edges[i].src
  have hfiber (u : ℕ) :
      (∑ i ∈ univ.filter (fun i : Fin g.edges.length => g.edges[i].src = u),
        ∑ T ∈ univ.filter (fun T : Finset β => b ≤ T.card),
          w g.edges[i].src T *
            (if (T.image g.edges[i].constraint).card < b then (1 : ℝ) else 0)) ≤
      (b : ℝ) ^ 2 * ζ * ((univ.filter (fun i : Fin g.edges.length => g.edges[i].src = u)).card :
        ℝ) := by
    rw [sum_comm]
    set Eu := univ.filter (fun i : Fin g.edges.length => g.edges[i].src = u)
    set H := univ.filter (fun T : Finset β => b ≤ T.card)
    calc (∑ T ∈ H, ∑ i ∈ Eu, w g.edges[i].src T *
            (if (T.image g.edges[i].constraint).card < b then (1 : ℝ) else 0))
        = ∑ T ∈ H, w u T * ∑ i ∈ Eu,
            if (T.image g.edges[i].constraint).card < b then (1 : ℝ) else 0 :=
          sum_congr rfl fun T _ => by
            rw [mul_sum]
            exact sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]
      _ ≤ (∑ T ∈ H, w u T) * ((b : ℝ) ^ 2 * ζ * (Eu.card : ℝ)) := by
          rw [sum_mul]
          exact sum_le_sum fun T hT => mul_le_mul_of_nonneg_left
            (sum_smallImage_fiber_le g hζ hg u b (mem_filter.1 hT).2) (hw0 u T)
      _ ≤ _ := mul_le_of_le_one_left (by positivity)
          ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun T _ _ => hw0 u T).trans (hw1 u))
  have hcard :
      (∑ u ∈ U, ((univ.filter (fun i : Fin g.edges.length => g.edges[i].src = u)).card : ℝ)) =
        g.edges.length := by
    exact_mod_cast (sum_card_fiberwise_eq_card_filter (s := univ) (t := U)
      (g := fun i : Fin g.edges.length => g.edges[i].src)).trans (by
        rw [filter_true_of_mem fun i _ => mem_image_of_mem _ (mem_univ i), card_univ,
          Fintype.card_fin])
  rw [← sum_fiberwise_of_maps_to (t := U) (g := fun i : Fin g.edges.length => g.edges[i].src)
    (fun i _ => mem_image_of_mem _ (mem_univ i))]
  exact (sum_le_sum fun u _ => hfiber u).trans_eq (by rw [← mul_sum, hcard])

end SmoothInjection

/-! ### Per-scale correlation bounds on smooth Label Cover -/

section PerScaleBounds

variable {β γ : Type} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

/-- **Per-scale pair-correlation bound on smooth Label Cover**: for `0 ≤ ζ`, `g.IsSmooth ζ`,
`0 ≤ δ ≤ 1 / 2`, folded left tables `A`, and cutoffs `kLow, kHigh`, `|graphPairCorr g δ A|` is at
most `kLow * δ + (1 - δ) ^ kHigh + kHigh ^ 2 * ζ` plus the edge-averaged Fourier weight of `A` in
the open degree band `(kLow, kHigh)`. -/
theorem abs_graphPairCorr_le (g : Graph (β → γ)) {ζ δ : ℝ} (hζ : 0 ≤ ζ) (hg : g.IsSmooth ζ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) (kLow kHigh : ℕ)
    {A : ℕ → (β → Bool) → Bool} (hA : ∀ u, IsOdd (A u)) :
    |graphPairCorr g δ A| ≤
      (kLow : ℝ) * δ + (1 - δ) ^ kHigh + (kHigh : ℝ) ^ 2 * ζ +
        𝔼 i : Fin g.edges.length,
          ∑ T ∈ univ.filter (fun T : Finset β => kLow < T.card ∧ T.card < kHigh),
            fourierCoeff (fun f => signVal (A g.edges[i].src f)) T ^ 2 := by
  have h1δ : 0 ≤ 1 - δ := by linarith
  rcases eq_or_ne g.edges [] with hnil | hne
  · have : IsEmpty (Fin g.edges.length) := by simp [hnil]
    rw [graphPairCorr, univ_eq_empty, expect_empty, abs_zero, expect_empty, add_zero]
    positivity
  have hneU : (univ : Finset (Fin g.edges.length)).Nonempty :=
    univ_nonempty_iff.2 ⟨⟨0, List.length_pos_of_ne_nil hne⟩⟩
  have hδ1' : δ ≤ 1 := by linarith
  have hedge (i : Fin g.edges.length) :
      |pairCorr g.edges[i].constraint δ (A g.edges[i].src)| ≤
        (kLow : ℝ) * δ + (1 - δ) ^ kHigh +
          (∑ T with kHigh ≤ T.card,
            fourierCoeff (fun f => signVal (A g.edges[i].src f)) T ^ 2 *
              (if (T.image g.edges[i].constraint).card < kHigh then (1 : ℝ) else 0)) +
          ∑ T with kLow < T.card ∧ T.card < kHigh,
            fourierCoeff (fun f => signVal (A g.edges[i].src f)) T ^ 2 := by
    set π := g.edges[i].constraint
    set u := g.edges[i].src
    set F := fourierCoeff (fun f => signVal (A u f))
    rw [pairCorr_eq_sum]
    have hterm (T : Finset β) :
        |F T ^ 2 * ∏ y ∈ T.image π, pairFactor δ (T.filter (fun x => π x = y)).card| ≤
          F T ^ 2 * ((kLow : ℝ) * δ + (1 - δ) ^ kHigh +
            (if kHigh ≤ T.card then (if (T.image π).card < kHigh then (1 : ℝ) else 0) else 0) +
            (if kLow < T.card ∧ T.card < kHigh then (1 : ℝ) else 0)) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      have hprod1 : |∏ y ∈ T.image π, pairFactor δ (T.filter (fun x => π x = y)).card| ≤ 1 :=
        (Finset.abs_prod ..).trans_le
          (prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => abs_pairFactor_le_one hδ0 hδ1' _)
      have hnn3 : 0 ≤ if kHigh ≤ T.card then
          (if (T.image π).card < kHigh then (1 : ℝ) else 0) else 0 := by split_ifs <;> norm_num
      have hnn4 : 0 ≤ if kLow < T.card ∧ T.card < kHigh then (1 : ℝ) else 0 := by
        split_ifs <;> norm_num
      by_cases hlow : T.card ≤ kLow
      · rcases Nat.even_or_odd T.card with heven | hodd
        · simp only [show F T = 0 from (hA u).fourierCoeff_of_even heven, zero_pow two_ne_zero,
            zero_mul, le_refl]
        · refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have hb := (abs_prod_pairFactor_le_mul_of_odd π hδ0 hδ1' hodd).trans
            (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hlow) hδ0)
          linarith [pow_nonneg h1δ kHigh]
      · refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        by_cases hhigh : kHigh ≤ T.card
        · by_cases himg : (T.image π).card < kHigh
          · simp only [hhigh, himg, ↓reduceIte]
            linarith [mul_nonneg (Nat.cast_nonneg kLow) hδ0, pow_nonneg h1δ kHigh]
          · linarith [abs_prod_pairFactor_le_pow π hδ0 hδ1 T (Nat.le_of_not_lt himg),
              mul_nonneg (Nat.cast_nonneg kLow) hδ0]
        · have hmid : kLow < T.card ∧ T.card < kHigh :=
            ⟨Nat.lt_of_not_le hlow, Nat.lt_of_not_le hhigh⟩
          simp only [hmid, and_self, ↓reduceIte]
          linarith [mul_nonneg (Nat.cast_nonneg kLow) hδ0, pow_nonneg h1δ kHigh]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun T _ => hterm T).trans_eq ?_)
    simp only [mul_add, mul_ite, mul_one, mul_zero, sum_add_distrib, ← sum_mul, ← sum_filter]
    simp only [F, sum_fourierCoeff_sq_signVal (A u), one_mul]
  have havg := (abs_expect_le univ _).trans (expect_le_expect fun i _ => hedge i)
  simp only [expect_add_distrib, expect_const hneU] at havg
  rw [graphPairCorr]
  linarith [expect_highDegree_smallImage_le g hζ hg kHigh
    (w := fun u T => fourierCoeff (fun f => signVal (A u f)) T ^ 2)
    (fun _ _ => sq_nonneg _) (fun u => (sum_fourierCoeff_sq_signVal (A u)).le)]

/-- Edge-averaged spectral weight agreement across `g` is bounded by `1 - unsatVal`. -/
private theorem expect_spectralWeight_le_one_sub_unsatVal (g : Graph (β → γ)) (b : ℕ)
    (B : ℕ → (γ → Bool) → Bool) (A : ℕ → (β → Bool) → Bool) :
    (𝔼 i : Fin g.edges.length, ∑ x : β,
      spectralWeight b (A g.edges[i].src) x *
        spectralWeight b (B g.edges[i].dst) (g.edges[i].constraint x)) ≤
      1 - (g.toGraph projectionEval).unsatVal := by
  have hunsat1 := (g.toGraph projectionEval).unsatVal_le_one
  rcases eq_or_ne g.edges [] with hnil | hne
  · have : IsEmpty (Fin g.edges.length) := by simp [hnil]
    rw [univ_eq_empty, expect_empty]
    linarith
  rcases isEmpty_or_nonempty β with hβ | hβ
  · simp only [Fintype.sum_empty, expect_const_zero]
    linarith
  have hneU : (univ : Finset (Fin g.edges.length)).Nonempty :=
    univ_nonempty_iff.2 ⟨⟨0, List.length_pos_of_ne_nil hne⟩⟩
  have : Nonempty γ :=
    ⟨(g.edges[0]'(List.length_pos_of_ne_nil hne)).constraint (Classical.arbitrary β)⟩
  obtain ⟨ℓ, r, hℓr⟩ := exists_labelling_of_spectralWeight g b B A
  let σ : ℕ → β × γ := fun v => (ℓ v, r v)
  have hdiv : (𝔼 i : Fin g.edges.length, ∑ x : β,
        spectralWeight b (A g.edges[i].src) x *
          spectralWeight b (B g.edges[i].dst) (g.edges[i].constraint x)) ≤
      𝔼 i : Fin g.edges.length,
        ((1 : ℝ) - if i ∈ (g.toGraph projectionEval).unsatEdges σ then 1 else 0) := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
    refine div_le_div_of_nonneg_right (hℓr.trans_eq (sum_congr rfl fun i _ => ?_))
      (Nat.cast_nonneg _)
    simp only [ConstraintGraph.mem_unsatEdges, satisfies_toGraph_projectionEval_iff, σ]
    split_ifs <;> norm_num
  rw [expect_sub_distrib, expect_const hneU,
    ConstraintGraph.expect_mem_unsatEdges (g.toGraph projectionEval) σ] at hdiv
  linarith [hdiv, (g.toGraph projectionEval).unsatVal_le σ]

/-- **Per-scale triple-correlation bound on smooth Label Cover**: for `0 ≤ ζ`, `g.IsSmooth ζ`,
`0 ≤ δ ≤ 1 / 2`, cutoff `b`, folded right tables `B`, and arbitrary left tables `A`,
`|graphTripleCorr g δ B A| ≤ √(b * (1 - unsatVal)) + √((1 - δ) ^ b) + b ^ 2 * ζ`. -/
theorem abs_graphTripleCorr_le (g : Graph (β → γ)) {ζ δ : ℝ} (hζ : 0 ≤ ζ) (hg : g.IsSmooth ζ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) (b : ℕ)
    {B : ℕ → (γ → Bool) → Bool} (hB : ∀ w, IsOdd (B w)) (A : ℕ → (β → Bool) → Bool) :
    |graphTripleCorr g δ B A| ≤
      Real.sqrt ((b : ℝ) * (1 - (g.toGraph projectionEval).unsatVal)) +
        Real.sqrt ((1 - δ) ^ b) + (b : ℝ) ^ 2 * ζ := by
  rcases eq_or_ne g.edges [] with hnil | hne
  · have : IsEmpty (Fin g.edges.length) := by simp [hnil]
    rw [graphTripleCorr, univ_eq_empty, expect_empty, abs_zero]
    positivity
  have hneU : (univ : Finset (Fin g.edges.length)).Nonempty :=
    univ_nonempty_iff.2 ⟨⟨0, List.length_pos_of_ne_nil hne⟩⟩
  have hδ1' : δ ≤ 1 := by linarith
  let term (i : Fin g.edges.length) (T : Finset β) : ℝ :=
    fourierCoeff (fun f => signVal (A g.edges[i].src f)) T ^ 2 *
      ∑ S ∈ (T.image g.edges[i].constraint).powerset,
        fourierCoeff (fun f => signVal (B g.edges[i].dst f)) S *
          tripleWeight g.edges[i].constraint δ T S
  let lowPart (i : Fin g.edges.length) : ℝ := ∑ T with T.card < b, term i T
  let largePart (i : Fin g.edges.length) : ℝ :=
    ∑ T with b ≤ T.card ∧ b ≤ (T.image g.edges[i].constraint).card, term i T
  let smallPart (i : Fin g.edges.length) : ℝ :=
    ∑ T with b ≤ T.card ∧ (T.image g.edges[i].constraint).card < b, term i T
  have hsplit (i : Fin g.edges.length) :
      tripleCorr g.edges[i].constraint δ (B g.edges[i].dst) (A g.edges[i].src) =
        lowPart i + largePart i + smallPart i := by
    rw [tripleCorr_eq_sum]
    have h1 := (sum_filter_add_sum_filter_not univ (fun T : Finset β => T.card < b) (term i)).symm
    have h2 := (sum_filter_add_sum_filter_not (univ.filter (fun T : Finset β => ¬ T.card < b))
      (fun T : Finset β => b ≤ (T.image g.edges[i].constraint).card) (term i)).symm
    simp only [filter_filter, not_lt, not_le] at h1 h2
    linarith
  have hlow : |𝔼 i : Fin g.edges.length, lowPart i| ≤
      Real.sqrt ((b : ℝ) * (1 - (g.toGraph projectionEval).unsatVal)) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq_abs]
    refine ((sq_expect_le_expect_sq univ _).trans ((expect_le_expect fun i _ =>
      lowDegree_tripleCorr_sq_le g.edges[i].constraint hδ0 hδ1' b (hB _) (A _)).trans_eq
      (mul_expect ..).symm)).trans (mul_le_mul_of_nonneg_left
      (expect_spectralWeight_le_one_sub_unsatVal g b B A) (Nat.cast_nonneg b))
  have hlarge : |𝔼 i : Fin g.edges.length, largePart i| ≤ Real.sqrt ((1 - δ) ^ b) := by
    refine (abs_expect_le _ _).trans ((expect_le_expect fun i _ =>
      (abs_sum_le_sum_abs _ _).trans ?_).trans_eq (expect_const hneU _))
    refine (sum_le_sum (g := fun T : Finset β =>
        fourierCoeff (fun f => signVal (A g.edges[i].src f)) T ^ 2 * Real.sqrt ((1 - δ) ^ b))
        fun T hT => ?_).trans
      ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity).trans_eq
        (by rw [← sum_mul, sum_fourierCoeff_sq_signVal, one_mul]))
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    obtain ⟨_, _, himg⟩ := mem_filter.1 hT
    exact mul_le_mul_of_nonneg_left
      (abs_sum_fourierCoeff_mul_tripleWeight_le _ hδ0 hδ1 _ T himg) (sq_nonneg _)
  have hsmall : |𝔼 i : Fin g.edges.length, smallPart i| ≤ (b : ℝ) ^ 2 * ζ := by
    refine (abs_expect_le _ _).trans ((expect_le_expect fun i _ =>
      (abs_sum_le_sum_abs _ _).trans ?_).trans (expect_highDegree_smallImage_le g hζ hg b
        (w := fun u T => fourierCoeff (fun f => signVal (A u f)) T ^ 2)
        (fun _ _ => sq_nonneg _) (fun u => (sum_fourierCoeff_sq_signVal (A u)).le)))
    simp only [mul_ite, mul_one, mul_zero, ← sum_filter, filter_filter]
    refine sum_le_sum fun T _ => ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _)
      (abs_sum_fourierCoeff_mul_tripleWeight_le_one _ hδ0 hδ1' _ T)
  rw [graphTripleCorr]
  simp only [hsplit, expect_add_distrib]
  linarith [abs_add_le ((𝔼 i, lowPart i) + 𝔼 i, largePart i) (𝔼 i, smallPart i),
    abs_add_le (𝔼 i, lowPart i) (𝔼 i, largePart i)]

end PerScaleBounds

/-! ### Dyadic multi-scale schedule and soundness dichotomy -/

section MultiScaleDichotomy

/-- One step of the dyadic schedule: given lower cutoff `L` and previous exponent `ePrev`, pick an
exponent `e ≥ max 1 ePrev` and upper cutoff `H ≥ L` so `L * (1 / 2) ^ e ≤ ε` and
`(1 - (1 / 2) ^ e) ^ H ≤ ε ^ 2`. -/
private theorem exists_dyadic_step {ε : ℝ} (hε : 0 < ε) (L ePrev : ℕ) :
    ∃ e H : ℕ, max 1 ePrev ≤ e ∧ L ≤ H ∧
      (L : ℝ) * (1 / 2 : ℝ) ^ e ≤ ε ∧
      (1 - (1 / 2 : ℝ) ^ e) ^ H ≤ ε ^ 2 := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / ((L : ℝ) + 1))
    (by norm_num : (1 / 2 : ℝ) < 1)
  set e := max (max 1 ePrev) n
  have hL_bound : (L : ℝ) * (1 / 2 : ℝ) ^ e ≤ ε := by
    have hpow : (1 / 2 : ℝ) ^ e ≤ ε / ((L : ℝ) + 1) :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right _ _)).trans hn.le
    have hmul := mul_le_mul (by linarith : (L : ℝ) ≤ (L : ℝ) + 1) hpow (by positivity)
      (by positivity)
    rwa [mul_div_cancel₀ _ (by positivity : ((L : ℝ) + 1) ≠ 0)] at hmul
  have hδpos : (0 : ℝ) < (1 / 2 : ℝ) ^ e := by positivity
  have hδhalf : (1 / 2 : ℝ) ^ e ≤ 1 / 2 := by
    simpa only [pow_one] using pow_le_pow_of_le_one (by norm_num) (by norm_num)
      ((le_max_left 1 ePrev).trans (le_max_left _ n))
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε ^ 2)
    (by linarith : 1 - (1 / 2 : ℝ) ^ e < 1)
  exact ⟨e, max L m, le_max_left _ _, le_max_left _ _, hL_bound,
    (pow_le_pow_of_le_one (by linarith) (by linarith) (le_max_right L m)).trans hm.le⟩

/-- Inductive construction of a length-`(n + 1)` dyadic rational scale schedule with monotone
exponents `e ≥ 1` and pairwise disjoint middle bands `(kLow i, kHigh i)`. -/
private theorem exists_dyadic_schedule {ε : ℝ} (hε : 0 < ε) :
    ∀ n : ℕ, ∃ (kLow e kHigh : Fin (n + 1) → ℕ),
      (∀ i : Fin (n + 1), 1 ≤ e i) ∧
      Monotone e ∧
      (∀ i : Fin (n + 1), kLow i ≤ kHigh i) ∧
      (∀ i j : Fin (n + 1), i < j → kHigh i ≤ kLow j) ∧
      (∀ i : Fin (n + 1), (kLow i : ℝ) * (1 / 2 : ℝ) ^ e i ≤ ε) ∧
      (∀ i : Fin (n + 1), (1 - (1 / 2 : ℝ) ^ e i) ^ kHigh i ≤ ε ^ 2)
  | 0 => by
    obtain ⟨e₀, H₀, he₀, _, hL₀, hH₀⟩ := exists_dyadic_step hε 0 1
    exact ⟨fun _ => 0, fun _ => e₀, fun _ => H₀, fun _ => (le_max_left 1 1).trans he₀,
      fun _ _ _ => le_rfl, fun _ => Nat.zero_le _, fun i j hij => by omega, fun _ => hL₀,
      fun _ => hH₀⟩
  | n + 1 => by
    obtain ⟨kLow, e, kHigh, he1, heMono, hLH, hdisj, hLowB, hHighB⟩ := exists_dyadic_schedule hε n
    let last : Fin (n + 1) := Fin.last n
    obtain ⟨e', H', he', hH', hL', hHigh'⟩ := exists_dyadic_step hε (kHigh last) (e last)
    refine ⟨Fin.snoc kLow (kHigh last), Fin.snoc e e', Fin.snoc kHigh H', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine Fin.lastCases (by simpa only [Fin.snoc_last] using (le_max_left 1 _).trans he')
        fun i => by simpa only [Fin.snoc_castSucc] using he1 i
    · intro i j
      revert i
      refine Fin.lastCases ?_ (fun j₀ => ?_) j
      · refine Fin.lastCases (fun _ => le_rfl) fun i₀ _ => ?_
        simpa only [Fin.snoc_castSucc, Fin.snoc_last] using
          (heMono (Fin.le_last i₀)).trans ((le_max_right 1 _).trans he')
      · refine Fin.lastCases (fun h => absurd h (not_le.2 (Fin.castSucc_lt_last j₀))) fun i₀ h => ?_
        simpa only [Fin.snoc_castSucc] using heMono (Fin.castSucc_le_castSucc_iff.1 h)
    · refine Fin.lastCases (by simpa only [Fin.snoc_last] using hH')
        fun i => by simpa only [Fin.snoc_castSucc] using hLH i
    · intro i j
      revert i
      refine Fin.lastCases ?_ (fun j₀ => ?_) j
      · refine Fin.lastCases (fun h => absurd h (lt_irrefl _)) fun i₀ _ => ?_
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact (eq_or_lt_of_le (Fin.le_last i₀)).elim (fun h => h ▸ le_rfl)
          fun hlt => (hdisj i₀ last hlt).trans (hLH last)
      · refine Fin.lastCases (fun h => absurd h (not_lt.2 (Fin.le_last j₀.castSucc))) fun i₀ h => ?_
        simpa only [Fin.snoc_castSucc] using hdisj i₀ j₀ (Fin.castSucc_lt_castSucc_iff.1 h)
    · refine Fin.lastCases (by simpa only [Fin.snoc_last] using hL')
        fun i => by simpa only [Fin.snoc_castSucc] using hLowB i
    · refine Fin.lastCases (by simpa only [Fin.snoc_last] using hHigh')
        fun i => by simpa only [Fin.snoc_castSucc] using hHighB i

/-- Summing a Boolean table's Fourier weight over pairwise disjoint open degree bands
`(kLow j, kHigh j)` is at most `1` by Parseval's identity. -/
private theorem sum_disjoint_bands_le_one {β : Type} [Fintype β] [DecidableEq β] {t : ℕ}
    {kLow kHigh : Fin t → ℕ} (hdisj : ∀ i j : Fin t, i < j → kHigh i ≤ kLow j)
    (A : (β → Bool) → Bool) :
    (∑ j : Fin t,
      ∑ T ∈ univ.filter (fun T : Finset β => kLow j < T.card ∧ T.card < kHigh j),
        fourierCoeff (fun f => signVal (A f)) T ^ 2) ≤ 1 := by
  have hpw : Set.PairwiseDisjoint (↑(univ : Finset (Fin t)))
      (fun j => univ.filter (fun T : Finset β => kLow j < T.card ∧ T.card < kHigh j)) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro T hTi hTj
    have hi := (mem_filter.1 hTi).2
    have hj := (mem_filter.1 hTj).2
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact absurd hi.2 (not_lt.2 ((hdisj i j hlt).trans hj.1.le))
    · exact absurd hj.2 (not_lt.2 ((hdisj j i hgt).trans hi.1.le))
  rw [← sum_biUnion hpw]
  exact sum_fourierCoeff_sq_signVal_le_one A _

/-- **Existence of a dyadic rational multi-scale schedule for smooth Label Cover**: for every
`τ > 0`, there exist a denominator `q > 0`, a nonempty list `scales` of numerators satisfying
`2 * a ≤ q` (so `a / q ≤ 1 / 2`), and positive smoothness/soundness thresholds `ζ, η > 0`,
independent of the label alphabets `β, γ`, such that on every `ζ`-smooth Label Cover instance `g`
of value at most `η`, every assignment of folded tables `B, A` achieves
`multiScaleSatProb g q scales B A ≤ 7 / 8 + τ`. -/
theorem exists_dyadic_sat_params {τ : ℝ} (hτ : 0 < τ) :
    ∃ (q : ℕ) (scales : List ℕ) (ζ η : ℝ),
      0 < q ∧ scales ≠ [] ∧ (∀ a ∈ scales, 2 * a ≤ q) ∧ 0 < ζ ∧ 0 < η ∧
      ∀ {β γ : Type} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
        (g : Graph (β → γ)), g.IsSmooth ζ →
        1 - (g.toGraph projectionEval).unsatVal ≤ η →
        ∀ (B : ℕ → (γ → Bool) → Bool) (A : ℕ → (β → Bool) → Bool),
          (∀ w, IsOdd (B w)) → (∀ u, IsOdd (A u)) →
          multiScaleSatProb g q scales B A ≤ 7 / 8 + τ := by
  set ε : ℝ := min τ 1
  have hε0 : 0 < ε := lt_min hτ zero_lt_one
  have hε1 : ε ≤ 1 := min_le_right τ 1
  have hετ : ε ≤ τ := min_le_left τ 1
  obtain ⟨t₀, ht₀⟩ := exists_nat_one_div_lt hε0
  obtain ⟨kLow, e, kHigh, he1, heMono, hLH, hdisj, hLowB, hHighB⟩ :=
    exists_dyadic_schedule hε0 t₀
  set last : Fin (t₀ + 1) := Fin.last t₀
  let q : ℕ := 2 ^ e last
  let scales : List ℕ := (List.finRange (t₀ + 1)).map fun j => 2 ^ (e last - e j)
  let Bmax : ℝ := (kHigh last : ℝ) + 1
  let ζ : ℝ := ε / Bmax ^ 2
  let η : ℝ := ε ^ 2 / Bmax
  refine ⟨q, scales, ζ, η, Nat.two_pow_pos _, by simp [scales], ?_, by positivity, by positivity,
    fun {β γ} _ _ _ _ g hsmooth hval B A hB hA => ?_⟩
  · intro a ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 ha
    have hle : e j ≤ e last := heMono (Fin.le_last j)
    have h1 : 1 ≤ e j := he1 j
    calc 2 * 2 ^ (e last - e j) = 2 ^ (e last - e j + 1) := by rw [pow_succ, mul_comm]
      _ ≤ 2 ^ e last := Nat.pow_le_pow_right (by norm_num) (by omega)
  · rcases eq_or_ne g.edges [] with hnil | hg
    · have : IsEmpty (Fin g.edges.length) := by simp [hnil]
      have h0 : multiScaleSatProb g q scales B A = 0 := by
        simp only [multiScaleSatProb, graphSatProb, univ_eq_empty, expect_empty, List.map_const',
          List.sum_replicate, nsmul_eq_mul, mul_zero, zero_div]
      linarith
    have hscale_div (j : Fin (t₀ + 1)) :
        ((2 ^ (e last - e j) : ℕ) : ℝ) / (q : ℝ) = (1 / 2 : ℝ) ^ e j := by
      have hmul : 2 ^ (e last - e j) * 2 ^ e j = 2 ^ e last := by
        rw [← pow_add, Nat.sub_add_cancel (heMono (Fin.le_last j))]
      rw [one_div, inv_pow, ← one_div, div_eq_div_iff (by positivity) (by positivity), one_mul]
      exact_mod_cast hmul
    have hmulti : multiScaleSatProb g q scales B A =
        𝔼 j : Fin (t₀ + 1), graphSatProb g ((1 / 2 : ℝ) ^ e j) B A := by
      rw [multiScaleSatProb, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
      simp only [scales, List.map_map, List.length_map, List.length_finRange, Fin.sum_univ_def]
      congr 2
      exact List.map_congr_left fun j _ => by simp only [Function.comp_apply, hscale_div]
    have hH_le (j : Fin (t₀ + 1)) : (kHigh j : ℝ) ≤ Bmax := by
      have hnat : kHigh j ≤ kHigh last := (eq_or_lt_of_le (Fin.le_last j)).elim
        (fun h => h ▸ le_rfl) fun hlt => (hdisj j last hlt).trans (hLH last)
      linarith [Nat.cast_le (α := ℝ).2 hnat]
    have hstep (j : Fin (t₀ + 1)) :
        graphSatProb g ((1 / 2 : ℝ) ^ e j) B A ≤ 7 / 8 + (6 * ε +
          𝔼 i : Fin g.edges.length, ∑ T with kLow j < T.card ∧ T.card < kHigh j,
            fourierCoeff (fun f => signVal (A g.edges[i].src f)) T ^ 2) / 8 := by
      have hδ1 : (1 / 2 : ℝ) ^ e j ≤ 1 / 2 := by
        simpa only [pow_one] using pow_le_pow_of_le_one (by norm_num) (by norm_num) (he1 j)
      have hsm : (kHigh j : ℝ) ^ 2 * ζ ≤ ε := by
        have h1 : (kHigh j : ℝ) ^ 2 * ζ ≤ Bmax ^ 2 * (ε / Bmax ^ 2) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (Nat.cast_nonneg _) (hH_le j) 2) (by positivity)
        rwa [mul_div_cancel₀ _ (by positivity : Bmax ^ 2 ≠ 0)] at h1
      have hηj : Real.sqrt ((kHigh j : ℝ) * (1 - (g.toGraph projectionEval).unsatVal)) ≤ ε := by
        refine Real.sqrt_le_iff.2 ⟨hε0.le, ?_⟩
        have h1 : (kHigh j : ℝ) * (1 - (g.toGraph projectionEval).unsatVal) ≤
            Bmax * (ε ^ 2 / Bmax) :=
          (mul_le_mul_of_nonneg_left hval (Nat.cast_nonneg _)).trans
            (mul_le_mul_of_nonneg_right (hH_le j) (by positivity))
        rwa [mul_div_cancel₀ _ (by positivity : Bmax ≠ 0)] at h1
      have hp := abs_graphPairCorr_le g (by positivity) hsmooth (by positivity) hδ1
        (kLow j) (kHigh j) hA
      have ht := abs_graphTripleCorr_le g (by positivity) hsmooth (by positivity) hδ1 (kHigh j) hB A
      have hpow : (1 - (1 / 2 : ℝ) ^ e j) ^ kHigh j ≤ ε := (hHighB j).trans (by nlinarith)
      have hsqrt : Real.sqrt ((1 - (1 / 2 : ℝ) ^ e j) ^ kHigh j) ≤ ε :=
        Real.sqrt_le_iff.2 ⟨hε0.le, hHighB j⟩
      rw [graphSatProb_eq_of_isOdd hg _ hB hA]
      linarith [hLowB j, neg_le_abs (graphPairCorr g ((1 / 2 : ℝ) ^ e j) A),
        neg_le_abs (graphTripleCorr g ((1 / 2 : ℝ) ^ e j) B A)]
    have hband :
        (𝔼 j : Fin (t₀ + 1), 𝔼 i : Fin g.edges.length,
          ∑ T with kLow j < T.card ∧ T.card < kHigh j,
            fourierCoeff (fun f => signVal (A g.edges[i].src f)) T ^ 2) ≤ ε := by
      rw [expect_comm]
      have hneE : (univ : Finset (Fin g.edges.length)).Nonempty :=
        univ_nonempty_iff.2 ⟨⟨0, List.length_pos_of_ne_nil hg⟩⟩
      refine (expect_le_expect fun i _ => ?_).trans_eq (expect_const hneE _)
      rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
      exact (div_le_div_of_nonneg_right (sum_disjoint_bands_le_one hdisj (A g.edges[i].src))
        (by positivity)).trans (by simpa only [Nat.cast_add, Nat.cast_one] using ht₀.le)
    have havg := expect_le_expect (s := (univ : Finset (Fin (t₀ + 1)))) fun j _ => hstep j
    simp only [expect_add_distrib, ← expect_div, Fintype.expect_const] at havg
    rw [hmulti]
    linarith

/-- **Completeness and multi-scale soundness dichotomy of `3S_δ` on smooth Label Cover**:
for every `τ > 0`, there exist a dyadic denominator `q > 0`, a nonempty scale list `scales` with
`∀ a ∈ scales, 2 * a ≤ q`, smoothness `ζ > 0`, and Label Cover soundness threshold `0 < η < 1`,
independent of the label sets `β, γ`, such that for every Label Cover instance `g`:
1. (**Completeness**) If `g.edges ≠ []` and `g ∈ (GapLabelCover β γ 1 η).yes`, there exist folded
   tables `B, A` achieving `multiScaleSatProb g q scales B A = 1`.
2. (**Soundness**) If `g.IsSmooth ζ` and `g ∈ (GapLabelCover β γ 1 η).no`, every assignment of
   folded tables `B, A` satisfies `multiScaleSatProb g q scales B A ≤ 7 / 8 + τ`.

This is an intermediate analytic step toward
[Håstad, Section 6, Theorem 6.5, author PDF p. 42][Hastad2001] (`#8364`): it does not construct a
polynomial-time E3-CNF reduction or prove NP-hardness of satisfiable MAX-E3SAT. -/
theorem gapSmoothLabelCover_sat_dichotomy {τ : ℝ} (hτ : 0 < τ) :
    ∃ (q : ℕ) (scales : List ℕ) (ζ η : ℝ),
      0 < q ∧ scales ≠ [] ∧ (∀ a ∈ scales, 2 * a ≤ q) ∧ 0 < ζ ∧ 0 < η ∧ η < 1 ∧
      ∀ {β γ : Type} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
        {g : Graph (β → γ)},
        (g.edges ≠ [] → g ∈ (GapLabelCover β γ 1 η).yes →
          ∃ (B : ℕ → (γ → Bool) → Bool) (A : ℕ → (β → Bool) → Bool),
            (∀ w, IsOdd (B w)) ∧ (∀ u, IsOdd (A u)) ∧
              multiScaleSatProb g q scales B A = 1) ∧
        (g.IsSmooth ζ → g ∈ (GapLabelCover β γ 1 η).no →
          ∀ (B : ℕ → (γ → Bool) → Bool) (A : ℕ → (β → Bool) → Bool),
            (∀ w, IsOdd (B w)) → (∀ u, IsOdd (A u)) →
              multiScaleSatProb g q scales B A ≤ 7 / 8 + τ) := by
  obtain ⟨q, scales, ζ, θ, hq, hscales, hle, hζ, hθ, hsound⟩ := exists_dyadic_sat_params hτ
  let η : ℝ := min θ (1 / 2)
  refine ⟨q, scales, ζ, η, hq, hscales, hle, hζ, lt_min hθ (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), fun {β γ} _ _ _ _ {g} =>
      ⟨fun hg hyes => ?_, fun hsmooth hno B A hB hA => ?_⟩⟩
  · simp only [GapLabelCover, PromiseProblem.mem_yes_gapMax] at hyes
    obtain ⟨ℓ, r, hℓr⟩ := (satisfiable_toGraph_projectionEval_iff g).1
      ((g.toGraph projectionEval).unsatVal_eq_zero_iff.1
        (le_antisymm (by linarith) (g.toGraph projectionEval).unsatVal_nonneg))
    exact ⟨fun w => longCode (r w), fun u => longCode (ℓ u),
      fun w => isOdd_longCode (r w), fun u => isOdd_longCode (ℓ u),
      multiScaleSatProb_longCode_of_satisfies hg q hscales hℓr⟩
  · simp only [GapLabelCover, PromiseProblem.mem_no_gapMax] at hno
    exact hsound g hsmooth (hno.1.trans (min_le_left θ (1 / 2))) B A hB hA

end MultiScaleDichotomy

/-! ### Concrete boundary and non-vacuity witnesses -/

/-- Non-vacuity and non-trivial threshold check for `exists_dyadic_sat_params` at `τ = 1 / 16`:
the guaranteed soundness ceiling `7 / 8 + 1 / 16 = 15 / 16` is strictly below `1`. -/
private example :
    ∃ (q : ℕ) (scales : List ℕ) (ζ η : ℝ),
      0 < q ∧ scales ≠ [] ∧ (∀ a ∈ scales, 2 * a ≤ q) ∧ 0 < ζ ∧ 0 < η ∧
      (7 / 8 + (1 / 16 : ℝ) < 1) := by
  obtain ⟨q, scales, ζ, η, hq, hs, hle, hζ, hη, _⟩ :=
    exists_dyadic_sat_params (by norm_num : (0 : ℝ) < 1 / 16)
  exact ⟨q, scales, ζ, η, hq, hs, hle, hζ, hη, by norm_num⟩

/-- Non-vacuity of `gapSmoothLabelCover_sat_dichotomy` at `τ = 1 / 16`: exhibits a nontrivial
Label Cover gap `0 < η < 1` separating completeness `1` from soundness `15 / 16 < 1`. -/
private example :
    ∃ (q : ℕ) (scales : List ℕ) (ζ η : ℝ),
      0 < q ∧ scales ≠ [] ∧ (∀ a ∈ scales, 2 * a ≤ q) ∧ 0 < ζ ∧ 0 < η ∧ η < 1 ∧
      (7 / 8 + (1 / 16 : ℝ) < 1) := by
  obtain ⟨q, scales, ζ, η, hq, hs, hle, hζ, hη0, hη1, _⟩ :=
    gapSmoothLabelCover_sat_dichotomy (by norm_num : (0 : ℝ) < 1 / 16)
  exact ⟨q, scales, ζ, η, hq, hs, hle, hζ, hη0, hη1, by norm_num⟩

/-- Concrete completeness (`= 1`) vs. constant-false failure (`< 1`) of `multiScaleSatProb` on a
single-edge Label Cover graph. -/
private example :
    let g : Graph (Bool → Bool) := ⟨1, [⟨0, 0, id⟩]⟩
    multiScaleSatProb g 4 [1] (fun _ => longCode false) (fun _ => longCode false) = 1 ∧
      multiScaleSatProb g 4 [1] (fun _ _ => false) (fun _ _ => false) < 1 := by
  let g : Graph (Bool → Bool) := ⟨1, [⟨0, 0, id⟩]⟩
  refine ⟨multiScaleSatProb_longCode_of_satisfies (by decide) 4 (by decide)
    (ℓ := fun _ => false) (r := fun _ => false) (by simp), ?_⟩
  have h0 : multiScaleSatProb g 4 [1] (fun _ _ => false) (fun _ _ => false) = 0 := by
    simp only [multiScaleSatProb, graphSatProb, satProb, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte, bernoulliAverage_const, Fintype.expect_const, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, zero_div]
  linarith

end Cslib.PCP.Hastad
