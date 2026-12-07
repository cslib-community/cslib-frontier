/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.RandomGraph
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spread positive DNFs, pair DNFs, moment-method Janson, branching, and vertex shrinking

This module defines the gate approximators used in the bottom-up constant-depth analysis of
`k`-clique on `G(n, p)` and proves the four core combinatorial/probabilistic engines:

1. **Extension-spread DNFs and pair DNFs** (`PosDNF`, `extSum`, `IsSpread`, `PairDNF`, `PairTerm`,
   `SignedPairDNF`). A `PairDNF` represents `⋁_{A ∈ dom} ([A] ∧ ¬(neg A))`, where `dom` is a
   `Finset` of distinct edge sets and each `neg A` is a purely positive DNF.
2. **Paired Janson lemma** (`heavyTerms`, `bernProb_pairJanson_bad_le`,
   `bernProb_heavy_witness_bad_le`): combines the extended Janson lower tail with an elementary
   `m`-th moment bound on light negative witnesses (valid simultaneously for `G ∪ E_X` for any
   fixed edge set `E_X`).
3. **Vertex-subsampling shrink lemma** (`restrictPosDNF`, `shrink_extSum_bad_prob_le`): under
   independent vertex retention `U' ⊆ V` with probability `q` and independent graph `G ~ G(V, p)`,
   an `M`-spread width-`r` family shrinks to extension sum `≤ γ'` with failure probability bounded
   by an `m`-th moment peeling inequality.
4. **Canonical branching expansions** (`posBranch` for `⋀ D_i`, and `diffExpand` /
   `diffExpandToPairDNF` for `D₀ ∧ ¬eval(F)`): exact away from depth-`s` truncation leaves,
   preserving spreadness up to a constant factor via the `if E ⊆ S then γ else 1` induction, and
   exporting all intermediate nodes for the `Small k` prefix-potential bound.

## Main definitions

* `Cslib.Circuits.Boolean.RossmanClique.PosDNF`, `extSum`, `IsSpread`, `reduceDNF`.
* `Cslib.Circuits.Boolean.RossmanClique.PairDNF`, `PairTerm`, `SignedPairDNF`.
* `Cslib.Circuits.Boolean.RossmanClique.PairDNF.WellFormed`, `SmallOn`, `PairDNF.SmallOn`.
* `Cslib.Circuits.Boolean.RossmanClique.heavyTerms`.
* `Cslib.Circuits.Boolean.RossmanClique.restrictPosDNF`.
* `Cslib.Circuits.Boolean.RossmanClique.posBranch`, `diffExpand`, `diffExpandToPairDNF`.

## Main results

* `Cslib.Circuits.Boolean.RossmanClique.isSpread_heavyTerms`,
  `bernProb_uniform_petal_le_half`, `bernProb_pairJanson_bad_le`,
  `bernProb_heavy_witness_bad_le`.
* `Cslib.Circuits.Boolean.RossmanClique.shrink_extSum_bad_prob_le`.
* `Cslib.Circuits.Boolean.RossmanClique.posBranch_isSpread`, `posBranch_trunc_weight_le`,
  `posBranch_nodes_weight_le`, `posBranch_sound_of_accept`, `posBranch_complete`,
  `posBranch_exists_high_potential`.
* `Cslib.Circuits.Boolean.RossmanClique.diffExpand_isSpread`, `diffExpand_trunc_weight_le`,
  `diffExpand_nodes_weight_le`, `diffExpandToPairDNF_eval_sound`,
  `diffExpandToPairDNF_eval_complete`, `PairDNF.wellFormed_diffExpandToPairDNF`,
  `diffExpand_exists_high_potential`.

## References

* [B. Rossman, *On the Constant-Depth Complexity of k-Clique*][Rossman2008]
-/

public section

namespace Cslib.Circuits.Boolean.RossmanClique

open Finset Cslib.BitString.Graph Cslib.Combinatorics.BernoulliSubset

variable {n : ℕ}

/-! ### Positive DNFs and extension-spreadness -/

/-- A purely positive DNF represented as a finite set of edge-set conjunctions. -/
abbrev PosDNF (n : ℕ) : Type := Finset (Finset (Edge n))

/-- Semantic evaluation of a positive DNF on an edge set `G`. -/
@[expose] def PosDNF.eval (D : PosDNF n) (G : Finset (Edge n)) : Prop :=
  ∃ A ∈ D, A ⊆ G

instance (D : PosDNF n) (G : Finset (Edge n)) : Decidable (D.eval G) :=
  inferInstanceAs (Decidable (∃ A ∈ D, A ⊆ G))

/-- The empty positive DNF is always false. -/
@[simp] theorem PosDNF.eval_empty (G : Finset (Edge n)) : ¬(∅ : PosDNF n).eval G := by
  simp [PosDNF.eval]

/-- Positive DNF evaluation is monotone in the input edge set. -/
theorem PosDNF.eval_mono {D : PosDNF n} {G₁ G₂ : Finset (Edge n)} (h : G₁ ⊆ G₂)
    (he : D.eval G₁) : D.eval G₂ := by
  obtain ⟨A, hA, hAG⟩ := he
  exact ⟨A, hA, hAG.trans h⟩

/-- Every term of `D` is nonempty, has size at most `r`, and lies inside `E`. -/
@[expose] def PosDNF.BoundedIn (E : Finset (Edge n)) (r : ℕ) (D : PosDNF n) : Prop :=
  ∀ A ∈ D, A.Nonempty ∧ A.card ≤ r ∧ A ⊆ E

/-- Extension sum `∑_{A ∈ D, T ⊂ A} p ^ #(A \ T)`. -/
@[expose] def extSum (p : ℝ) (D : PosDNF n) (T : Finset (Edge n)) : ℝ :=
  ∑ A ∈ D.filter (T ⊂ ·), p ^ (A \ T).card

/-- Total weight `∑_{A ∈ D} p ^ #A`. -/
@[expose] def weightSum (p : ℝ) (D : PosDNF n) : ℝ :=
  ∑ A ∈ D, p ^ A.card

/-- `D` is `(p, γ)`-spread when every strict extension sum (including `T = ∅`) is at most `γ`.
Unlike `Cslib.Combinatorics.ImprovedSunflower.IsSpread` (which bounds raw counting overlap
`#(F.filter (T ⊆ ·)) ≤ κ ^ (-#T) * #F` in the ALWZ sunflower lemma), this Rossman extension-sum
spread weights each strict superset `A ⊃ T` by `p ^ #(A \ T)` directly. -/
@[expose] def IsSpread (p γ : ℝ) (D : PosDNF n) : Prop :=
  ∀ T : Finset (Edge n), extSum p D T ≤ γ

/-- Extension sums are nonnegative when `0 ≤ p`. -/
theorem extSum_nonneg {p : ℝ} (hp0 : 0 ≤ p) (D : PosDNF n) (T : Finset (Edge n)) :
    0 ≤ extSum p D T :=
  sum_nonneg fun _ _ => pow_nonneg hp0 _

/-- Total weights are nonnegative when `0 ≤ p`. -/
theorem weightSum_nonneg {p : ℝ} (hp0 : 0 ≤ p) (D : PosDNF n) : 0 ≤ weightSum p D :=
  sum_nonneg fun _ _ => pow_nonneg hp0 _

/-- `extSum` is monotone in the DNF family when `0 ≤ p`. -/
theorem extSum_mono_left {p : ℝ} (hp0 : 0 ≤ p) {D₁ D₂ : PosDNF n} (h : D₁ ⊆ D₂)
    (T : Finset (Edge n)) : extSum p D₁ T ≤ extSum p D₂ T :=
  sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ h) fun _ _ _ => pow_nonneg hp0 _

/-- When every term of `D` is nonempty, `extSum p D ∅ = weightSum p D`. -/
theorem extSum_empty_eq_weightSum {p : ℝ} {D : PosDNF n} (hD : ∀ A ∈ D, A.Nonempty) :
    extSum p D ∅ = weightSum p D := by
  rw [extSum, weightSum]
  have hf : D.filter ((∅ : Finset (Edge n)) ⊂ ·) = D := by
    rw [filter_eq_self]
    intro A hA
    exact empty_ssubset.mpr (hD A hA)
  rw [hf]
  exact sum_congr rfl fun A _ => by simp

/-- A `(p, γ)`-spread family of nonempty terms has total weight at most `γ`. -/
theorem weightSum_le_of_isSpread {p γ : ℝ} {D : PosDNF n} (hD : ∀ A ∈ D, A.Nonempty)
    (hs : IsSpread p γ D) : weightSum p D ≤ γ := by
  rw [← extSum_empty_eq_weightSum hD]
  exact hs ∅

/-- Subfamilies of a `(p, γ)`-spread family remain `(p, γ)`-spread. -/
theorem IsSpread.mono_set {p γ : ℝ} (hp0 : 0 ≤ p) {D₁ D₂ : PosDNF n} (h : D₁ ⊆ D₂)
    (hs : IsSpread p γ D₂) : IsSpread p γ D₁ :=
  fun T => (extSum_mono_left hp0 h T).trans (hs T)

/-- Increasing the spread parameter preserves `IsSpread`. -/
theorem IsSpread.mono_gamma {p γ₁ γ₂ : ℝ} (h : γ₁ ≤ γ₂) {D : PosDNF n}
    (hs : IsSpread p γ₁ D) : IsSpread p γ₂ D :=
  fun T => (hs T).trans h

/-- The empty positive DNF is `(p, γ)`-spread for every `0 ≤ γ`. -/
theorem isSpread_empty {p γ : ℝ} (hγ : 0 ≤ γ) : IsSpread p γ (∅ : PosDNF n) :=
  fun T => by simp [extSum, hγ]

/-- Subadditivity of nonnegative finite sums over a binary union. -/
private theorem sum_union_le_add {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  rw [← union_sdiff_self_eq_union, sum_union disjoint_sdiff]
  exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg sdiff_subset fun x _ _ => hf x)

/-- Subadditivity of a finite sum under `insert` when the inserted term is nonnegative. -/
private theorem sum_insert_le_add {α : Type*} [DecidableEq α] (a : α) (s : Finset α)
    {f : α → ℝ} (hf : 0 ≤ f a) : ∑ x ∈ insert a s, f x ≤ f a + ∑ x ∈ s, f x := by
  by_cases ha : a ∈ s
  · rw [insert_eq_of_mem ha]; linarith
  · rw [sum_insert ha]

/-- Subadditivity of nonnegative finite sums over a `biUnion`. -/
private theorem sum_biUnion_le_sum {α β : Type*} [DecidableEq β] {s : Finset α}
    {t : α → Finset β} {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    exact (sum_union_le_add hf).trans (add_le_add le_rfl ih)

/-- Subadditivity of `weightSum` over a `biUnion` of DNF families. -/
theorem weightSum_biUnion_le_sum {α : Type*} {p : ℝ} (hp0 : 0 ≤ p) (s : Finset α)
    (t : α → PosDNF n) :
    weightSum p (s.biUnion t) ≤ ∑ a ∈ s, weightSum p (t a) :=
  sum_biUnion_le_sum fun _ => pow_nonneg hp0 _

/-- Subadditivity of relative `p ^ #(· \ E)` weights over `insert`. -/
theorem sum_pow_sdiff_insert_le {p : ℝ} (hp0 : 0 ≤ p) (A E : Finset (Edge n)) (D : PosDNF n) :
    ∑ x ∈ insert A D, p ^ (x \ E).card ≤ p ^ (A \ E).card + ∑ x ∈ D, p ^ (x \ E).card :=
  sum_insert_le_add A D (pow_nonneg hp0 _)

/-- Subadditivity of relative `p ^ #(· \ E)` weights over a `biUnion`. -/
theorem sum_pow_sdiff_biUnion_le {α : Type*} {p : ℝ} (hp0 : 0 ≤ p) (s : Finset α)
    (t : α → PosDNF n) (E : Finset (Edge n)) :
    ∑ x ∈ s.biUnion t, p ^ (x \ E).card ≤ ∑ a ∈ s, ∑ x ∈ t a, p ^ (x \ E).card :=
  sum_biUnion_le_sum fun _ => pow_nonneg hp0 _

/-- Subadditivity of `extSum` over a `biUnion` of DNFs. -/
theorem extSum_biUnion_le {α : Type*} {p : ℝ} (hp0 : 0 ≤ p) (s : Finset α)
    (child : α → PosDNF n) (S : Finset (Edge n)) :
    extSum p (s.biUnion child) S ≤ ∑ a ∈ s, extSum p (child a) S := by
  unfold extSum
  have hflt : (s.biUnion child).filter (S ⊂ ·) = s.biUnion fun a => (child a).filter (S ⊂ ·) := by
    ext F
    simp only [mem_filter, mem_biUnion]
    exact ⟨fun ⟨⟨a, ha, hx⟩, hS⟩ => ⟨a, ha, hx, hS⟩,
      fun ⟨a, ha, hx, hS⟩ => ⟨⟨a, ha, hx⟩, hS⟩⟩
  rw [hflt]
  exact sum_biUnion_le_sum fun _ => pow_nonneg hp0 _

/-- Any singleton DNF `{A}` is `(p, γ)`-spread whenever `0 ≤ p ≤ 1` and `p ≤ γ`. -/
theorem isSpread_singleton {p γ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpγ : p ≤ γ)
    (A : Finset (Edge n)) : IsSpread p γ ({A} : PosDNF n) := by
  intro T
  unfold extSum
  by_cases hTA : T ⊂ A
  · simp only [filter_singleton, hTA, ↓reduceIte, sum_singleton]
    have hpos : 1 ≤ (A \ T).card := card_pos.mpr (sdiff_nonempty.mpr hTA.not_subset)
    exact (pow_le_pow_of_le_one hp0 hp1 hpos).trans (by simpa using hpγ)
  · simp only [filter_singleton, hTA, ↓reduceIte, sum_empty]
    linarith

/-- `extSum` is subadditive under union of DNF families. -/
theorem extSum_union_le {p : ℝ} (hp0 : 0 ≤ p) (D₁ D₂ : PosDNF n) (T : Finset (Edge n)) :
    extSum p (D₁ ∪ D₂) T ≤ extSum p D₁ T + extSum p D₂ T := by
  simp only [extSum, filter_union]
  exact sum_union_le_add (fun _ => pow_nonneg hp0 _)

/-- If every term of `D` has size at most `r`, then `extSum p D T = 0` for `#T ≥ r`. -/
theorem extSum_eq_zero_of_width {p : ℝ} {r : ℕ} {D : PosDNF n}
    (hr : ∀ A ∈ D, A.card ≤ r) {T : Finset (Edge n)} (hT : r ≤ T.card) :
    extSum p D T = 0 := by
  unfold extSum
  rw [filter_eq_empty_iff.mpr]
  · simp
  · intro A hA hTA
    have := card_lt_card hTA
    have := hr A hA
    omega

/-- Peeling lemma: for a `(p, γ)`-spread family `D`, summing `p ^ #(A \ E)` over `A ∈ D` not
contained in `E` gives at most `2 ^ #E * γ`. -/
theorem sum_sdiff_not_subset_le {p γ : ℝ} (hp0 : 0 ≤ p)
    {D : PosDNF n} (hs : IsSpread p γ D) (E : Finset (Edge n)) :
    ∑ A ∈ D.filter (fun A => ¬A ⊆ E), p ^ (A \ E).card ≤ (2 : ℝ) ^ E.card * γ := by
  rw [← sum_fiberwise_of_maps_to (g := fun A => A ∩ E) (t := E.powerset)
    (fun A _ => mem_powerset.mpr inter_subset_right)]
  calc ∑ T ∈ E.powerset, ∑ A ∈ (D.filter (fun A => ¬A ⊆ E)).filter (fun A => A ∩ E = T),
          p ^ (A \ E).card
      ≤ ∑ _T ∈ E.powerset, γ := by
          refine sum_le_sum fun T _ => ?_
          have hsub : (D.filter (fun A => ¬A ⊆ E)).filter (fun A => A ∩ E = T) ⊆
              D.filter (T ⊂ ·) := by
            intro A hA
            simp only [mem_filter] at hA ⊢
            refine ⟨hA.1.1, ?_⟩
            rw [← hA.2]
            exact Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun heq =>
              hA.1.2 (heq ▸ inter_subset_right)⟩
          have hcongr : ∀ A ∈ (D.filter (fun A => ¬A ⊆ E)).filter (fun A => A ∩ E = T),
              p ^ (A \ E).card = p ^ (A \ T).card := by
            intro A hA
            rw [← (mem_filter.mp hA).2, sdiff_inter_self_left]
          rw [sum_congr rfl hcongr]
          exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hp0 _).trans (hs T)
    _ = (2 : ℝ) ^ E.card * γ := by
          rw [sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- Total peeling bound: summing `p ^ #(A \ E)` over all `A ∈ D` gives at most
`2 ^ #E * (1 + γ)`. -/
theorem sum_sdiff_all_le {p γ : ℝ} (hp0 : 0 ≤ p)
    {D : PosDNF n} (hs : IsSpread p γ D) (E : Finset (Edge n)) :
    ∑ A ∈ D, p ^ (A \ E).card ≤ (2 : ℝ) ^ E.card * (1 + γ) := by
  rw [← sum_filter_add_sum_filter_not D (· ⊆ E)]
  have h1 : ∑ A ∈ D.filter (· ⊆ E), p ^ (A \ E).card ≤ (2 : ℝ) ^ E.card := by
    have hcongr : ∑ A ∈ D.filter (· ⊆ E), p ^ (A \ E).card =
        ((D.filter (· ⊆ E)).card : ℝ) := by
      calc ∑ A ∈ D.filter (· ⊆ E), p ^ (A \ E).card
          = ∑ _A ∈ D.filter (· ⊆ E), (1 : ℝ) :=
            sum_congr rfl fun A hA => by rw [sdiff_eq_empty_iff_subset.mpr (mem_filter.mp hA).2,
              card_empty, pow_zero]
        _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one]
    rw [hcongr]
    have hsub : D.filter (· ⊆ E) ⊆ E.powerset := fun A hA =>
      mem_powerset.mpr (mem_filter.mp hA).2
    exact_mod_cast (card_le_card hsub).trans_eq (card_powerset E)
  have h2 := sum_sdiff_not_subset_le hp0 hs E
  linarith

/-- Reduce a positive DNF modulo a conditioned edge set `E`, dropping terms contained in `E` and
removing `E` from the rest. -/
@[expose] def reduceDNF (E : Finset (Edge n)) (D : PosDNF n) : PosDNF n :=
  (D.filter (fun A => ¬A ⊆ E)).image (· \ E)

/-- Every member of `reduceDNF E D` is nonempty, disjoint from `E`, and of the form `A \ E`. -/
theorem mem_reduceDNF_props {E : Finset (Edge n)} {D : PosDNF n} {B : Finset (Edge n)}
    (hB : B ∈ reduceDNF E D) :
    B.Nonempty ∧ Disjoint B E ∧ ∃ A ∈ D, ¬A ⊆ E ∧ A \ E = B := by
  obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
  simp only [mem_filter] at hA
  exact ⟨sdiff_nonempty.mpr hA.2, disjoint_sdiff_self_left, A, hA.1, hA.2, rfl⟩

/-- When `E ⊆ G` and no term of `D` is contained in `E`, `reduceDNF E D` matches `D` on `G`. -/
theorem reduceDNF_eval_iff {E G : Finset (Edge n)} {D : PosDNF n}
    (hEG : E ⊆ G) (hno : ∀ A ∈ D, ¬A ⊆ E) :
    (reduceDNF E D).eval G ↔ D.eval G := by
  constructor
  · rintro ⟨B, hB, hBG⟩
    obtain ⟨_, _, A, hAD, _, rfl⟩ := mem_reduceDNF_props hB
    exact ⟨A, hAD, by
      intro e he
      by_cases heE : e ∈ E
      · exact hEG heE
      · exact hBG (mem_sdiff.mpr ⟨he, heE⟩)⟩
  · rintro ⟨A, hAD, hAG⟩
    exact ⟨A \ E, mem_image.mpr ⟨A, mem_filter.mpr ⟨hAD, hno A hAD⟩, rfl⟩,
      sdiff_subset.trans hAG⟩

/-- Reducing a `(p, γ)`-spread DNF modulo `E` yields a `(p, 2 ^ #E * γ)`-spread DNF. -/
theorem isSpread_reduceDNF {p γ : ℝ} (hp0 : 0 ≤ p) (hγ : 0 ≤ γ)
    {D : PosDNF n} (hs : IsSpread p γ D) (E : Finset (Edge n)) :
    IsSpread p ((2 : ℝ) ^ E.card * γ) (reduceDNF E D) := by
  intro S
  unfold extSum
  by_cases hSE : Disjoint S E
  · have himg : (reduceDNF E D).filter (S ⊂ ·) ⊆
        (D.filter (fun A => ¬A ⊆ E ∪ S ∧ S ⊆ A)).image (· \ E) := by
      intro B hB
      simp only [mem_filter] at hB
      obtain ⟨_, _, A, hAD, _, rfl⟩ := mem_reduceDNF_props hB.1
      refine mem_image.mpr ⟨A, mem_filter.mpr ⟨hAD, ?_, hB.2.subset.trans sdiff_subset⟩, rfl⟩
      intro hsub
      apply hB.2.not_subset
      intro e he
      rcases mem_union.mp (hsub (mem_sdiff.mp he).1) with heE | heS
      · exact absurd heE (mem_sdiff.mp he).2
      · exact heS
    have h1 : ∑ B ∈ (reduceDNF E D).filter (S ⊂ ·), p ^ (B \ S).card ≤
        ∑ A ∈ D.filter (fun A => ¬A ⊆ E ∪ S ∧ S ⊆ A), p ^ ((A \ E) \ S).card := by
      refine (sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => pow_nonneg hp0 _).trans ?_
      exact sum_image_le_of_nonneg fun _ _ => pow_nonneg hp0 _
    refine h1.trans ?_
    rw [← sum_fiberwise_of_maps_to (g := fun A => A ∩ E) (t := E.powerset)
      (fun A _ => mem_powerset.mpr inter_subset_right)]
    calc ∑ T₀ ∈ E.powerset,
            ∑ A ∈ (D.filter (fun A => ¬A ⊆ E ∪ S ∧ S ⊆ A)).filter (fun A => A ∩ E = T₀),
              p ^ ((A \ E) \ S).card
        ≤ ∑ _T₀ ∈ E.powerset, γ := by
            refine sum_le_sum fun T₀ _ => ?_
            have hsub : (D.filter (fun A => ¬A ⊆ E ∪ S ∧ S ⊆ A)).filter (fun A => A ∩ E = T₀) ⊆
                D.filter ((T₀ ∪ S) ⊂ ·) := by
              intro A hA
              simp only [mem_filter] at hA ⊢
              refine ⟨hA.1.1, Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩⟩
              · exact union_subset (hA.2 ▸ inter_subset_left) hA.1.2.2
              · intro heq
                apply hA.1.2.1
                rw [← heq]
                exact union_subset_union (hA.2 ▸ inter_subset_right) Subset.rfl
            have hcongr : ∀ A ∈ (D.filter (fun A => ¬A ⊆ E ∪ S ∧ S ⊆ A)).filter
                (fun A => A ∩ E = T₀), p ^ ((A \ E) \ S).card = p ^ (A \ (T₀ ∪ S)).card := by
              intro A hA
              have hT : A ∩ E = T₀ := (mem_filter.mp hA).2
              congr 2
              ext e
              simp only [mem_sdiff, mem_union, ← hT, mem_inter]
              tauto
            rw [sum_congr rfl hcongr]
            exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hp0 _).trans
              (hs (T₀ ∪ S))
      _ = (2 : ℝ) ^ E.card * γ := by
            rw [sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  · have hemp : (reduceDNF E D).filter (S ⊂ ·) = ∅ := by
      rw [filter_eq_empty_iff]
      intro B hB hSB
      exact hSE (disjoint_of_subset_left hSB.subset (mem_reduceDNF_props hB).2.1)
    rw [hemp, sum_empty]
    positivity

/-! ### Pair DNFs and signed pair DNFs -/

/-- A disjunction `⋁_{A ∈ dom} ([A] ∧ ¬(neg A))` indexed by distinct positive edge sets `dom`. -/
structure PairDNF (n : ℕ) where
  /-- The distinct positive conjunctions. -/
  dom : PosDNF n
  /-- For each `A ∈ dom`, the negated positive DNF guarding `A`. -/
  neg : Finset (Edge n) → PosDNF n

/-- Semantic evaluation of a `PairDNF`. -/
@[expose] def PairDNF.eval (F : PairDNF n) (G : Finset (Edge n)) : Prop :=
  ∃ A ∈ F.dom, A ⊆ G ∧ ¬(F.neg A).eval G

instance (F : PairDNF n) (G : Finset (Edge n)) : Decidable (F.eval G) :=
  inferInstanceAs (Decidable (∃ A ∈ F.dom, A ⊆ G ∧ ¬(F.neg A).eval G))

/-- The empty `PairDNF`, always evaluating to `False`. -/
@[expose] def PairDNF.empty : PairDNF n :=
  ⟨∅, fun _ => ∅⟩

/-- A single paired term `[A] ∧ ¬D` encoded as a `PairDNF`. -/
@[expose] def PairDNF.singleton (A : Finset (Edge n)) (D : PosDNF n) : PairDNF n :=
  ⟨{A}, fun _ => D⟩

/-- The empty `PairDNF` always evaluates to `False`. -/
@[simp] theorem PairDNF.eval_empty (G : Finset (Edge n)) : ¬(PairDNF.empty : PairDNF n).eval G := by
  simp [PairDNF.eval, PairDNF.empty]

/-- Evaluating a singleton `PairDNF` checks `A ⊆ G ∧ ¬D.eval G`. -/
@[simp] theorem PairDNF.eval_singleton (A : Finset (Edge n)) (D : PosDNF n)
    (G : Finset (Edge n)) : (PairDNF.singleton A D).eval G ↔ A ⊆ G ∧ ¬D.eval G := by
  simp [PairDNF.eval, PairDNF.singleton]

/-- A single paired term `[pos] ∧ ¬neg` (used as an input entry to `greedyClean`). -/
structure PairTerm (n : ℕ) where
  /-- Positive conjunction of edges. -/
  pos : Finset (Edge n)
  /-- Negated positive DNF guarding `pos`. -/
  neg : PosDNF n

/-- View a `PairTerm` as a singleton `PairDNF`. -/
@[expose] def PairTerm.toPairDNF (t : PairTerm n) : PairDNF n :=
  PairDNF.singleton t.pos t.neg

/-- A `PairDNF` bundled with a polarity bit `pol` (negating the output when `pol = true`). -/
structure SignedPairDNF (n : ℕ) where
  /-- Polarity bit (`true` means negated). -/
  pol : Bool
  /-- Underlying `PairDNF`. -/
  body : PairDNF n

/-- Boolean evaluation of a `SignedPairDNF`. -/
@[expose] def SignedPairDNF.eval (S : SignedPairDNF n) (G : Finset (Edge n)) : Bool :=
  decide (S.body.eval G) ^^ S.pol

/-- Negating a `SignedPairDNF` simply flips its polarity bit. -/
@[expose] def SignedPairDNF.not (S : SignedPairDNF n) : SignedPairDNF n :=
  ⟨!S.pol, S.body⟩

/-- Negating a `SignedPairDNF` negates its Boolean output. -/
@[simp] theorem SignedPairDNF.eval_not (S : SignedPairDNF n) (G : Finset (Edge n)) :
    S.not.eval G = !S.eval G := by
  by_cases h : S.body.eval G <;> cases S.pol <;> simp [SignedPairDNF.eval, SignedPairDNF.not, h]

/-- Constant `b` as a `SignedPairDNF`. -/
@[expose] def SignedPairDNF.const (b : Bool) : SignedPairDNF n :=
  ⟨b, PairDNF.empty⟩

/-- Evaluating a constant `SignedPairDNF` returns its constant bit. -/
@[simp] theorem SignedPairDNF.eval_const (b : Bool) (G : Finset (Edge n)) :
    (SignedPairDNF.const b).eval G = b := by
  cases b <;> simp [SignedPairDNF.const, SignedPairDNF.eval]

/-- Single positive edge literal `e` as a `SignedPairDNF`. -/
@[expose] def SignedPairDNF.edgeLit (e : Edge n) : SignedPairDNF n :=
  ⟨false, ⟨{ {e} }, fun _ => ∅⟩⟩

/-- Evaluating an edge literal checks membership in `G`. -/
@[simp] theorem SignedPairDNF.eval_edgeLit (e : Edge n) (G : Finset (Edge n)) :
    (SignedPairDNF.edgeLit e).eval G = decide (e ∈ G) := by
  simp [SignedPairDNF.edgeLit, SignedPairDNF.eval, PairDNF.eval]

/-- Well-formedness and spreadness of a `PairDNF` on edge set `E` with width `r` and spread `γ`. -/
@[expose] def PairDNF.WellFormed (E : Finset (Edge n)) (p γ : ℝ) (r : ℕ) (F : PairDNF n) : Prop :=
  F.dom.BoundedIn E r ∧ IsSpread p γ F.dom ∧
    ∀ A ∈ F.dom, (F.neg A).BoundedIn E r ∧ IsSpread p γ (F.neg A) ∧
      ∀ B ∈ F.neg A, Disjoint B A

/-- The empty `PairDNF` is well-formed for every `0 ≤ γ`. -/
theorem PairDNF.wellFormed_empty (E : Finset (Edge n)) {p γ : ℝ} (hγ : 0 ≤ γ) (r : ℕ) :
    (PairDNF.empty : PairDNF n).WellFormed E p γ r :=
  ⟨fun _ h => by simp [PairDNF.empty] at h, isSpread_empty hγ,
    fun _ h => by simp [PairDNF.empty] at h⟩

/-- Smallness invariant for a `PosDNF` on `G ∪ E_X`. -/
@[expose] def SmallOn (k : ℕ) (G E_X : Finset (Edge n)) (D : PosDNF n) : Prop :=
  ∀ A ∈ D, A ⊆ G ∪ E_X → Small k (A ∩ E_X)

/-- Smallness invariant for a `PairDNF` on `G ∪ E_X`. -/
@[expose] def PairDNF.SmallOn (k : ℕ) (G E_X : Finset (Edge n)) (F : PairDNF n) : Prop :=
  RossmanClique.SmallOn k G E_X F.dom ∧
    ∀ A ∈ F.dom, A ⊆ G ∪ E_X → RossmanClique.SmallOn k G E_X (F.neg A)

/-- The empty `PairDNF` trivially satisfies `PairDNF.SmallOn`. -/
theorem PairDNF.smallOn_empty (k : ℕ) (G E_X : Finset (Edge n)) :
    (PairDNF.empty : PairDNF n).SmallOn k G E_X :=
  ⟨fun _ h => by simp [PairDNF.empty] at h, fun _ h => by simp [PairDNF.empty] at h⟩

/-! ### Moment-method paired Janson lemma -/

/-- Heavy negative terms appearing in at least a `τ`-fraction of the petals `P ∈ B`. -/
@[expose] noncomputable def heavyTerms (B : PosDNF n) (D : Finset (Edge n) → PosDNF n)
    (τ : ℝ) : PosDNF n :=
  (B.biUnion D).filter fun B₀ => τ * (B.card : ℝ) ≤ ((B.filter fun P => B₀ ∈ D P).card : ℝ)

/-- Light negative terms appearing in strictly fewer than a `τ`-fraction of the petals `P ∈ B`. -/
private noncomputable def lightTerms (B : PosDNF n) (D : Finset (Edge n) → PosDNF n)
    (τ : ℝ) : PosDNF n :=
  (B.biUnion D).filter fun B₀ => ((B.filter fun P => B₀ ∈ D P).card : ℝ) < τ * (B.card : ℝ)

/-- Heavy terms preserve spreadness up to a factor `1 / τ`. -/
theorem isSpread_heavyTerms {p γ τ : ℝ} (hp0 : 0 ≤ p) (hγ : 0 ≤ γ) (hτ : 0 < τ)
    {B : PosDNF n} {D : Finset (Edge n) → PosDNF n}
    (hD : ∀ P ∈ B, IsSpread p γ (D P)) :
    IsSpread p (γ / τ) (heavyTerms B D τ) := by
  intro S
  by_cases hB : B.Nonempty
  · have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hB)
    rw [extSum, le_div_iff₀ hτ]
    have hmul : (∑ B₀ ∈ (heavyTerms B D τ).filter (S ⊂ ·), p ^ (B₀ \ S).card) *
        (τ * (B.card : ℝ)) ≤
        ∑ P ∈ B, extSum p (D P) S := by
      rw [sum_mul]
      calc ∑ B₀ ∈ (heavyTerms B D τ).filter (S ⊂ ·), p ^ (B₀ \ S).card * (τ * (B.card : ℝ))
          ≤ ∑ B₀ ∈ (heavyTerms B D τ).filter (S ⊂ ·),
              p ^ (B₀ \ S).card * ((B.filter fun P => B₀ ∈ D P).card : ℝ) := by
              refine sum_le_sum fun B₀ hB₀ => ?_
              have hmem := (mem_filter.mp (mem_filter.mp hB₀).1).2
              exact mul_le_mul_of_nonneg_left hmem (pow_nonneg hp0 _)
        _ = ∑ B₀ ∈ (heavyTerms B D τ).filter (S ⊂ ·),
              ∑ P ∈ B, if B₀ ∈ D P then p ^ (B₀ \ S).card else 0 := by
              refine sum_congr rfl fun B₀ _ => ?_
              simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
                mul_sum]
              exact sum_congr rfl fun P _ => by split_ifs <;> ring
        _ = ∑ P ∈ B, ∑ B₀ ∈ (heavyTerms B D τ).filter (S ⊂ ·),
              if B₀ ∈ D P then p ^ (B₀ \ S).card else 0 := sum_comm
        _ ≤ ∑ P ∈ B, extSum p (D P) S := by
              refine sum_le_sum fun P _ => ?_
              rw [← sum_filter, extSum]
              refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => pow_nonneg hp0 _
              intro B₀ hB₀
              simp only [mem_filter] at hB₀ ⊢
              exact ⟨hB₀.2, hB₀.1.2⟩
    have hsum : ∑ P ∈ B, extSum p (D P) S ≤ (B.card : ℝ) * γ := by
      calc ∑ P ∈ B, extSum p (D P) S ≤ ∑ _P ∈ B, γ := sum_le_sum fun P hP => hD P hP S
        _ = (B.card : ℝ) * γ := by rw [sum_const, nsmul_eq_mul]
    have : (∑ B₀ ∈ (heavyTerms B D τ).filter (S ⊂ ·), p ^ (B₀ \ S).card) * τ * (B.card : ℝ) ≤
        γ * (B.card : ℝ) := by linarith
    exact le_of_mul_le_mul_right this hBpos
  · rw [not_nonempty_iff_eq_empty.mp hB]
    simp only [heavyTerms, biUnion_empty, filter_empty, extSum, sum_empty]
    exact div_nonneg hγ hτ.le

/-- Partial-overlap petal sum bound in paired Janson peeling. -/
private theorem lightBad_peel_mid {p M_lo : ℝ} (hp0 : 0 ≤ p) (hM0 : 0 ≤ M_lo)
    {B : PosDNF n} (hBlo : ∀ S : Finset (Edge n), S.Nonempty → extSum p B S ≤ M_lo)
    (F' : Finset (Edge n)) :
    ∑ P ∈ B.filter (fun P => ¬P ⊆ F' ∧ ¬Disjoint P F'), p ^ (P \ F').card ≤
      (2 : ℝ) ^ F'.card * M_lo := by
  rw [← sum_fiberwise_of_maps_to (g := fun P => P ∩ F') (t := F'.powerset)
    (fun P _ => mem_powerset.mpr inter_subset_right)]
  calc ∑ S ∈ F'.powerset,
          ∑ P ∈ (B.filter (fun P => ¬P ⊆ F' ∧ ¬Disjoint P F')).filter (fun P => P ∩ F' = S),
            p ^ (P \ F').card
      ≤ ∑ _S ∈ F'.powerset, M_lo := by
          refine sum_le_sum fun S _ => ?_
          by_cases hSn : S.Nonempty
          · have hsub : (B.filter (fun P => ¬P ⊆ F' ∧ ¬Disjoint P F')).filter
                (fun P => P ∩ F' = S) ⊆ B.filter (S ⊂ ·) := by
              intro P hP
              simp only [mem_filter] at hP ⊢
              refine ⟨hP.1.1, Finset.ssubset_iff_subset_ne.mpr ⟨hP.2 ▸ inter_subset_left, ?_⟩⟩
              intro heq
              exact hP.1.2.1 (heq ▸ (hP.2 ▸ inter_subset_right))
            have hc : ∀ P ∈ (B.filter (fun P => ¬P ⊆ F' ∧ ¬Disjoint P F')).filter
                (fun P => P ∩ F' = S), p ^ (P \ F').card = p ^ (P \ S).card := by
              intro P hP
              rw [← (mem_filter.mp hP).2, sdiff_inter_self_left]
            rw [sum_congr rfl hc]
            exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hp0 _).trans
              (hBlo S hSn)
          · rw [filter_eq_empty_iff.mpr]
            · simp [hM0]
            · intro P hP heq
              simp only [mem_filter] at hP
              exact hP.2.2 (disjoint_iff_inter_eq_empty.mpr
                (heq.trans (not_nonempty_iff_eq_empty.mp hSn)))
    _ = (2 : ℝ) ^ F'.card * M_lo := by
          rw [sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- Subcase `¬P ⊆ F', B₀ ⊆ F'` of `lightBad_peel_le`. -/
private theorem lightBad_peel_sub_B0 {p M_lo τ : ℝ} {e : ℕ}
    (hp0 : 0 ≤ p) (hM0 : 0 ≤ M_lo) (hτ0 : 0 ≤ τ)
    {B : PosDNF n} {D : Finset (Edge n) → PosDNF n}
    (he : ∀ P ∈ B, P.card = e)
    (hBlo : ∀ S : Finset (Edge n), S.Nonempty → extSum p B S ≤ M_lo)
    (F' : Finset (Edge n)) :
    ∑ P ∈ B.filter (fun P => ¬P ⊆ F'), p ^ (P \ F').card *
      ∑ B₀ ∈ ((D P).filter (· ∈ lightTerms B D τ)).filter (· ⊆ F'), p ^ (B₀ \ F').card ≤
      (2 : ℝ) ^ F'.card * (τ * ((B.card : ℝ) * p ^ e)) + (2 : ℝ) ^ (2 * F'.card) * M_lo := by
  set L := lightTerms B D τ
  set μ : ℝ := (B.card : ℝ) * p ^ e
  have hmid := lightBad_peel_mid hp0 hM0 hBlo F'
  rw [← sum_filter_add_sum_filter_not (B.filter (fun P => ¬P ⊆ F')) (fun P => Disjoint P F')]
  refine add_le_add ?_ ?_
  · calc ∑ P ∈ (B.filter (fun P => ¬P ⊆ F')).filter (fun P => Disjoint P F'),
            p ^ (P \ F').card * ∑ B₀ ∈ ((D P).filter (· ∈ L)).filter (· ⊆ F'), p ^ (B₀ \ F').card
        ≤ ∑ P ∈ B, p ^ e * ∑ B₀ ∈ F'.powerset.filter (· ∈ L),
            if B₀ ∈ D P then (1 : ℝ) else 0 := by
            refine (sum_le_sum fun P hP => ?_).trans (sum_le_sum_of_subset_of_nonneg
              ((filter_subset _ _).trans (filter_subset _ _)) fun _ _ _ =>
                mul_nonneg (pow_nonneg hp0 _) (sum_nonneg fun _ _ => by split_ifs <;> norm_num))
            simp only [mem_filter] at hP
            rw [hP.2.sdiff_eq_left, he P hP.1.1]
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hp0 _)
            rw [← sum_filter]
            have hc : ∑ B₀ ∈ ((D P).filter (· ∈ L)).filter (· ⊆ F'), p ^ (B₀ \ F').card =
                ∑ _B₀ ∈ ((D P).filter (· ∈ L)).filter (· ⊆ F'), (1 : ℝ) :=
              sum_congr rfl fun B₀ hB₀ => by
                rw [sdiff_eq_empty_iff_subset.mpr (mem_filter.mp hB₀).2, card_empty, pow_zero]
            rw [hc]
            refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by norm_num
            intro B₀ hB₀
            simp only [mem_filter, mem_powerset] at hB₀ ⊢
            exact ⟨⟨hB₀.2, hB₀.1.2⟩, hB₀.1.1⟩
      _ = p ^ e * ∑ B₀ ∈ F'.powerset.filter (· ∈ L),
            ((B.filter fun P => B₀ ∈ D P).card : ℝ) := by
            rw [← mul_sum, sum_comm]
            congr 1
            exact sum_congr rfl fun B₀ _ => by simp
      _ ≤ p ^ e * ∑ _B₀ ∈ F'.powerset.filter (· ∈ L), (τ * (B.card : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (sum_le_sum fun B₀ hB₀ => ?_) (pow_nonneg hp0 _)
            exact (mem_filter.mp (mem_filter.mp hB₀).2).2.le
      _ ≤ (2 : ℝ) ^ F'.card * (τ * μ) := by
            rw [sum_const, nsmul_eq_mul]
            have hc : ((F'.powerset.filter (· ∈ L)).card : ℝ) ≤ (2 : ℝ) ^ F'.card := by
              exact_mod_cast (card_filter_le _ _).trans_eq (card_powerset F')
            have hpe : 0 ≤ p ^ e := pow_nonneg hp0 _
            have hτ0' : 0 ≤ τ * (B.card : ℝ) := mul_nonneg hτ0 (Nat.cast_nonneg _)
            calc p ^ e * (((F'.powerset.filter (· ∈ L)).card : ℝ) * (τ * (B.card : ℝ)))
                ≤ p ^ e * ((2 : ℝ) ^ F'.card * (τ * (B.card : ℝ))) := by gcongr
              _ = (2 : ℝ) ^ F'.card * (τ * μ) := by
                simp only [μ]
                ring
  · have hnd : (B.filter (fun P => ¬P ⊆ F')).filter (fun P => ¬Disjoint P F') =
        B.filter (fun P => ¬P ⊆ F' ∧ ¬Disjoint P F') := by
      ext P
      simp only [mem_filter, and_assoc]
    rw [hnd]
    calc _ ≤ ∑ P ∈ B.filter (fun P => ¬P ⊆ F' ∧ ¬Disjoint P F'),
              p ^ (P \ F').card * (2 : ℝ) ^ F'.card := by
            refine sum_le_sum fun P _ => mul_le_mul_of_nonneg_left ?_ (pow_nonneg hp0 _)
            have hc : ∑ B₀ ∈ ((D P).filter (· ∈ L)).filter (· ⊆ F'), p ^ (B₀ \ F').card =
                ((((D P).filter (· ∈ L)).filter (· ⊆ F')).card : ℝ) := by
              calc _ = ∑ _B₀ ∈ ((D P).filter (· ∈ L)).filter (· ⊆ F'), (1 : ℝ) :=
                    sum_congr rfl fun B₀ hB₀ => by
                      rw [sdiff_eq_empty_iff_subset.mpr (mem_filter.mp hB₀).2, card_empty, pow_zero]
                _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one]
            rw [hc]
            exact_mod_cast (card_le_card fun B₀ hB₀ =>
              mem_powerset.mpr (mem_filter.mp hB₀).2).trans_eq (card_powerset F')
      _ = (∑ P ∈ B.filter (fun P => ¬P ⊆ F' ∧ ¬Disjoint P F'), p ^ (P \ F').card) *
            (2 : ℝ) ^ F'.card := by rw [← sum_mul]
      _ ≤ ((2 : ℝ) ^ F'.card * M_lo) * (2 : ℝ) ^ F'.card := by gcongr
      _ = (2 : ℝ) ^ (2 * F'.card) * M_lo := by
            rw [two_mul, pow_add]
            ring

/-- Sub-bound for the `¬P ⊆ F', ¬B₀ ⊆ F'` piece of `lightBad_peel_le`. -/
private theorem lightBad_peel_nsub_B0 {p γ M_lo τ : ℝ} {e : ℕ}
    (hp0 : 0 ≤ p) (hγ0 : 0 ≤ γ) (hM0 : 0 ≤ M_lo)
    {B : PosDNF n} {D : Finset (Edge n) → PosDNF n}
    (he : ∀ P ∈ B, P.card = e)
    (hD : ∀ P ∈ B, IsSpread p γ (D P))
    (hBlo : ∀ S : Finset (Edge n), S.Nonempty → extSum p B S ≤ M_lo)
    (F' : Finset (Edge n)) :
    ∑ P ∈ B.filter (fun P => ¬P ⊆ F'), p ^ (P \ F').card *
        ∑ B₀ ∈ ((D P).filter (· ∈ lightTerms B D τ)).filter (fun B₀ => ¬B₀ ⊆ F'),
          p ^ (B₀ \ F').card ≤
      ((B.card : ℝ) * p ^ e + (2 : ℝ) ^ F'.card * M_lo) * ((2 : ℝ) ^ F'.card * γ) := by
  set μ : ℝ := (B.card : ℝ) * p ^ e
  set L := lightTerms B D τ
  have hmid := lightBad_peel_mid hp0 hM0 hBlo F'
  have hPsum : ∑ P ∈ B.filter (fun P => ¬P ⊆ F'), p ^ (P \ F').card ≤
      μ + (2 : ℝ) ^ F'.card * M_lo := by
    rw [← sum_filter_add_sum_filter_not (B.filter (fun P => ¬P ⊆ F')) (fun P => Disjoint P F')]
    have hd : ∑ P ∈ (B.filter (fun P => ¬P ⊆ F')).filter (fun P => Disjoint P F'),
        p ^ (P \ F').card ≤ μ := by
      calc _ = ∑ P ∈ (B.filter (fun P => ¬P ⊆ F')).filter (fun P => Disjoint P F'), p ^ e :=
            sum_congr rfl fun P hP => by
              simp only [mem_filter] at hP
              rw [hP.2.sdiff_eq_left, he P hP.1.1]
        _ ≤ ∑ _P ∈ B, p ^ e := sum_le_sum_of_subset_of_nonneg
              ((filter_subset _ _).trans (filter_subset _ _)) fun _ _ _ => pow_nonneg hp0 _
        _ = μ := by rw [sum_const, nsmul_eq_mul]
    have hnd : (B.filter (fun P => ¬P ⊆ F')).filter (fun P => ¬Disjoint P F') =
        B.filter (fun P => ¬P ⊆ F' ∧ ¬Disjoint P F') := by
      ext P
      simp only [mem_filter, and_assoc]
    rw [hnd]
    linarith
  calc _ ≤ ∑ P ∈ B.filter (fun P => ¬P ⊆ F'), p ^ (P \ F').card * ((2 : ℝ) ^ F'.card * γ) := by
          refine sum_le_sum fun P hP => mul_le_mul_of_nonneg_left ?_ (pow_nonneg hp0 _)
          have hsub : ((D P).filter (· ∈ L)).filter (fun B₀ => ¬B₀ ⊆ F') ⊆
              (D P).filter (fun B₀ => ¬B₀ ⊆ F') := fun B₀ hB₀ => by
            simp only [mem_filter] at hB₀ ⊢
            exact ⟨hB₀.1.1, hB₀.2⟩
          exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hp0 _).trans
            (sum_sdiff_not_subset_le hp0 (hD P (mem_filter.mp hP).1) F')
    _ = (∑ P ∈ B.filter (fun P => ¬P ⊆ F'), p ^ (P \ F').card) * ((2 : ℝ) ^ F'.card * γ) := by
          rw [← sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hPsum (by positivity)

/-- Helper peeling bound for the light-witness `m`-th moment in paired Janson. -/
private theorem lightBad_peel_le {p γ M_lo τ θ : ℝ} {e : ℕ}
    (hp0 : 0 ≤ p) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hM0 : 0 ≤ M_lo) (hτ0 : 0 ≤ τ) (hθ : 0 ≤ θ)
    {B : PosDNF n} {D : Finset (Edge n) → PosDNF n}
    (he : ∀ P ∈ B, P.card = e)
    (hdisj : ∀ P ∈ B, ∀ B₀ ∈ D P, Disjoint B₀ P)
    (hD : ∀ P ∈ B, IsSpread p γ (D P))
    (hBlo : ∀ S : Finset (Edge n), S.Nonempty → extSum p B S ≤ M_lo)
    (hμ_inv : 1 ≤ θ * ((B.card : ℝ) * p ^ e))
    (hM_ratio : M_lo ≤ θ * ((B.card : ℝ) * p ^ e))
    (hγθ : γ ≤ θ) (hτθ : τ ≤ θ)
    (F' : Finset (Edge n)) :
    ∑ P ∈ B, ∑ B₀ ∈ (D P).filter (· ∈ lightTerms B D τ),
        p ^ ((P ∪ B₀) \ F').card ≤
      ((B.card : ℝ) * p ^ e) * (2 : ℝ) ^ (2 * F'.card + 3) * θ := by
  set μ : ℝ := (B.card : ℝ) * p ^ e
  set L := lightTerms B D τ
  have hμ0 : 0 ≤ μ := by positivity
  have hpow2 : (1 : ℝ) ≤ (2 : ℝ) ^ F'.card := one_le_pow₀ (by norm_num)
  have hrew : ∑ P ∈ B, ∑ B₀ ∈ (D P).filter (· ∈ L), p ^ ((P ∪ B₀) \ F').card =
      ∑ P ∈ B, p ^ (P \ F').card *
        ∑ B₀ ∈ (D P).filter (· ∈ L), p ^ (B₀ \ F').card := by
    refine sum_congr rfl fun P hP => ?_
    rw [mul_sum]
    refine sum_congr rfl fun B₀ hB₀ => ?_
    rw [union_sdiff_distrib, card_union_of_disjoint
      ((hdisj P hP B₀ (mem_filter.mp hB₀).1).symm.mono sdiff_subset sdiff_subset), pow_add]
  rw [hrew, ← sum_filter_add_sum_filter_not B (· ⊆ F')]
  have hc1 : ∑ P ∈ B.filter (· ⊆ F'), p ^ (P \ F').card *
      ∑ B₀ ∈ (D P).filter (· ∈ L), p ^ (B₀ \ F').card ≤ (2 : ℝ) ^ (2 * F'.card + 1) := by
    calc _ ≤ ∑ _P ∈ B.filter (· ⊆ F'), (2 : ℝ) ^ F'.card * (1 + γ) := by
            refine sum_le_sum fun P hP => ?_
            simp only [mem_filter] at hP
            rw [sdiff_eq_empty_iff_subset.mpr hP.2, card_empty, pow_zero, one_mul]
            exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              fun _ _ _ => pow_nonneg hp0 _).trans (sum_sdiff_all_le hp0 (hD P hP.1) F')
      _ ≤ (2 : ℝ) ^ F'.card * ((2 : ℝ) ^ F'.card * (1 + γ)) := by
            rw [sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast (card_le_card (fun P hP =>
              mem_powerset.mpr (mem_filter.mp hP).2)).trans_eq (card_powerset F')
      _ ≤ (2 : ℝ) ^ (2 * F'.card + 1) := by
            rw [show (2 : ℝ) ^ (2 * F'.card + 1) = (2 : ℝ) ^ F'.card * ((2 : ℝ) ^ F'.card * 2) by
              rw [pow_succ, two_mul, pow_add]
              ring]
            gcongr
            linarith
  have hsplit2 : ∑ P ∈ B.filter (fun P => ¬P ⊆ F'), p ^ (P \ F').card *
      ∑ B₀ ∈ (D P).filter (· ∈ L), p ^ (B₀ \ F').card =
      (∑ P ∈ B.filter (fun P => ¬P ⊆ F'), p ^ (P \ F').card *
        ∑ B₀ ∈ ((D P).filter (· ∈ L)).filter (· ⊆ F'), p ^ (B₀ \ F').card) +
      (∑ P ∈ B.filter (fun P => ¬P ⊆ F'), p ^ (P \ F').card *
        ∑ B₀ ∈ ((D P).filter (· ∈ L)).filter (fun B₀ => ¬B₀ ⊆ F'), p ^ (B₀ \ F').card) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun P _ => by rw [← mul_add, sum_filter_add_sum_filter_not]
  rw [hsplit2]
  have hc2a := lightBad_peel_nsub_B0 (τ := τ) hp0 hγ0 hM0 he hD hBlo F'
  have hc2b := lightBad_peel_sub_B0 (D := D) hp0 hM0 hτ0 he hBlo F'
  set K : ℝ := (2 : ℝ) ^ F'.card
  have hK2 : (2 : ℝ) ^ (2 * F'.card) = K ^ 2 := by rw [two_mul, pow_add, sq]
  have hK21 : (2 : ℝ) ^ (2 * F'.card + 1) = 2 * K ^ 2 := by
    rw [pow_succ, hK2]
    ring
  have hK23 : (2 : ℝ) ^ (2 * F'.card + 3) = 8 * K ^ 2 := by
    rw [pow_add, hK2]
    norm_num
    ring
  have h1' : (2 : ℝ) ^ (2 * F'.card + 1) ≤ 2 * K ^ 2 * (μ * θ) := by
    rw [hK21]
    nlinarith [sq_nonneg K]
  have h2a' : (μ + K * M_lo) * (K * γ) ≤ 2 * K ^ 2 * (μ * θ) := by
    have : M_lo * γ ≤ θ * μ * 1 := mul_le_mul hM_ratio hγ1 hγ0 (mul_nonneg hθ hμ0)
    have : K ≤ K ^ 2 := by nlinarith
    have : μ * γ ≤ μ * θ := mul_le_mul_of_nonneg_left hγθ hμ0
    nlinarith [sq_nonneg K]
  have h2b1' : K * (τ * μ) ≤ K ^ 2 * (μ * θ) := by
    have : τ * μ ≤ μ * θ := by nlinarith
    nlinarith [mul_nonneg hμ0 hθ]
  have h2b2' : (2 : ℝ) ^ (2 * F'.card) * M_lo ≤ K ^ 2 * (μ * θ) := by
    rw [hK2]
    nlinarith [sq_nonneg K]
  rw [hK23]
  have : 0 ≤ K ^ 2 * (μ * θ) := by positivity
  linarith

/-- Moment bound for the number of petals `P ∈ B` contained in `G` that are killed by a light
negative term in `G ∪ E_X`. -/
private theorem bernExpect_lightBad_pow_le {s E_X : Finset (Edge n)} {p γ M_lo τ θ : ℝ}
    {e r_D : ℕ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hM0 : 0 ≤ M_lo) (hτ0 : 0 ≤ τ) (hθ : 0 ≤ θ)
    {B : PosDNF n} {D : Finset (Edge n) → PosDNF n}
    (hBs : ∀ P ∈ B, P ⊆ s)
    (he : ∀ P ∈ B, P.card = e)
    (hDs : ∀ P ∈ B, ∀ B₀ ∈ D P, B₀ ⊆ s ∧ B₀.card ≤ r_D ∧ Disjoint B₀ P)
    (hD : ∀ P ∈ B, IsSpread p γ (D P))
    (hBlo : ∀ S : Finset (Edge n), S.Nonempty → extSum p B S ≤ M_lo)
    (hμ_inv : 1 ≤ θ * ((B.card : ℝ) * p ^ e))
    (hM_ratio : M_lo ≤ θ * ((B.card : ℝ) * p ^ e))
    (hγθ : γ ≤ θ) (hτθ : τ ≤ θ)
    (m : ℕ) :
    bernExpect s p (fun G =>
      (∑ P ∈ B, ∑ B₀ ∈ (D P).filter (· ∈ lightTerms B D τ),
        if P ∪ (B₀ \ E_X) ⊆ G then (1 : ℝ) else 0) ^ m) ≤
      (((B.card : ℝ) * p ^ e) * (2 : ℝ) ^ (2 * (m * (e + r_D) + E_X.card) + 3) * θ) ^ m := by
  set L := lightTerms B D τ
  set Y : Finset (Edge n) → ℝ := fun G =>
    ∑ P ∈ B, ∑ B₀ ∈ (D P).filter (· ∈ L), if P ∪ (B₀ \ E_X) ⊆ G then (1 : ℝ) else 0
  set K₀ : ℝ := ((B.card : ℝ) * p ^ e) *
    (2 : ℝ) ^ (2 * (m * (e + r_D) + E_X.card) + 3) * θ
  have haux : ∀ j : ℕ, j ≤ m → ∀ F : Finset (Edge n), F ⊆ s → F.card ≤ (m - j) * (e + r_D) →
      bernExpect s p (fun G => (if F ⊆ G then (1 : ℝ) else 0) * (Y G) ^ j) ≤
        p ^ F.card * K₀ ^ j := by
    intro j
    induction j with
    | zero =>
      intro _ F hFs _
      simp only [pow_zero, mul_one]
      have hsub : bernExpect s p (fun G => if F ⊆ G then (1 : ℝ) else 0) =
          bernProb s p (fun R => F ⊆ R) :=
        bernExpect_congr fun G _ => by by_cases h : F ⊆ G <;> simp [h]
      rw [hsub]
      exact (bernProb_subset hFs p).le
    | succ j ih =>
      intro hjm F hFs hFcard
      have hrew : ∀ G, (if F ⊆ G then (1 : ℝ) else 0) * (Y G) ^ (j + 1) =
          ∑ P ∈ B, ∑ B₀ ∈ (D P).filter (· ∈ L),
            (if F ∪ (P ∪ (B₀ \ E_X)) ⊆ G then (1 : ℝ) else 0) * (Y G) ^ j := by
        intro G
        rw [pow_succ', ← mul_assoc]
        simp only [Y, mul_sum, sum_mul]
        refine sum_congr rfl fun P _ => sum_congr rfl fun B₀ _ => ?_
        by_cases h1 : F ⊆ G <;> by_cases h2 : P ∪ (B₀ \ E_X) ⊆ G <;>
          simp [h1, h2, union_subset_iff]
      rw [bernExpect_congr fun G _ => hrew G, bernExpect_sum]
      calc ∑ P ∈ B, bernExpect s p (fun G => ∑ B₀ ∈ (D P).filter (· ∈ L),
              (if F ∪ (P ∪ (B₀ \ E_X)) ⊆ G then (1 : ℝ) else 0) * (Y G) ^ j)
          = ∑ P ∈ B, ∑ B₀ ∈ (D P).filter (· ∈ L), bernExpect s p (fun G =>
              (if F ∪ (P ∪ (B₀ \ E_X)) ⊆ G then (1 : ℝ) else 0) * (Y G) ^ j) :=
            sum_congr rfl fun P _ => bernExpect_sum _ s p _
        _ ≤ ∑ P ∈ B, ∑ B₀ ∈ (D P).filter (· ∈ L),
              p ^ (F ∪ (P ∪ (B₀ \ E_X))).card * K₀ ^ j := by
            refine sum_le_sum fun P hP => sum_le_sum fun B₀ hB₀ => ?_
            have hB₀' := hDs P hP B₀ (mem_filter.mp hB₀).1
            refine ih (by omega) (F ∪ (P ∪ (B₀ \ E_X)))
              (union_subset hFs (union_subset (hBs P hP) (sdiff_subset.trans hB₀'.1))) ?_
            have h1 := card_union_le F (P ∪ (B₀ \ E_X))
            have h2 := card_union_le P (B₀ \ E_X)
            have h3 : (B₀ \ E_X).card ≤ r_D := (card_le_card sdiff_subset).trans hB₀'.2.1
            have h4 : P.card = e := he P hP
            have h5 : (m - j) * (e + r_D) = (m - (j + 1)) * (e + r_D) + (e + r_D) := by
              rw [← Nat.succ_mul]; congr 1; omega
            omega
        _ ≤ p ^ F.card * K₀ ^ j *
              ∑ P ∈ B, ∑ B₀ ∈ (D P).filter (· ∈ L), p ^ ((P ∪ B₀) \ (F ∪ E_X)).card := by
            rw [mul_sum]
            refine sum_le_sum fun P _ => ?_
            rw [mul_sum]
            refine sum_le_sum fun B₀ _ => ?_
            have hsub : (P ∪ B₀) \ (F ∪ E_X) ⊆ (P ∪ (B₀ \ E_X)) \ F := by
              intro x hx
              simp only [mem_sdiff, mem_union] at hx ⊢
              exact ⟨hx.1.imp id (fun hB => ⟨hB, fun hE => hx.2 (Or.inr hE)⟩),
                fun hF => hx.2 (Or.inl hF)⟩
            have hcard : F.card + ((P ∪ B₀) \ (F ∪ E_X)).card ≤
                (F ∪ (P ∪ (B₀ \ E_X))).card := by
              have hsp : F ∪ (P ∪ (B₀ \ E_X)) = F ∪ ((P ∪ (B₀ \ E_X)) \ F) :=
                union_sdiff_self_eq_union.symm
              rw [hsp, card_union_of_disjoint disjoint_sdiff]
              exact Nat.add_le_add_left (card_le_card hsub) F.card
            have hp : p ^ (F ∪ (P ∪ (B₀ \ E_X))).card ≤
                p ^ F.card * p ^ ((P ∪ B₀) \ (F ∪ E_X)).card := by
              rw [← pow_add]
              exact pow_le_pow_of_le_one hp0 hp1 hcard
            have hK0 : 0 ≤ K₀ ^ j := by positivity
            calc p ^ (F ∪ (P ∪ (B₀ \ E_X))).card * K₀ ^ j
                ≤ (p ^ F.card * p ^ ((P ∪ B₀) \ (F ∪ E_X)).card) * K₀ ^ j :=
                  mul_le_mul_of_nonneg_right hp hK0
              _ = p ^ F.card * K₀ ^ j * p ^ ((P ∪ B₀) \ (F ∪ E_X)).card := by ring
        _ ≤ p ^ F.card * K₀ ^ j * K₀ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine (lightBad_peel_le hp0 hγ0 hγ1 hM0 hτ0 hθ he
              (fun P hP B₀ hB₀ => (hDs P hP B₀ hB₀).2.2) hD hBlo
              hμ_inv hM_ratio hγθ hτθ (F ∪ E_X)).trans ?_
            have hcard : (F ∪ E_X).card ≤ m * (e + r_D) + E_X.card := by
              have h1 := card_union_le F E_X
              have h2 : (m - (j + 1)) * (e + r_D) ≤ m * (e + r_D) :=
                Nat.mul_le_mul_right _ (Nat.sub_le _ _)
              omega
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hθ
            exact pow_le_pow_right₀ (by norm_num) (by omega)
        _ = p ^ F.card * K₀ ^ (j + 1) := by rw [pow_succ]; ring
  have h0 := haux m le_rfl ∅ (empty_subset s) (by simp)
  simpa only [empty_subset, ↓reduceIte, one_mul, card_empty, pow_zero] using h0

open scoped Classical in
/-- Extended Janson lower tail for a uniform-size `e`-petal family `B` inside `s` whose nonempty
extension sums are bounded by `M_lo`:
`Pr[#(B.filter (· ⊆ G)) ≤ (#B * p ^ e) / 2] ≤ exp(-(#B * p ^ e) / (8 * (1 + 2 ^ e * M_lo)))`. -/
theorem bernProb_uniform_petal_le_half {s : Finset (Edge n)} {B : Finset (Finset (Edge n))}
    {p M_lo : ℝ} {e : ℕ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hM0 : 0 ≤ M_lo)
    (hBs : ∀ P ∈ B, P ⊆ s) (he : ∀ P ∈ B, P.card = e)
    (hBlo : ∀ S : Finset (Edge n), S.Nonempty → extSum p B S ≤ M_lo) :
    bernProb s p (fun G => ((B.filter (· ⊆ G)).card : ℝ) ≤ ((B.card : ℝ) * p ^ e) / 2) ≤
      Real.exp (-((B.card : ℝ) * p ^ e) / (8 * (1 + (2 : ℝ) ^ e * M_lo))) := by
  have hsum_eq : ∑ P ∈ B, p ^ P.card = (B.card : ℝ) * p ^ e := by
    rw [sum_congr rfl fun P hP => by rw [he P hP], sum_const, nsmul_eq_mul]
  rw [← hsum_eq]
  refine bernProb_card_filter_subset_le_half hp0 hp1 (by positivity) hBs fun P hP => ?_
  rw [← sum_fiberwise_of_maps_to (g := fun Q => Q ∩ P) (t := P.powerset)
    (fun Q _ => mem_powerset.mpr inter_subset_right)]
  calc ∑ S ∈ P.powerset,
          ∑ Q ∈ ((B.erase P).filter (fun Q => ¬Disjoint P Q)).filter (fun Q => Q ∩ P = S),
            p ^ (Q \ P).card
      ≤ ∑ _S ∈ P.powerset, M_lo := by
          refine sum_le_sum fun S _ => ?_
          by_cases hSn : S.Nonempty
          · have hsub : ((B.erase P).filter (fun Q => ¬Disjoint P Q)).filter
                (fun Q => Q ∩ P = S) ⊆ B.filter (S ⊂ ·) := by
              intro Q hQ
              simp only [mem_filter, mem_erase] at hQ ⊢
              refine ⟨hQ.1.1.2, Finset.ssubset_iff_subset_ne.mpr ⟨hQ.2 ▸ inter_subset_left, ?_⟩⟩
              intro heq
              have hQP : Q ⊆ P := heq ▸ (hQ.2 ▸ inter_subset_right)
              have hcard : Q.card = P.card := by rw [he Q hQ.1.1.2, he P hP]
              exact hQ.1.1.1 (eq_of_subset_of_card_le hQP hcard.ge)
            have hc : ∀ Q ∈ ((B.erase P).filter (fun Q => ¬Disjoint P Q)).filter
                (fun Q => Q ∩ P = S), p ^ (Q \ P).card = p ^ (Q \ S).card := by
              intro Q hQ; rw [← (mem_filter.mp hQ).2, sdiff_inter_self_left]
            rw [sum_congr rfl hc]
            exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hp0 _).trans
              (hBlo S hSn)
          · rw [filter_eq_empty_iff.mpr]
            · simp [hM0]
            · intro Q hQ heq
              simp only [mem_filter] at hQ
              exact hQ.2 (disjoint_iff_inter_eq_empty.mpr
                (by rw [inter_comm]; exact heq.trans (not_nonempty_iff_eq_empty.mp hSn)))
    _ = (2 : ℝ) ^ e * M_lo := by
          rw [sum_const, card_powerset, he P hP, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- **Paired Janson lemma**: outside a bad event of probability at most
`exp (-μ / (8 * (1 + 2^e * M_lo))) + (2 ^ (2 * c + 4) * θ) ^ m`, if no heavy term holds in
`G ∪ E_X`, then some petal `P ∈ B` satisfies `P ⊆ G` (hence `P ⊆ G ∪ E_X`) and
`¬(D P).eval (G ∪ E_X)`. -/
theorem bernProb_pairJanson_bad_le {s E_X : Finset (Edge n)} {p γ M_lo τ θ : ℝ}
    {e r_D : ℕ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hM0 : 0 ≤ M_lo) (hτ0 : 0 ≤ τ) (hθ : 0 ≤ θ)
    {B : PosDNF n} {D : Finset (Edge n) → PosDNF n}
    (hμ_pos : 0 < (B.card : ℝ) * p ^ e)
    (hBs : ∀ P ∈ B, P ⊆ s)
    (he : ∀ P ∈ B, P.card = e)
    (hDs : ∀ P ∈ B, ∀ B₀ ∈ D P, B₀ ⊆ s ∧ B₀.card ≤ r_D ∧ Disjoint B₀ P)
    (hD : ∀ P ∈ B, IsSpread p γ (D P))
    (hBlo : ∀ S : Finset (Edge n), S.Nonempty → extSum p B S ≤ M_lo)
    (hμ_inv : 1 ≤ θ * ((B.card : ℝ) * p ^ e))
    (hM_ratio : M_lo ≤ θ * ((B.card : ℝ) * p ^ e))
    (hγθ : γ ≤ θ) (hτθ : τ ≤ θ)
    (m : ℕ) :
    bernProb s p (fun G =>
      ¬(heavyTerms B D τ).eval (G ∪ E_X) ∧
        ∀ P ∈ B, ¬(P ⊆ G ∧ ¬(D P).eval (G ∪ E_X))) ≤
      Real.exp (-((B.card : ℝ) * p ^ e) / (8 * (1 + (2 : ℝ) ^ e * M_lo))) +
        ((2 : ℝ) ^ (2 * (m * (e + r_D) + E_X.card) + 4) * θ) ^ m := by
  set μ : ℝ := (B.card : ℝ) * p ^ e
  set L := lightTerms B D τ
  set Y : Finset (Edge n) → ℝ := fun G =>
    ∑ P ∈ B, ∑ B₀ ∈ (D P).filter (· ∈ L), if P ∪ (B₀ \ E_X) ⊆ G then (1 : ℝ) else 0
  have hcov : ∀ G, G ⊆ s →
      (¬(heavyTerms B D τ).eval (G ∪ E_X) ∧ ∀ P ∈ B, ¬(P ⊆ G ∧ ¬(D P).eval (G ∪ E_X))) →
      ((B.filter (· ⊆ G)).card : ℝ) ≤ μ / 2 ∨ μ / 2 ≤ Y G := by
    intro G _ ⟨hnoH, hnoP⟩
    by_cases hX : ((B.filter (· ⊆ G)).card : ℝ) ≤ μ / 2
    · exact Or.inl hX
    · right
      have hXY : ((B.filter (· ⊆ G)).card : ℝ) ≤ Y G := by
        rw [card_filter, Nat.cast_sum]
        refine sum_le_sum fun P hP => ?_
        split_ifs with hPG
        · push_cast
          have hDP : (D P).eval (G ∪ E_X) := by
            by_contra hnot; exact hnoP P hP ⟨hPG, hnot⟩
          obtain ⟨B₀, hB₀, hB₀sub⟩ := hDP
          have hB₀L : B₀ ∈ L := by
            simp only [L, lightTerms, mem_filter]
            refine ⟨mem_biUnion.mpr ⟨P, hP, hB₀⟩, ?_⟩
            by_contra! hge
            exact hnoH ⟨B₀, mem_filter.mpr ⟨mem_biUnion.mpr ⟨P, hP, hB₀⟩, hge⟩, hB₀sub⟩
          have hsub : P ∪ (B₀ \ E_X) ⊆ G := union_subset hPG fun x hx => by
            rcases mem_union.mp (hB₀sub (mem_sdiff.mp hx).1) with hG | hE
            · exact hG
            · exact absurd hE (mem_sdiff.mp hx).2
          have hle := single_le_sum
            (f := fun B₁ => if P ∪ (B₁ \ E_X) ⊆ G then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) (mem_filter.mpr ⟨hB₀, hB₀L⟩)
          simpa only [hsub, ↓reduceIte] using hle
        · push_cast
          exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
      linarith
  have h1 : bernProb s p (fun G => ((B.filter (· ⊆ G)).card : ℝ) ≤ μ / 2) ≤
      Real.exp (-μ / (8 * (1 + (2 : ℝ) ^ e * M_lo))) :=
    bernProb_uniform_petal_le_half hp0 hp1 hM0 hBs he hBlo
  have h2 : bernProb s p (fun G => μ / 2 ≤ Y G) ≤
      ((2 : ℝ) ^ (2 * (m * (e + r_D) + E_X.card) + 4) * θ) ^ m := by
    have hY0 : ∀ G, 0 ≤ Y G := fun G =>
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hmono : bernProb s p (fun G => μ / 2 ≤ Y G) ≤
        bernProb s p (fun G => (μ / 2) ^ m ≤ (Y G) ^ m) :=
      bernProb_mono hp0 hp1 fun G _ hG => pow_le_pow_left₀ (by positivity) hG m
    refine hmono.trans ((bernProb_markov hp0 hp1 (by positivity)
      (fun G _ => pow_nonneg (hY0 G) m)).trans ?_)
    have hmom := bernExpect_lightBad_pow_le (E_X := E_X) hp0 hp1 hγ0 hγ1 hM0 hτ0 hθ hBs he
      hDs hD hBlo hμ_inv hM_ratio hγθ hτθ m
    refine (div_le_div_of_nonneg_right hmom (by positivity)).trans_eq ?_
    rw [← div_pow]
    congr 1
    have hμne : μ ≠ 0 := hμ_pos.ne'
    rw [show (2 * (m * (e + r_D) + E_X.card) + 4) = (2 * (m * (e + r_D) + E_X.card) + 3) + 1 by
      omega, pow_succ]
    field_simp [hμne]
    ring
  exact ((bernProb_mono hp0 hp1 hcov).trans (bernProb_or_le s hp0 hp1 _ _)).trans
    (add_le_add h1 h2)

/-- Lower-tail witness bound for each heavy term `B₀ ∈ heavyTerms B D τ`: some petal `P ∈ B`
carrying `B₀` appears in `G`, failing with probability at most
`exp (-(τ * μ) / (8 * (1 + 2^e * M_lo)))`. -/
theorem bernProb_heavy_witness_bad_le {s : Finset (Edge n)} {p M_lo τ : ℝ} {e : ℕ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hM0 : 0 ≤ M_lo)
    {B : PosDNF n} {D : Finset (Edge n) → PosDNF n}
    (hBs : ∀ P ∈ B, P ⊆ s) (he : ∀ P ∈ B, P.card = e)
    (hBlo : ∀ S : Finset (Edge n), S.Nonempty → extSum p B S ≤ M_lo)
    {B₀ : Finset (Edge n)} (hB₀ : B₀ ∈ heavyTerms B D τ) :
    bernProb s p (fun G => ∀ P ∈ B, B₀ ∈ D P → ¬P ⊆ G) ≤
      Real.exp (-(τ * ((B.card : ℝ) * p ^ e)) / (8 * (1 + (2 : ℝ) ^ e * M_lo))) := by
  set B' := B.filter fun P => B₀ ∈ D P
  set μ' : ℝ := ∑ P ∈ B', p ^ P.card
  have hμ'_eq : μ' = (B'.card : ℝ) * p ^ e := by
    dsimp only [μ']
    rw [sum_congr rfl fun P hP => by rw [he P (mem_filter.mp hP).1], sum_const, nsmul_eq_mul]
  have hμ'_ge : τ * ((B.card : ℝ) * p ^ e) ≤ μ' := by
    rw [hμ'_eq]
    have hmem := (mem_filter.mp hB₀).2
    have hpe : 0 ≤ p ^ e := pow_nonneg hp0 _
    nlinarith
  have hzero : bernProb s p (fun G => ∀ P ∈ B, B₀ ∈ D P → ¬P ⊆ G) ≤
      bernProb s p (fun G => ((B'.filter (· ⊆ G)).card : ℝ) ≤ μ' / 2) := by
    refine bernProb_mono hp0 hp1 fun G _ hG => ?_
    have hemp : B'.filter (· ⊆ G) = ∅ := by
      rw [filter_eq_empty_iff]
      intro P hP hPG
      exact hG P (mem_filter.mp hP).1 (mem_filter.mp hP).2 hPG
    rw [hemp, card_empty, Nat.cast_zero]
    have : 0 ≤ μ' := sum_nonneg fun _ _ => pow_nonneg hp0 _
    linarith
  refine hzero.trans ?_
  have hj := bernProb_card_filter_subset_le_half (s := s) (B := B') (D := (2 : ℝ) ^ e * M_lo)
    hp0 hp1 (by positivity) (fun P hP => hBs P (mem_filter.mp hP).1) (fun P hP => by
      have hPB : P ∈ B := (mem_filter.mp hP).1
      rw [← sum_fiberwise_of_maps_to (g := fun Q => Q ∩ P) (t := P.powerset)
        (fun Q _ => mem_powerset.mpr inter_subset_right)]
      calc ∑ S ∈ P.powerset,
              ∑ Q ∈ ((B'.erase P).filter (fun Q => ¬Disjoint P Q)).filter (fun Q => Q ∩ P = S),
                p ^ (Q \ P).card
          ≤ ∑ _S ∈ P.powerset, M_lo := by
              refine sum_le_sum fun S _ => ?_
              by_cases hSn : S.Nonempty
              · have hsub : ((B'.erase P).filter (fun Q => ¬Disjoint P Q)).filter
                    (fun Q => Q ∩ P = S) ⊆ B.filter (S ⊂ ·) := by
                  intro Q hQ
                  simp only [mem_filter, mem_erase, B'] at hQ ⊢
                  refine ⟨hQ.1.1.2.1,
                    Finset.ssubset_iff_subset_ne.mpr ⟨hQ.2 ▸ inter_subset_left, ?_⟩⟩
                  intro heq
                  have hQP : Q ⊆ P := heq ▸ (hQ.2 ▸ inter_subset_right)
                  have hcard : Q.card = P.card := by rw [he Q hQ.1.1.2.1, he P hPB]
                  exact hQ.1.1.1 (eq_of_subset_of_card_le hQP hcard.ge)
                have hc : ∀ Q ∈ ((B'.erase P).filter (fun Q => ¬Disjoint P Q)).filter
                    (fun Q => Q ∩ P = S), p ^ (Q \ P).card = p ^ (Q \ S).card := by
                  intro Q hQ; rw [← (mem_filter.mp hQ).2, sdiff_inter_self_left]
                rw [sum_congr rfl hc]
                exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hp0 _).trans
                  (hBlo S hSn)
              · rw [filter_eq_empty_iff.mpr]
                · simp [hM0]
                · intro Q hQ heq
                  simp only [mem_filter] at hQ
                  exact hQ.2 (disjoint_iff_inter_eq_empty.mpr
                    (by rw [inter_comm]; exact heq.trans (not_nonempty_iff_eq_empty.mp hSn)))
        _ = (2 : ℝ) ^ e * M_lo := by
              rw [sum_const, card_powerset, he P hPB, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat])
  refine hj.trans (Real.exp_le_exp.mpr ?_)
  have hden : (0 : ℝ) < 8 * (1 + (2 : ℝ) ^ e * M_lo) := by positivity
  rw [div_le_div_iff_of_pos_right hden]
  linarith

/-! ### Vertex-subsampling shrink lemma -/

/-- Restrict a positive DNF to the surviving vertex subset `U'` given fixed outside edges `Gout`. -/
@[expose] def restrictPosDNF (U' : Finset (Fin n)) (Gout : Finset (Edge n))
    (D : PosDNF n) : PosDNF n :=
  (D.filter fun A => A \ cliqueEdges U' ⊆ Gout).image fun A => A ∩ cliqueEdges U'

/-- Exact restriction semantics: for `G = Gout ∪ Gin` with `Gin ⊆ cliqueEdges V'` and
`Disjoint Gout (cliqueEdges V')`, restricting matches evaluation. -/
theorem eval_restrictPosDNF_iff {Gout Gin : Finset (Edge n)} {V' : Finset (Fin n)}
    {D : PosDNF n} (hGin : Gin ⊆ cliqueEdges V') (hdisj : Disjoint Gout (cliqueEdges V')) :
    (restrictPosDNF V' Gout D).eval Gin ↔ D.eval (Gout ∪ Gin) := by
  constructor
  · rintro ⟨A', hA', hsub⟩
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hA'
    simp only [mem_filter] at hA
    refine ⟨A, hA.1, fun e he => ?_⟩
    by_cases heV : e ∈ cliqueEdges V'
    · exact mem_union_right _ (hsub (mem_inter.mpr ⟨he, heV⟩))
    · exact mem_union_left _ (hA.2 (mem_sdiff.mpr ⟨he, heV⟩))
  · rintro ⟨A, hA, hsub⟩
    refine ⟨A ∩ cliqueEdges V', mem_image.mpr ⟨A, mem_filter.mpr ⟨hA, ?_⟩, rfl⟩, ?_⟩
    · intro e he
      simp only [mem_sdiff] at he
      rcases mem_union.mp (hsub he.1) with hG | hI
      · exact hG
      · exact absurd (hGin hI) he.2
    · intro e he
      simp only [mem_inter] at he
      rcases mem_union.mp (hsub he.1) with hG | hI
      · exact absurd he.2 (disjoint_left.mp hdisj hG)
      · exact hI

/-- Upper-bounding witness sum used in the `m`-th moment shrink lemma. -/
private def shrinkWitness (p : ℝ) (D : PosDNF n) (T : Finset (Edge n))
    (U' : Finset (Fin n)) (G : Finset (Edge n)) : ℝ :=
  ∑ A ∈ D.filter (T ⊂ ·), ∑ S ∈ A.powerset.filter (T ⊂ ·),
    if verts S ⊆ U' ∧ A \ S ⊆ G then p ^ (S \ T).card else 0

private theorem extSum_restrictPosDNF_le_shrinkWitness {p : ℝ} (hp0 : 0 ≤ p)
    (D : PosDNF n) (T : Finset (Edge n)) (U' : Finset (Fin n)) (G : Finset (Edge n)) :
    extSum p (restrictPosDNF U' (G \ cliqueEdges U') D) T ≤
      shrinkWitness p D T U' G := by
  unfold extSum shrinkWitness
  have himg : (restrictPosDNF U' (G \ cliqueEdges U') D).filter (T ⊂ ·) ⊆
      (D.filter fun A => T ⊂ A ∩ cliqueEdges U' ∧ A \ cliqueEdges U' ⊆ G).image
        (fun A => A ∩ cliqueEdges U') := by
    intro A' hA'
    simp only [mem_filter, restrictPosDNF] at hA'
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hA'.1
    simp only [mem_filter] at hA
    exact mem_image.mpr ⟨A, mem_filter.mpr ⟨hA.1, hA'.2, hA.2.trans sdiff_subset⟩, rfl⟩
  refine (sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => pow_nonneg hp0 _).trans ?_
  refine (sum_image_le_of_nonneg fun _ _ => pow_nonneg hp0 _).trans ?_
  have hsub : D.filter (fun A => T ⊂ A ∩ cliqueEdges U' ∧ A \ cliqueEdges U' ⊆ G) ⊆
      D.filter (T ⊂ ·) := fun A hA => by
    simp only [mem_filter] at hA ⊢
    exact ⟨hA.1, lt_of_lt_of_le hA.2.1 inter_subset_left⟩
  refine (sum_le_sum fun A hA => ?_).trans (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
    sum_nonneg fun _ _ => by split_ifs <;> [exact pow_nonneg hp0 _; norm_num])
  simp only [mem_filter] at hA
  set S := A ∩ cliqueEdges U'
  have hSmem : S ∈ A.powerset.filter (T ⊂ ·) :=
    mem_filter.mpr ⟨mem_powerset.mpr inter_subset_left, hA.2.1⟩
  have hcond : verts S ⊆ U' ∧ A \ S ⊆ G := by
    refine ⟨subset_cliqueEdges_iff.mp inter_subset_right, ?_⟩
    rw [show A \ S = A \ cliqueEdges U' by simp [S]]
    exact hA.2.2
  have hle := single_le_sum
    (f := fun S₁ => if verts S₁ ⊆ U' ∧ A \ S₁ ⊆ G then p ^ (S₁ \ T).card else 0)
    (fun _ _ => by split_ifs <;> [exact pow_nonneg hp0 _; norm_num]) hSmem
  simpa only [hcond.1, hcond.2, and_self, ↓reduceIte] using hle

/-- Inner `S`-sum bound in `shrink_peel_le` for a fixed term `A`. -/
private theorem shrink_peel_inner {p q : ℝ} {r : ℕ}
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {A : Finset (Edge n)} (hAr : A.card ≤ r)
    (T : Finset (Edge n)) (Vprev : Finset (Fin n)) (Rprev : Finset (Edge n)) :
    ∑ S ∈ A.powerset.filter (T ⊂ ·),
      q ^ (verts S \ Vprev).card * p ^ (A \ (T ∪ ((A \ S) ∩ Rprev))).card ≤
    ∑ W ∈ Rprev.powerset,
      (2 : ℝ) ^ r *
        ((if T ∪ W ⊂ A then q * p ^ (A \ (T ∪ W)).card else 0) +
          ∑ e ∈ cliqueEdges Vprev,
            if e ∉ T ∪ W ∧ T ∪ W ∪ {e} ⊆ A then
              p * p ^ (A \ (T ∪ W ∪ {e})).card
            else 0) := by
  rw [← sum_fiberwise_of_maps_to (g := fun S => (A \ S) ∩ Rprev) (t := Rprev.powerset)
    (fun S _ => mem_powerset.mpr inter_subset_right)]
  refine sum_le_sum fun W _ => ?_
  have hpt : ∀ S ∈ (A.powerset.filter (T ⊂ ·)).filter (fun S => (A \ S) ∩ Rprev = W),
      q ^ (verts S \ Vprev).card * p ^ (A \ (T ∪ ((A \ S) ∩ Rprev))).card ≤
      (if T ∪ W ⊂ A then q * p ^ (A \ (T ∪ W)).card else 0) +
        ∑ e ∈ cliqueEdges Vprev,
          if e ∉ T ∪ W ∧ T ∪ W ∪ {e} ⊆ A then
            p * p ^ (A \ (T ∪ W ∪ {e})).card
          else 0 := by
    intro S hS
    simp only [mem_filter, mem_powerset] at hS
    rw [hS.2]
    have hdisjWS : Disjoint W S := by
      rw [← hS.2]
      exact disjoint_of_subset_left inter_subset_left disjoint_sdiff_self_left
    have hWA : W ⊆ A := hS.2 ▸ inter_subset_left.trans sdiff_subset
    obtain ⟨e₀, he₀⟩ := sdiff_nonempty.mpr hS.1.2.not_subset
    simp only [mem_sdiff] at he₀
    have he₀_not : e₀ ∉ T ∪ W := by
      simp only [mem_union, not_or]
      exact ⟨he₀.2, fun hW => disjoint_left.mp hdisjWS hW he₀.1⟩
    have hTW_ssub : T ∪ W ⊂ A := by
      refine Finset.ssubset_iff_subset_ne.mpr
        ⟨union_subset (hS.1.2.subset.trans hS.1.1) hWA, ?_⟩
      intro heq
      exact he₀_not (heq ▸ hS.1.1 he₀.1)
    by_cases hv : verts S ⊆ Vprev
    · refine le_add_of_nonneg_of_le (by split_ifs; positivity) ?_
      have he₀_mem : e₀ ∈ cliqueEdges Vprev := by
        rw [mem_cliqueEdges]
        exact ((verts_singleton e₀).symm.trans_subset
          (verts_mono (singleton_subset_iff.mpr he₀.1))).trans hv
      have hsubA : T ∪ W ∪ {e₀} ⊆ A :=
        union_subset hTW_ssub.subset (singleton_subset_iff.mpr (hS.1.1 he₀.1))
      have hle := single_le_sum
        (f := fun e => if e ∉ T ∪ W ∧ T ∪ W ∪ {e} ⊆ A then
          p * p ^ (A \ (T ∪ W ∪ {e})).card else 0)
        (fun _ _ => by split_ifs <;> positivity) he₀_mem
      rw [ite_eq_left_iff.mpr fun hn => absurd ⟨he₀_not, hsubA⟩ hn] at hle
      refine le_trans ?_ hle
      have hqle : q ^ (verts S \ Vprev).card ≤ 1 := pow_le_one₀ hq0 hq1
      have hcard : (A \ (T ∪ W)).card = (A \ (T ∪ W ∪ {e₀})).card + 1 := by
        have h1 : A \ (T ∪ W) = insert e₀ (A \ (T ∪ W ∪ {e₀})) := by
          ext x
          simp only [mem_sdiff, mem_insert, mem_union, mem_singleton]
          constructor
          · rintro ⟨hxA, hxTW⟩
            by_cases hxe : x = e₀
            · exact Or.inl hxe
            · exact Or.inr ⟨hxA, by tauto⟩
          · rintro (rfl | ⟨hxA, h⟩)
            · exact ⟨hS.1.1 he₀.1, by simp only [mem_union, not_or] at he₀_not; tauto⟩
            · exact ⟨hxA, by tauto⟩
        rw [h1, card_insert_of_notMem (by simp)]
      rw [hcard, pow_succ']
      calc q ^ (verts S \ Vprev).card * (p * p ^ (A \ (T ∪ W ∪ {e₀})).card)
          ≤ 1 * (p * p ^ (A \ (T ∪ W ∪ {e₀})).card) :=
            mul_le_mul_of_nonneg_right hqle (by positivity)
        _ = p * p ^ (A \ (T ∪ W ∪ {e₀})).card := one_mul _
    · refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun _ _ => by split_ifs <;> positivity)
      simp only [hTW_ssub, ↓reduceIte]
      have hpos : 1 ≤ (verts S \ Vprev).card := card_pos.mpr (sdiff_nonempty.mpr hv)
      have hqle : q ^ (verts S \ Vprev).card ≤ q := by
        simpa only [pow_one] using pow_le_pow_of_le_one hq0 hq1 hpos
      exact mul_le_mul_of_nonneg_right hqle (pow_nonneg hp0 _)
  refine (sum_le_sum hpt).trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (add_nonneg (by split_ifs <;> positivity)
    (sum_nonneg fun _ _ => by split_ifs <;> positivity))
  have hc : ((A.powerset.filter (T ⊂ ·)).filter (fun S => (A \ S) ∩ Rprev = W)).card ≤ 2 ^ r :=
    ((card_filter_le _ _).trans (card_filter_le _ _)).trans
      ((card_powerset A).le.trans (Nat.pow_le_pow_right (by norm_num) hAr))
  exact_mod_cast hc

/-- Spread sum over supersets `U₀ ⊆ A` (allowing `A = U₀`). -/
private theorem sum_sdiff_superset_le {p M : ℝ} (hp0 : 0 ≤ p)
    {D : PosDNF n} (hs : IsSpread p M D) (U₀ : Finset (Edge n)) :
    ∑ A ∈ D.filter (U₀ ⊆ ·), p ^ (A \ U₀).card ≤ 1 + M := by
  rw [← sum_filter_add_sum_filter_not (D.filter (U₀ ⊆ ·)) (· = U₀)]
  have heq : ∑ A ∈ (D.filter (U₀ ⊆ ·)).filter (· = U₀), p ^ (A \ U₀).card ≤ 1 := by
    by_cases hm : U₀ ∈ D.filter (U₀ ⊆ ·)
    · have : (D.filter (U₀ ⊆ ·)).filter (· = U₀) = {U₀} := by
        ext A
        simp only [mem_filter, mem_singleton]
        exact ⟨fun h => h.2, by rintro rfl; exact ⟨mem_filter.mp hm, rfl⟩⟩
      rw [this, sum_singleton, Finset.sdiff_self, card_empty, pow_zero]
    · have : (D.filter (U₀ ⊆ ·)).filter (· = U₀) = ∅ := by
        rw [filter_eq_empty_iff]
        rintro A hA rfl
        exact hm hA
      rw [this, sum_empty]
      norm_num
  have hne : ∑ A ∈ (D.filter (U₀ ⊆ ·)).filter (· ≠ U₀), p ^ (A \ U₀).card ≤ M := by
    refine (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => pow_nonneg hp0 _).trans (hs U₀)
    intro A hA
    simp only [mem_filter] at hA ⊢
    exact ⟨hA.1.1, Finset.ssubset_iff_subset_ne.mpr ⟨hA.1.2, hA.2.symm⟩⟩
  linarith

/-- Peeling step for the `m`-th moment of `shrinkWitness`. -/
private theorem shrink_peel_le {p q M : ℝ} {r : ℕ}
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {D : PosDNF n} (hDr : ∀ A ∈ D, A.card ≤ r) (hs : IsSpread p M D)
    (T : Finset (Edge n)) (Vprev : Finset (Fin n)) (Rprev : Finset (Edge n)) :
    ∑ A ∈ D.filter (T ⊂ ·), ∑ S ∈ A.powerset.filter (T ⊂ ·),
        p ^ (S \ T).card * q ^ (verts S \ Vprev).card * p ^ ((A \ S) \ Rprev).card ≤
      (2 : ℝ) ^ (Rprev.card + r) * (q * M + (Vprev.card.choose 2 : ℝ) * p * (1 + M)) := by
  have hrew : ∀ A ∈ D.filter (T ⊂ ·), ∀ S ∈ A.powerset.filter (T ⊂ ·),
      p ^ (S \ T).card * q ^ (verts S \ Vprev).card * p ^ ((A \ S) \ Rprev).card =
      q ^ (verts S \ Vprev).card * p ^ (A \ (T ∪ ((A \ S) ∩ Rprev))).card := by
    intro A _ S hS
    simp only [mem_filter, mem_powerset] at hS
    have hcard : (S \ T).card + ((A \ S) \ Rprev).card = (A \ (T ∪ ((A \ S) ∩ Rprev))).card := by
      have hdisj : Disjoint (S \ T) ((A \ S) \ Rprev) :=
        disjoint_sdiff.mono sdiff_subset sdiff_subset
      rw [← card_union_of_disjoint hdisj]
      congr 1
      ext e
      simp only [mem_union, mem_sdiff, mem_inter]
      have := fun (h : e ∈ S) => hS.1 h
      have := fun (h : e ∈ T) => hS.2.subset h
      tauto
    rw [mul_right_comm, ← pow_add, hcard, mul_comm]
  rw [sum_congr rfl fun A hA => sum_congr rfl fun S hS => hrew A hA S hS]
  refine (sum_le_sum fun A hA => shrink_peel_inner hp0 hq0 hq1 (hDr A (mem_filter.mp hA).1)
    T Vprev Rprev).trans ?_
  rw [sum_comm]
  calc _ ≤ ∑ _W ∈ Rprev.powerset, (2 : ℝ) ^ r *
          (q * M + (Vprev.card.choose 2 : ℝ) * p * (1 + M)) := by
          refine sum_le_sum fun W _ => ?_
          rw [← mul_sum, sum_add_distrib]
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
          · rw [← sum_filter, ← mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ hq0
            refine (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => pow_nonneg hp0 _).trans
              (hs (T ∪ W))
            intro A hA
            simp only [mem_filter] at hA ⊢
            exact ⟨hA.1.1, hA.2⟩
          · rw [sum_comm]
            calc _ ≤ ∑ _e ∈ cliqueEdges Vprev, p * (1 + M) := by
                    refine sum_le_sum fun e _ => ?_
                    set U₀ := T ∪ W ∪ {e}
                    have h1 : ∑ A ∈ D.filter (T ⊂ ·),
                        (if e ∉ T ∪ W ∧ U₀ ⊆ A then p * p ^ (A \ U₀).card else 0) ≤
                        p * ∑ A ∈ D.filter (U₀ ⊆ ·), p ^ (A \ U₀).card := by
                      rw [← sum_filter, ← mul_sum]
                      refine mul_le_mul_of_nonneg_left
                        (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => pow_nonneg hp0 _) hp0
                      intro A hA
                      simp only [mem_filter] at hA ⊢
                      exact ⟨hA.1.1, hA.2.2⟩
                    exact h1.trans (mul_le_mul_of_nonneg_left (sum_sdiff_superset_le hp0 hs U₀) hp0)
              _ = (Vprev.card.choose 2 : ℝ) * p * (1 + M) := by
                    rw [sum_const, card_cliqueEdges, nsmul_eq_mul]
                    ring
    _ = (2 : ℝ) ^ (Rprev.card + r) * (q * M + (Vprev.card.choose 2 : ℝ) * p * (1 + M)) := by
          rw [sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
          ring

/-- Constant factor for the vertex-subsampling shrink lemma. -/
@[expose] def shrinkConst (m r : ℕ) : ℝ :=
  (2 : ℝ) ^ (m * r + r) * (1 + ((2 * (m + 1) * r).choose 2 : ℝ))

/-- Uniform upper bound comparing the per-step shrink peeling bound to `shrinkConst`. -/
private theorem shrink_peel_le_shrinkConst {p q M : ℝ} {r m : ℕ}
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hM0 : 0 ≤ M)
    {Vp : Finset (Fin n)} {Rp : Finset (Edge n)}
    (hVp_le : Vp.card ≤ 2 * (m + 1) * r) (hRp_le : Rp.card ≤ m * r) :
    (2 : ℝ) ^ (Rp.card + r) * (q * M + (Vp.card.choose 2 : ℝ) * p * (1 + M)) ≤
      shrinkConst m r * (q * M + p * (1 + M)) := by
  have hch : (Vp.card.choose 2 : ℝ) ≤ ((2 * (m + 1) * r).choose 2 : ℝ) := by
    exact_mod_cast Nat.choose_le_choose 2 hVp_le
  have h2p : (2 : ℝ) ^ (Rp.card + r) ≤ (2 : ℝ) ^ (m * r + r) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hinner : q * M + (Vp.card.choose 2 : ℝ) * p * (1 + M) ≤
      (1 + ((2 * (m + 1) * r).choose 2 : ℝ)) * (q * M + p * (1 + M)) := by
    nlinarith [mul_nonneg hq0 hM0, mul_nonneg hp0 (add_nonneg zero_le_one hM0),
      Nat.cast_nonneg (α := ℝ) ((2 * (m + 1) * r).choose 2)]
  calc _ ≤ (2 : ℝ) ^ (m * r + r) *
          ((1 + ((2 * (m + 1) * r).choose 2 : ℝ)) * (q * M + p * (1 + M))) :=
        mul_le_mul h2p hinner (by positivity) (by positivity)
    _ = shrinkConst m r * (q * M + p * (1 + M)) := by
        simp only [shrinkConst]
        ring

/-- Inductive `j`-th moment bound for `shrinkWitness` conditioned on `Vp ⊆ U'` and `Rp ⊆ G`. -/
private theorem shrinkWitness_moment_le {V : Finset (Fin n)} {p q M : ℝ} {r m : ℕ}
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hM0 : 0 ≤ M)
    {D : PosDNF n} (hDV : ∀ A ∈ D, A.card ≤ r ∧ A ⊆ cliqueEdges V) (hs : IsSpread p M D)
    (T : Finset (Edge n)) :
    ∀ j : ℕ, j ≤ m →
      ∀ (Vp : Finset (Fin n)) (Rp : Finset (Edge n)),
        Vp ⊆ V → Rp ⊆ cliqueEdges V →
        Vp.card ≤ 2 * (m - j + 1) * r → Rp.card ≤ (m - j) * r →
        bernExpect V q (fun U' => bernExpect (cliqueEdges V) p (fun G =>
          (if Vp ⊆ U' ∧ Rp ⊆ G then (1 : ℝ) else 0) * (shrinkWitness p D T U' G) ^ j)) ≤
          q ^ Vp.card * p ^ Rp.card * (shrinkConst m r * (q * M + p * (1 + M))) ^ j := by
  set W := shrinkWitness p D T
  set K₀ : ℝ := shrinkConst m r * (q * M + p * (1 + M))
  have hK₀ : 0 ≤ K₀ := by
    simp only [K₀, shrinkConst]
    positivity
  intro j
  induction j with
  | zero =>
    intro _ Vp Rp hVp hRp _ _
    simp only [pow_zero, mul_one]
    have hinner : ∀ U', bernExpect (cliqueEdges V) p (fun G =>
        if Vp ⊆ U' ∧ Rp ⊆ G then (1 : ℝ) else 0) =
        (if Vp ⊆ U' then (1 : ℝ) else 0) * p ^ Rp.card := by
      intro U'
      by_cases hU : Vp ⊆ U'
      · simp only [hU, true_and, ite_true, one_mul]
        have hsub : bernExpect (cliqueEdges V) p (fun G => if Rp ⊆ G then (1 : ℝ) else 0) =
            bernProb (cliqueEdges V) p (fun R => Rp ⊆ R) :=
          bernExpect_congr fun G _ => by by_cases h : Rp ⊆ G <;> simp [h]
        rw [hsub]
        exact bernProb_subset hRp p
      · simp only [hU, false_and, ite_false, zero_mul, bernExpect_const]
    rw [bernExpect_congr fun U' _ => hinner U']
    have hcomm : bernExpect V q (fun U' => (if Vp ⊆ U' then (1 : ℝ) else 0) * p ^ Rp.card) =
        p ^ Rp.card * bernProb V q (fun U' => Vp ⊆ U') := by
      rw [bernProb, ← bernExpect_mul_const]
      exact bernExpect_congr fun U' _ => by by_cases h : Vp ⊆ U' <;> simp [h, mul_comm]
    rw [hcomm, bernProb_subset hVp, mul_comm]
  | succ j ih =>
    intro hjm Vp Rp hVp hRp hVpc hRpc
    have hrew : ∀ U' G, (if Vp ⊆ U' ∧ Rp ⊆ G then (1 : ℝ) else 0) * (W U' G) ^ (j + 1) =
        ∑ A ∈ D.filter (T ⊂ ·), ∑ S ∈ A.powerset.filter (T ⊂ ·),
          p ^ (S \ T).card *
            ((if Vp ∪ verts S ⊆ U' ∧ Rp ∪ (A \ S) ⊆ G then (1 : ℝ) else 0) * (W U' G) ^ j) := by
      intro U' G
      rw [pow_succ', ← mul_assoc]
      simp only [W, shrinkWitness, mul_sum, sum_mul]
      refine sum_congr rfl fun A _ => sum_congr rfl fun S _ => ?_
      by_cases h1 : Vp ⊆ U' <;> by_cases h2 : Rp ⊆ G <;>
        by_cases h3 : verts S ⊆ U' <;> by_cases h4 : A \ S ⊆ G <;>
        simp [h1, h2, h3, h4, union_subset_iff]
    simp_rw [hrew, bernExpect_sum, bernExpect_mul_const]
    calc _ ≤ ∑ A ∈ D.filter (T ⊂ ·), ∑ S ∈ A.powerset.filter (T ⊂ ·),
              p ^ (S \ T).card *
                (q ^ (Vp ∪ verts S).card * p ^ (Rp ∪ (A \ S)).card * K₀ ^ j) := by
            refine sum_le_sum fun A hA => sum_le_sum fun S hS =>
              mul_le_mul_of_nonneg_left ?_ (pow_nonneg hp0 _)
            have hAD := hDV A (mem_filter.mp hA).1
            have hSA : S ⊆ A := mem_powerset.mp (mem_filter.mp hS).1
            refine ih (by omega) (Vp ∪ verts S) (Rp ∪ (A \ S))
              (union_subset hVp (subset_cliqueEdges_iff.mp (hSA.trans hAD.2)))
              (union_subset hRp (sdiff_subset.trans hAD.2)) ?_ ?_
            · have := card_union_le Vp (verts S)
              have : (verts S).card ≤ 2 * r :=
                (card_verts_le_two_mul S).trans (Nat.mul_le_mul_left 2
                  ((card_le_card hSA).trans hAD.1))
              have : 2 * (m - j + 1) * r = 2 * (m - (j + 1) + 1) * r + 2 * r := by
                have : m - j + 1 = m - (j + 1) + 1 + 1 := by omega
                rw [this]
                ring
              omega
            · have := card_union_le Rp (A \ S)
              have : (A \ S).card ≤ r := (card_le_card sdiff_subset).trans hAD.1
              have : (m - j) * r = (m - (j + 1)) * r + r := by
                rw [← Nat.succ_mul]
                congr 1
                omega
              omega
      _ = q ^ Vp.card * p ^ Rp.card * K₀ ^ j *
            ∑ A ∈ D.filter (T ⊂ ·), ∑ S ∈ A.powerset.filter (T ⊂ ·),
              p ^ (S \ T).card * q ^ (verts S \ Vp).card * p ^ ((A \ S) \ Rp).card := by
            rw [mul_sum]
            refine sum_congr rfl fun A _ => ?_
            rw [mul_sum]
            refine sum_congr rfl fun S _ => ?_
            have hcv : (Vp ∪ verts S).card = Vp.card + (verts S \ Vp).card := by
              rw [← union_sdiff_self_eq_union, card_union_of_disjoint disjoint_sdiff]
            have hcr : (Rp ∪ (A \ S)).card = Rp.card + ((A \ S) \ Rp).card := by
              rw [← union_sdiff_self_eq_union, card_union_of_disjoint disjoint_sdiff]
            rw [hcv, hcr, pow_add, pow_add]
            ring
      _ ≤ q ^ Vp.card * p ^ Rp.card * K₀ ^ j * K₀ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine (shrink_peel_le hp0 hq0 hq1 (fun A hA => (hDV A hA).1) hs T Vp Rp).trans ?_
            exact shrink_peel_le_shrinkConst hp0 hq0 hM0
              (hVpc.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
                (Nat.add_le_add_right (Nat.sub_le _ _) 1))))
              (hRpc.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
      _ = q ^ Vp.card * p ^ Rp.card * K₀ ^ (j + 1) := by
            rw [pow_succ]
            ring

/-- **Vertex-subsampling shrink lemma**: for a width-`r`, `(p, M)`-spread positive DNF `D` on `V`,
a fixed `T ⊆ cliqueEdges V` of size at most `r`, and any target `γ' > 0` and moment `m : ℕ`,
sampling `U' ⊆ V` with probability `q` and independent `G ⊆ cliqueEdges V` with probability `p`
gives `Pr[verts T ⊆ U' ∧ γ' ≤ extSum p (restrictPosDNF U' (G \ cliqueEdges U') D) T] ≤
  (shrinkConst m r * (q * M + p * (1 + M)) / γ') ^ m`. -/
theorem shrink_extSum_bad_prob_le {V : Finset (Fin n)} {p q M γ' : ℝ} {r : ℕ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hM0 : 0 ≤ M) (hγ' : 0 < γ')
    {D : PosDNF n} (hDV : ∀ A ∈ D, A.card ≤ r ∧ A ⊆ cliqueEdges V) (hs : IsSpread p M D)
    {T : Finset (Edge n)} (hTV : T ⊆ cliqueEdges V) (hTr : T.card ≤ r) (m : ℕ) :
    bernExpect V q (fun U' => bernProb (cliqueEdges V) p (fun G =>
      verts T ⊆ U' ∧ γ' ≤ extSum p (restrictPosDNF U' (G \ cliqueEdges U') D) T)) ≤
      (shrinkConst m r * (q * M + p * (1 + M)) / γ') ^ m := by
  set W := shrinkWitness p D T
  set K₀ : ℝ := shrinkConst m r * (q * M + p * (1 + M))
  have hK₀ : 0 ≤ K₀ := by
    simp only [K₀, shrinkConst]
    positivity
  have hmom0 := shrinkWitness_moment_le hp0 hq0 hq1 hM0 hDV hs T m le_rfl (verts T) ∅
    (subset_cliqueEdges_iff.mp hTV) (empty_subset _)
    (by
      have := (card_verts_le_two_mul T).trans (Nat.mul_le_mul_left 2 hTr)
      simpa using this)
    (by simp)
  have hqle : q ^ (verts T).card ≤ 1 := pow_le_one₀ hq0 hq1
  have hmark : bernExpect V q (fun U' => bernProb (cliqueEdges V) p (fun G =>
      verts T ⊆ U' ∧ γ' ≤ extSum p (restrictPosDNF U' (G \ cliqueEdges U') D) T)) ≤
      bernExpect V q (fun U' => bernExpect (cliqueEdges V) p (fun G =>
        (if verts T ⊆ U' ∧ (∅ : Finset (Edge n)) ⊆ G then (1 : ℝ) else 0) * (W U' G) ^ m)) /
        γ' ^ m := by
    rw [le_div_iff₀ (pow_pos hγ' m), mul_comm, ← bernExpect_mul_const]
    refine bernExpect_le_bernExpect hq0 hq1 fun U' _ => ?_
    rw [bernProb, ← bernExpect_mul_const]
    refine bernExpect_le_bernExpect hp0 hp1 fun G _ => ?_
    have hW0 : 0 ≤ W U' G :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
        split_ifs <;> [exact pow_nonneg hp0 _; norm_num]
    split_ifs with h1 h2
    · rw [mul_one, one_mul]
      exact pow_le_pow_left₀ hγ'.le
        (h1.2.trans (extSum_restrictPosDNF_le_shrinkWitness hp0 D T U' G)) m
    · exact absurd ⟨h1.1, empty_subset G⟩ h2
    · rw [mul_zero, one_mul]
      exact pow_nonneg hW0 m
    · rw [mul_zero, zero_mul]
  refine hmark.trans ?_
  rw [div_pow]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc _ ≤ q ^ (verts T).card * p ^ (∅ : Finset (Edge n)).card * K₀ ^ m := hmom0
    _ = q ^ (verts T).card * K₀ ^ m := by simp
    _ ≤ 1 * K₀ ^ m := mul_le_mul_of_nonneg_right hqle (pow_nonneg hK₀ m)
    _ = K₀ ^ m := one_mul _

/-! ### Canonical positive branching tree (`posBranch`) -/

/-- Output of the canonical positive branching expansion: accepted conjunctions, depth-truncated
leaves, and all intermediate nodes (for prefix `Small k` bounds). -/
structure PosBranchOut (n : ℕ) where
  /-- Accepted conjunctions implying all conjuncts. -/
  accept : PosDNF n
  /-- Depth-truncated leaves. -/
  trunc : PosDNF n
  /-- All intermediate edge sets visited by the tree. -/
  nodes : PosDNF n

/-- Recursive positive branching tree for `⋀_{D ∈ Ds} D` starting from `E` with remaining depth
`s`. -/
private def posBranchAux : ℕ → List (PosDNF n) → Finset (Edge n) → PosBranchOut n
  | 0, Ds, E =>
    if ∀ D ∈ Ds, ∃ A ∈ D, A ⊆ E then
      ⟨{E}, ∅, {E}⟩
    else
      ⟨∅, {E}, {E}⟩
  | s + 1, Ds, E =>
    match Ds.find? (fun D => !decide (∃ A ∈ D, A ⊆ E)) with
    | none => ⟨{E}, ∅, {E}⟩
    | some D =>
      let sub := fun A => posBranchAux s Ds (E ∪ A)
      ⟨D.biUnion (fun A => (sub A).accept),
       D.biUnion (fun A => (sub A).trunc),
       insert E (D.biUnion (fun A => (sub A).nodes))⟩

/-- Top-level positive branching expansion of `⋀_{D ∈ Ds} D` with depth bound `s`. -/
def posBranch (s : ℕ) (Ds : List (PosDNF n)) : PosBranchOut n :=
  posBranchAux s Ds ∅

private theorem posBranchAux_accept_subset_nodes (s : ℕ) (Ds : List (PosDNF n))
    (E : Finset (Edge n)) :
    (posBranchAux s Ds E).accept ⊆ (posBranchAux s Ds E).nodes := by
  induction s generalizing E with
  | zero =>
    unfold posBranchAux; split_ifs <;> simp
  | succ s ih =>
    unfold posBranchAux
    cases Ds.find? (fun D => !decide (∃ A ∈ D, A ⊆ E)) with
    | none => exact Subset.rfl
    | some D =>
      intro F hF
      obtain ⟨A, hA, hFA⟩ := mem_biUnion.mp hF
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨A, hA, ih (E ∪ A) hFA⟩)

private theorem posBranchAux_trunc_subset_nodes (s : ℕ) (Ds : List (PosDNF n))
    (E : Finset (Edge n)) :
    (posBranchAux s Ds E).trunc ⊆ (posBranchAux s Ds E).nodes := by
  induction s generalizing E with
  | zero =>
    unfold posBranchAux; split_ifs <;> simp
  | succ s ih =>
    unfold posBranchAux
    cases Ds.find? (fun D => !decide (∃ A ∈ D, A ⊆ E)) with
    | none => exact empty_subset _
    | some D =>
      intro F hF
      obtain ⟨A, hA, hFA⟩ := mem_biUnion.mp hF
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨A, hA, ih (E ∪ A) hFA⟩)

private theorem posBranchAux_sound_of_accept {s : ℕ} {Ds : List (PosDNF n)}
    {E G F : Finset (Edge n)}
    (hF : F ∈ (posBranchAux s Ds E).accept) (hFG : F ⊆ G) :
    ∀ D ∈ Ds, D.eval G := by
  induction s generalizing E with
  | zero =>
    unfold posBranchAux at hF
    split_ifs at hF with hall
    · obtain rfl := mem_singleton.mp hF
      intro D hD
      obtain ⟨A, hA, hAE⟩ := hall D hD
      exact ⟨A, hA, hAE.trans hFG⟩
    · simp at hF
  | succ s ih =>
    unfold posBranchAux at hF
    cases hf : Ds.find? (fun D => !decide (∃ A ∈ D, A ⊆ E)) with
    | none =>
      rw [hf] at hF
      obtain rfl := mem_singleton.mp hF
      intro D hD
      have hnone := List.find?_eq_none.mp hf D hD
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hnone
      obtain ⟨A, hA, hAE⟩ := hnone
      exact ⟨A, hA, hAE.trans hFG⟩
    | some D₀ =>
      rw [hf] at hF
      obtain ⟨A, _, hFA⟩ := mem_biUnion.mp hF
      exact ih hFA

private theorem posBranchAux_complete {s : ℕ} {Ds : List (PosDNF n)} {E G : Finset (Edge n)}
    (hEG : E ⊆ G) (hall : ∀ D ∈ Ds, D.eval G) :
    (posBranchAux s Ds E).accept.eval G ∨ (posBranchAux s Ds E).trunc.eval G := by
  induction s generalizing E with
  | zero =>
    unfold posBranchAux
    split_ifs with h
    · exact Or.inl ⟨E, mem_singleton_self E, hEG⟩
    · exact Or.inr ⟨E, mem_singleton_self E, hEG⟩
  | succ s ih =>
    unfold posBranchAux
    cases hf : Ds.find? (fun D => !decide (∃ A ∈ D, A ⊆ E)) with
    | none => exact Or.inl ⟨E, mem_singleton_self E, hEG⟩
    | some D₀ =>
      have hD₀ : D₀ ∈ Ds := List.mem_of_find?_eq_some hf
      obtain ⟨A, hA, hAG⟩ := hall D₀ hD₀
      rcases ih (union_subset hEG hAG) with ⟨F, hF, hFG⟩ | ⟨F, hF, hFG⟩
      · exact Or.inl ⟨F, mem_biUnion.mpr ⟨A, hA, hF⟩, hFG⟩
      · exact Or.inr ⟨F, mem_biUnion.mpr ⟨A, hA, hF⟩, hFG⟩

private theorem posBranchAux_nodes_props {s r : ℕ} {V : Finset (Edge n)} {Ds : List (PosDNF n)}
    (hDs : ∀ D ∈ Ds, ∀ A ∈ D, A.card ≤ r ∧ A ⊆ V) {E : Finset (Edge n)} (hEV : E ⊆ V) :
    ∀ F ∈ (posBranchAux s Ds E).nodes, E ⊆ F ∧ F.card ≤ E.card + s * r ∧ F ⊆ V := by
  induction s generalizing E with
  | zero =>
    intro F hF
    unfold posBranchAux at hF
    split_ifs at hF <;> obtain rfl := mem_singleton.mp hF <;> exact ⟨Subset.rfl, by simp, hEV⟩
  | succ s ih =>
    intro F hF
    unfold posBranchAux at hF
    cases hf : Ds.find? (fun D => !decide (∃ A ∈ D, A ⊆ E)) with
    | none =>
      rw [hf] at hF
      obtain rfl := mem_singleton.mp hF
      exact ⟨Subset.rfl, by omega, hEV⟩
    | some D₀ =>
      rw [hf] at hF
      rcases mem_insert.mp hF with rfl | hmem
      · exact ⟨Subset.rfl, by omega, hEV⟩
      · obtain ⟨A, hA, hFA⟩ := mem_biUnion.mp hmem
        have hAD := hDs D₀ (List.mem_of_find?_eq_some hf) A hA
        have ⟨h1, h2, h3⟩ := ih (union_subset hEV hAD.2) F hFA
        have hcu := card_union_le E A
        refine ⟨subset_union_left.trans h1, ?_, h3⟩
        have : (s + 1) * r = r + s * r := by ring
        omega

/-- Every accepted leaf of `posBranch s Ds` is a node of the branching tree. -/
theorem posBranch_accept_subset_nodes (s : ℕ) (Ds : List (PosDNF n)) :
    (posBranch s Ds).accept ⊆ (posBranch s Ds).nodes :=
  posBranchAux_accept_subset_nodes s Ds ∅

/-- Every truncated leaf of `posBranch s Ds` is a node of the branching tree. -/
theorem posBranch_trunc_subset_nodes (s : ℕ) (Ds : List (PosDNF n)) :
    (posBranch s Ds).trunc ⊆ (posBranch s Ds).nodes :=
  posBranchAux_trunc_subset_nodes s Ds ∅

/-- Soundness of `posBranch`: every accepted term implies every conjunct in `Ds`. -/
theorem posBranch_sound_of_accept {s : ℕ} {Ds : List (PosDNF n)} {G F : Finset (Edge n)}
    (hF : F ∈ (posBranch s Ds).accept) (hFG : F ⊆ G) :
    ∀ D ∈ Ds, D.eval G :=
  posBranchAux_sound_of_accept hF hFG

/-- Completeness of `posBranch`: if every conjunct in `Ds` holds on `G`, then either an accepted
term or a depth-truncated leaf holds on `G`. -/
theorem posBranch_complete {s : ℕ} {Ds : List (PosDNF n)} {G : Finset (Edge n)}
    (hall : ∀ D ∈ Ds, D.eval G) :
    (posBranch s Ds).accept.eval G ∨ (posBranch s Ds).trunc.eval G :=
  posBranchAux_complete (empty_subset G) hall

/-- Every node of `posBranch s Ds` has size at most `s * r` and lies in `V`. -/
theorem posBranch_nodes_props {s r : ℕ} {V : Finset (Edge n)} {Ds : List (PosDNF n)}
    (hDs : ∀ D ∈ Ds, ∀ A ∈ D, A.card ≤ r ∧ A ⊆ V) :
    ∀ F ∈ (posBranch s Ds).nodes, F.card ≤ s * r ∧ F ⊆ V := fun F hF => by
  have h := posBranchAux_nodes_props hDs (empty_subset V) F hF
  exact ⟨by simpa using h.2.1, h.2.2⟩

/-- When `Ds` is nonempty and every term of every conjunct is nonempty, every accepted leaf of
`posBranch s Ds` is nonempty. -/
theorem posBranch_accept_nonempty {s : ℕ} {Ds : List (PosDNF n)} (hDs_ne : Ds ≠ [])
    (hne : ∀ D ∈ Ds, ∀ A ∈ D, A.Nonempty) :
    ∀ F ∈ (posBranch s Ds).accept, F.Nonempty := by
  intro F hF
  cases Ds with
  | nil => exact absurd rfl hDs_ne
  | cons D₀ rest =>
    have hsat := posBranchAux_sound_of_accept hF Subset.rfl D₀ (by simp)
    obtain ⟨A, hA, hAF⟩ := hsat
    exact (hne D₀ (by simp) A hA).mono hAF

/-- Generic branching weight-sum bound over a `biUnion` of child sets extending `E ∪ A`. -/
private theorem sum_sdiff_biUnion_le {p γ C M : ℝ} (hp0 : 0 ≤ p) (hM0 : 0 ≤ M)
    {E : Finset (Edge n)} {D : PosDNF n} (hDs : IsSpread p γ D) (hnot : ∀ A ∈ D, ¬A ⊆ E)
    (hC : (2 : ℝ) ^ E.card * γ ≤ C) {child : Finset (Edge n) → PosDNF n}
    (hsub : ∀ A ∈ D, ∀ F ∈ child A, E ∪ A ⊆ F)
    (hbound : ∀ A ∈ D, ∑ F ∈ child A, p ^ (F \ (E ∪ A)).card ≤ M) :
    ∑ F ∈ D.biUnion child, p ^ (F \ E).card ≤ C * M := by
  refine (sum_biUnion_le_sum fun _ => pow_nonneg hp0 _).trans ?_
  calc ∑ A ∈ D, ∑ F ∈ child A, p ^ (F \ E).card
      ≤ ∑ A ∈ D, p ^ (A \ E).card * M := by
          refine sum_le_sum fun A hA => ?_
          have hcongr : ∀ F ∈ child A,
              p ^ (F \ E).card = p ^ (A \ E).card * p ^ (F \ (E ∪ A)).card := by
            intro F hF
            have hEF : E ∪ A ⊆ F := hsub A hA F hF
            have hsplit : F \ E = (A \ E) ∪ (F \ (E ∪ A)) := by
              ext x; simp only [mem_sdiff, mem_union]
              have := fun (h : x ∈ A) => hEF (mem_union_right E h); tauto
            have hd : Disjoint (A \ E) (F \ (E ∪ A)) := by
              rw [disjoint_left]; intro x hx1 hx2
              simp only [mem_sdiff, mem_union] at hx1 hx2
              exact hx2.2 (Or.inr hx1.1)
            rw [hsplit, card_union_of_disjoint hd, pow_add]
          rw [sum_congr rfl hcongr, ← mul_sum]
          exact mul_le_mul_of_nonneg_left (hbound A hA) (pow_nonneg hp0 _)
    _ = (∑ A ∈ D, p ^ (A \ E).card) * M := by rw [← sum_mul]
    _ ≤ C * M := by
          refine mul_le_mul_of_nonneg_right ?_ hM0
          have hfD : D.filter (fun A => ¬A ⊆ E) = D := filter_eq_self.mpr hnot
          have h1 := sum_sdiff_not_subset_le hp0 hDs E
          rw [hfD] at h1
          exact h1.trans hC

/-- Generic branching node-weight bound including the root `E`. -/
private theorem sum_sdiff_insert_biUnion_le {p γ C : ℝ} {s : ℕ} (hp0 : 0 ≤ p) (hC0 : 0 ≤ C)
    {E : Finset (Edge n)} {D : PosDNF n} (hDs : IsSpread p γ D) (hnot : ∀ A ∈ D, ¬A ⊆ E)
    (hC : (2 : ℝ) ^ E.card * γ ≤ C) {child : Finset (Edge n) → PosDNF n}
    (hsub : ∀ A ∈ D, ∀ F ∈ child A, E ∪ A ⊆ F)
    (hbound : ∀ A ∈ D, ∑ F ∈ child A, p ^ (F \ (E ∪ A)).card ≤ (1 + C) ^ s) :
    ∑ F ∈ insert E (D.biUnion child), p ^ (F \ E).card ≤ (1 + C) ^ (s + 1) := by
  have hins : ∑ F ∈ insert E (D.biUnion child), p ^ (F \ E).card ≤
      1 + ∑ F ∈ D.biUnion child, p ^ (F \ E).card := by
    calc _ ≤ p ^ (E \ E).card + ∑ F ∈ D.biUnion child, p ^ (F \ E).card :=
            sum_insert_le_add E _ (pow_nonneg hp0 _)
      _ = _ := by simp only [Finset.sdiff_self, card_empty, pow_zero]
  have hsum := sum_sdiff_biUnion_le hp0 (by positivity) hDs hnot hC hsub hbound
  have h1le : (1 : ℝ) ≤ (1 + C) ^ s := one_le_pow₀ (by linarith)
  rw [pow_succ']
  linarith

/-- Generic `extSum` branching step shared by `posBranch_isSpread`, `diffExpandAux_extSum_le`,
and `diffExpand_isSpread`. -/
private theorem sum_extSum_branch_le {p γ K M : ℝ} (hp0 : 0 ≤ p) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hK0 : 0 ≤ K) {E S : Finset (Edge n)} {D : PosDNF n} (hDs : IsSpread p γ D)
    {child : Finset (Edge n) → PosDNF n}
    (hchild : ∀ A ∈ D,
      extSum p (child A) S ≤ (if E ∪ A ⊆ S then γ else 1) * K * p ^ ((E ∪ A) \ S).card)
    (hM_sub : E ⊆ S → 2 * (2 : ℝ) ^ S.card ≤ M)
    (hM_nsub : ¬E ⊆ S → (2 : ℝ) ^ (E ∪ S).card * 2 ≤ M) :
    ∑ A ∈ D, extSum p (child A) S ≤ (if E ⊆ S then γ else 1) * M * K * p ^ (E \ S).card := by
  by_cases hES : E ⊆ S
  · simp only [hES, ↓reduceIte, sdiff_eq_empty_iff_subset.mpr hES, card_empty, pow_zero, mul_one]
    rw [← sum_filter_add_sum_filter_not D (· ⊆ S)]
    have h1 : ∑ A ∈ D.filter (· ⊆ S), extSum p (child A) S ≤ (2 : ℝ) ^ S.card * (γ * K) := by
      calc _ ≤ ∑ _A ∈ D.filter (· ⊆ S), γ * K := by
              refine sum_le_sum fun A hA => ?_
              simp only [mem_filter] at hA
              have hEAS : E ∪ A ⊆ S := union_subset hES hA.2
              refine (hchild A hA.1).trans_eq ?_
              simp only [hEAS, ↓reduceIte, sdiff_eq_empty_iff_subset.mpr hEAS, card_empty,
                pow_zero, mul_one]
        _ ≤ (2 : ℝ) ^ S.card * (γ * K) := by
              rw [sum_const, nsmul_eq_mul]
              refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hγ0 hK0)
              exact_mod_cast (card_le_card fun A hA =>
                mem_powerset.mpr (mem_filter.mp hA).2).trans_eq (card_powerset S)
    have h2 : ∑ A ∈ D.filter (fun A => ¬A ⊆ S), extSum p (child A) S ≤
        (2 : ℝ) ^ S.card * γ * K := by
      calc _ ≤ ∑ A ∈ D.filter (fun A => ¬A ⊆ S), K * p ^ (A \ S).card := by
              refine sum_le_sum fun A hA => ?_
              simp only [mem_filter] at hA
              have hEAS : ¬(E ∪ A ⊆ S) := fun h => hA.2 (subset_union_right.trans h)
              refine (hchild A hA.1).trans_eq ?_
              simp only [hEAS, ↓reduceIte, one_mul, union_sdiff_distrib,
                sdiff_eq_empty_iff_subset.mpr hES, empty_union]
        _ = K * ∑ A ∈ D.filter (fun A => ¬A ⊆ S), p ^ (A \ S).card := by rw [← mul_sum]
        _ ≤ K * ((2 : ℝ) ^ S.card * γ) :=
              mul_le_mul_of_nonneg_left (sum_sdiff_not_subset_le hp0 hDs S) hK0
        _ = (2 : ℝ) ^ S.card * γ * K := by ring
    have h2S := hM_sub hES
    calc _ ≤ (2 : ℝ) ^ S.card * (γ * K) + (2 : ℝ) ^ S.card * γ * K := add_le_add h1 h2
      _ = γ * (2 * (2 : ℝ) ^ S.card) * K := by ring
      _ ≤ γ * M * K := by gcongr
  · simp only [hES, ↓reduceIte, one_mul]
    calc _ ≤ ∑ A ∈ D, K * (p ^ (E \ S).card * p ^ (A \ (E ∪ S)).card) := by
            refine sum_le_sum fun A hA => ?_
            have hEAS : ¬(E ∪ A ⊆ S) := fun h => hES (subset_union_left.trans h)
            refine (hchild A hA).trans_eq ?_
            simp only [hEAS, ↓reduceIte, one_mul]
            have hcard : ((E ∪ A) \ S).card = (E \ S).card + (A \ (E ∪ S)).card := by
              have hsp : (E ∪ A) \ S = (E \ S) ∪ (A \ (E ∪ S)) := by
                ext x
                simp only [mem_sdiff, mem_union]
                tauto
              have hd : Disjoint (E \ S) (A \ (E ∪ S)) := by
                rw [disjoint_left]
                intro x hx1 hx2
                simp only [mem_sdiff, mem_union] at hx1 hx2
                exact hx2.2 (Or.inl hx1.1)
              rw [hsp, card_union_of_disjoint hd]
            rw [hcard, pow_add p]
      _ = K * p ^ (E \ S).card * ∑ A ∈ D, p ^ (A \ (E ∪ S)).card := by
            rw [mul_sum]
            exact sum_congr rfl fun _ _ => by ring
      _ ≤ K * p ^ (E \ S).card * ((2 : ℝ) ^ (E ∪ S).card * (1 + γ)) :=
            mul_le_mul_of_nonneg_left (sum_sdiff_all_le hp0 hDs (E ∪ S))
              (mul_nonneg hK0 (pow_nonneg hp0 _))
      _ ≤ K * p ^ (E \ S).card * M := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hK0 (pow_nonneg hp0 _))
            have h12 : (2 : ℝ) ^ (E ∪ S).card * (1 + γ) ≤ (2 : ℝ) ^ (E ∪ S).card * 2 := by
              gcongr
              linarith
            exact h12.trans (hM_nsub hES)
      _ = M * K * p ^ (E \ S).card := by ring

/-- Generic top-level `weightSum` bound over a `biUnion` of sets extending each `B ∈ D₀`. -/
private theorem weightSum_biUnion_le {p M : ℝ} (hp0 : 0 ≤ p) {D₀ : PosDNF n}
    {child : Finset (Edge n) → PosDNF n}
    (hsub : ∀ B ∈ D₀, ∀ x ∈ child B, B ⊆ x)
    (hbound : ∀ B ∈ D₀, ∑ x ∈ child B, p ^ (x \ B).card ≤ M) :
    weightSum p (D₀.biUnion child) ≤ weightSum p D₀ * M := by
  rw [weightSum, weightSum]
  refine (sum_biUnion_le_sum fun _ => pow_nonneg hp0 _).trans ?_
  calc ∑ B ∈ D₀, ∑ x ∈ child B, p ^ x.card
      ≤ ∑ B ∈ D₀, p ^ B.card * M := by
          refine sum_le_sum fun B hB => ?_
          have hcongr : ∀ x ∈ child B, p ^ x.card = p ^ B.card * p ^ (x \ B).card := fun x hx => by
            rw [← pow_add, add_comm, card_sdiff_add_card_eq_card (hsub B hB x hx)]
          rw [sum_congr rfl hcongr, ← mul_sum]
          exact mul_le_mul_of_nonneg_left (hbound B hB) (pow_nonneg hp0 _)
    _ = _ := by rw [← sum_mul]

private theorem posBranchAux_trunc_weight_le {s r : ℕ} {p γ : ℝ} (hp0 : 0 ≤ p) (hγ0 : 0 ≤ γ)
    {Ds : List (PosDNF n)}
    (hDs : ∀ D ∈ Ds, IsSpread p γ D ∧ ∀ A ∈ D, A.card ≤ r) (E : Finset (Edge n)) :
    ∑ F ∈ (posBranchAux s Ds E).trunc, p ^ (F \ E).card ≤
      ((2 : ℝ) ^ (E.card + s * r) * γ) ^ s := by
  induction s generalizing E with
  | zero =>
    unfold posBranchAux
    split_ifs <;> simp
  | succ s ih =>
    unfold posBranchAux
    cases hf : Ds.find? (fun D => !decide (∃ A ∈ D, A ⊆ E)) with
    | none =>
      simp only [sum_empty]; positivity
    | some D₀ =>
      have hD₀ : D₀ ∈ Ds := List.mem_of_find?_eq_some hf
      have hnot : ∀ A ∈ D₀, ¬A ⊆ E := by
        have hspec := List.find?_some hf
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_exists, not_and] at hspec
        exact hspec
      set C := (2 : ℝ) ^ (E.card + (s + 1) * r) * γ
      rw [pow_succ']
      refine sum_sdiff_biUnion_le hp0 (by positivity) (hDs D₀ hD₀).1 hnot
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hγ0)
        (fun A _ F hF => (posBranchAux_nodes_props (V := univ)
          (fun D hD B hB => ⟨(hDs D hD).2 B hB, subset_univ _⟩) (subset_univ _) F
          (posBranchAux_trunc_subset_nodes s Ds (E ∪ A) hF)).1)
        fun A hA => (ih (E ∪ A)).trans ?_
      refine pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ?_) hγ0) s
      have := card_union_le E A
      have := (hDs D₀ hD₀).2 A hA
      have : (s + 1) * r = r + s * r := by ring
      omega

/-- Total weight of depth-truncated leaves of `posBranch s Ds` is at most
`(2 ^ (s * r) * γ) ^ s`. -/
theorem posBranch_trunc_weight_le {s r : ℕ} {p γ : ℝ} (hp0 : 0 ≤ p) (hγ0 : 0 ≤ γ)
    {Ds : List (PosDNF n)}
    (hDs : ∀ D ∈ Ds, IsSpread p γ D ∧ ∀ A ∈ D, A.card ≤ r) :
    weightSum p (posBranch s Ds).trunc ≤ ((2 : ℝ) ^ (s * r) * γ) ^ s := by
  simpa [posBranch, weightSum] using posBranchAux_trunc_weight_le (s := s) hp0 hγ0 hDs ∅

private theorem posBranchAux_nodes_weight_le {s r : ℕ} {p γ : ℝ} (hp0 : 0 ≤ p) (hγ0 : 0 ≤ γ)
    {Ds : List (PosDNF n)}
    (hDs : ∀ D ∈ Ds, IsSpread p γ D ∧ ∀ A ∈ D, A.card ≤ r) (E : Finset (Edge n)) :
    ∑ F ∈ (posBranchAux s Ds E).nodes, p ^ (F \ E).card ≤
      (1 + (2 : ℝ) ^ (E.card + s * r) * γ) ^ s := by
  induction s generalizing E with
  | zero =>
    unfold posBranchAux
    split_ifs <;> simp
  | succ s ih =>
    unfold posBranchAux
    cases hf : Ds.find? (fun D => !decide (∃ A ∈ D, A ⊆ E)) with
    | none =>
      simp only [sum_singleton, Finset.sdiff_self, card_empty, pow_zero]
      have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (E.card + (s + 1) * r) * γ := by positivity
      exact one_le_pow₀ (by linarith)
    | some D₀ =>
      have hD₀ : D₀ ∈ Ds := List.mem_of_find?_eq_some hf
      have hnot : ∀ A ∈ D₀, ¬A ⊆ E := by
        have hspec := List.find?_some hf
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_exists, not_and] at hspec
        exact hspec
      refine sum_sdiff_insert_biUnion_le hp0 (by positivity) (hDs D₀ hD₀).1 hnot
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hγ0)
        (fun A _ F hF => (posBranchAux_nodes_props (V := univ)
          (fun D hD B hB => ⟨(hDs D hD).2 B hB, subset_univ _⟩) (subset_univ _) F hF).1)
        fun A hA => (ih (E ∪ A)).trans ?_
      refine pow_le_pow_left₀ (add_nonneg zero_le_one (by positivity))
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) ?_) hγ0)) s
      have := card_union_le E A
      have := (hDs D₀ hD₀).2 A hA
      have : (s + 1) * r = r + s * r := by ring
      omega

/-- Total weight of all intermediate nodes of `posBranch s Ds` is at most
`(1 + 2 ^ (s * r) * γ) ^ s`. -/
theorem posBranch_nodes_weight_le {s r : ℕ} {p γ : ℝ} (hp0 : 0 ≤ p) (hγ0 : 0 ≤ γ)
    {Ds : List (PosDNF n)}
    (hDs : ∀ D ∈ Ds, IsSpread p γ D ∧ ∀ A ∈ D, A.card ≤ r) :
    weightSum p (posBranch s Ds).nodes ≤ (1 + (2 : ℝ) ^ (s * r) * γ) ^ s := by
  simpa [posBranch, weightSum] using posBranchAux_nodes_weight_le (s := s) hp0 hγ0 hDs ∅

/-- Spreadness of `posBranch s Ds`: if every `D ∈ Ds` is `(p, γ)`-spread with width `≤ r` and
`γ ≤ 1`, then `(posBranch s Ds).accept` is `(p, γ * (2 ^ (2 * s * r + 1)) ^ s)`-spread. -/
theorem posBranch_isSpread {s r : ℕ} {p γ : ℝ} (hp0 : 0 ≤ p) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {Ds : List (PosDNF n)}
    (hDs : ∀ D ∈ Ds, IsSpread p γ D ∧ ∀ A ∈ D, A.card ≤ r) :
    IsSpread p (γ * ((2 : ℝ) ^ (2 * s * r + 1)) ^ s) (posBranch s Ds).accept := by
  have haux : ∀ j : ℕ, ∀ E S : Finset (Edge n),
      extSum p (posBranchAux j Ds E).accept S ≤
        (if E ⊆ S then γ else 1) * ((2 : ℝ) ^ (E.card + j * r + S.card + 1)) ^ j *
          p ^ (E \ S).card := by
    intro j
    induction j with
    | zero =>
      intro E S
      unfold posBranchAux extSum
      split_ifs with h1 h2
      · simp only [filter_singleton, not_ssubset_of_subset h2, ↓reduceIte, sum_empty]; positivity
      · by_cases hSE : S ⊂ E
        · simp [filter_singleton, hSE]
        · simp only [filter_singleton, hSE, ↓reduceIte, sum_empty]; positivity
      · simp only [filter_empty, sum_empty, zero_mul, add_zero, pow_zero, mul_one]; positivity
      · simp only [filter_empty, sum_empty, zero_mul, add_zero, pow_zero, mul_one, one_mul]
        positivity
    | succ j ih =>
      intro E S
      unfold posBranchAux
      set B := (2 : ℝ) ^ (E.card + (j + 1) * r + S.card + 1)
      cases hf : Ds.find? (fun D => !decide (∃ A ∈ D, A ⊆ E)) with
      | none =>
        unfold extSum
        split_ifs with hES
        · simp only [filter_singleton, not_ssubset_of_subset hES, ↓reduceIte, sum_empty]; positivity
        · by_cases hSE : S ⊂ E
          · simp only [filter_singleton, hSE, ↓reduceIte, sum_singleton, one_mul]
            have hB1 : (1 : ℝ) ≤ B ^ (j + 1) := one_le_pow₀ (one_le_pow₀ (by norm_num))
            calc p ^ (E \ S).card = 1 * p ^ (E \ S).card := (one_mul _).symm
              _ ≤ B ^ (j + 1) * p ^ (E \ S).card :=
                  mul_le_mul_of_nonneg_right hB1 (pow_nonneg hp0 _)
          · simp only [filter_singleton, hSE, ↓reduceIte, sum_empty]; positivity
      | some D₀ =>
        have hD₀ : D₀ ∈ Ds := List.mem_of_find?_eq_some hf
        refine (extSum_biUnion_le hp0 D₀ _ S).trans ?_
        have hbr := sum_extSum_branch_le (E := E) (S := S) (K := B ^ j) (M := B)
          hp0 hγ0 hγ1 (by positivity) (hDs D₀ hD₀).1
          (fun A hA => (ih (E ∪ A) S).trans (by
            have hBmono : ((2 : ℝ) ^ ((E ∪ A).card + j * r + S.card + 1)) ^ j ≤ B ^ j := by
              refine pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num) ?_) j
              have := card_union_le E A
              have := (hDs D₀ hD₀).2 A hA
              have : (j + 1) * r = r + j * r := by ring
              omega
            have hif : 0 ≤ (if E ∪ A ⊆ S then γ else 1) := by split_ifs <;> linarith
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hBmono hif) (pow_nonneg hp0 _)))
          (fun _ => by rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by omega))
          (fun _ => by
            rw [← pow_succ]
            exact pow_le_pow_right₀ (by norm_num) (by have := card_union_le E S; omega))
        refine hbr.trans_eq ?_
        rw [pow_succ', mul_assoc (if E ⊆ S then γ else 1)]
  intro S
  by_cases hS : s * r ≤ S.card
  · rw [extSum_eq_zero_of_width (r := s * r) (fun F hF => by
      simpa using (posBranchAux_nodes_props (V := univ)
        (fun D hD A hA => ⟨(hDs D hD).2 A hA, subset_univ _⟩) (subset_univ _) F
        (posBranchAux_accept_subset_nodes s Ds ∅ hF)).2.1) hS]
    positivity
  · refine (haux s ∅ S).trans ?_
    simp only [empty_subset, ↓reduceIte, card_empty, zero_add, empty_sdiff, pow_zero, mul_one]
    have hmul2 : 2 * s * r = s * r + s * r := by ring
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega)) s) hγ0

/-- Prefix `Small k` witness lemma for `posBranchAux` shifted by an ambient `Small k` set `A'`: if
every `D ∈ Ds` satisfies `SmallOn` (or holds on singletons when `k = 3, 4`), then any node
`F ∈ nodes` with `A' ∪ F ⊆ G ∪ E_X` and `¬Small k ((A' ∪ F) ∩ E_X)` yields a node `F' ∈ nodes` with
`A' ∪ F' ⊆ G ∪ E_X` and `potential k ((A' ∪ F') ∩ E_X) ≥ (k + 1) / 4`. -/
private theorem posBranchAux_exists_high_potential {k s : ℕ} (hk : 3 ≤ k)
    {Ds : List (PosDNF n)} {A' E G E_X : Finset (Edge n)}
    (hAE : Small k ((A' ∪ E) ∩ E_X))
    (hDs : ∀ D ∈ Ds, ∀ A ∈ D, A ⊆ G ∪ E_X →
      Small k (A ∩ E_X) ∨ ∃ e : Edge n, A = {e})
    {F : Finset (Edge n)} (hF : F ∈ (posBranchAux s Ds E).nodes)
    (hFG : A' ∪ F ⊆ G ∪ E_X) (hnot : ¬Small k ((A' ∪ F) ∩ E_X)) :
    ∃ F' ∈ (posBranchAux s Ds E).nodes, A' ∪ F' ⊆ G ∪ E_X ∧
      ((k : ℝ) + 1) / 4 ≤ potential k ((A' ∪ F') ∩ E_X) := by
  induction s generalizing E with
  | zero =>
    unfold posBranchAux at hF
    split_ifs at hF <;> obtain rfl := mem_singleton.mp hF <;> exact absurd hAE hnot
  | succ s ih =>
    unfold posBranchAux at hF
    cases hf : Ds.find? (fun D => !decide (∃ A ∈ D, A ⊆ E)) with
    | none =>
      rw [hf] at hF
      obtain rfl := mem_singleton.mp hF
      exact absurd hAE hnot
    | some D₀ =>
      rw [hf] at hF
      rcases mem_insert.mp hF with rfl | hmem
      · exact absurd hAE hnot
      · obtain ⟨A, hA, hFA⟩ := mem_biUnion.mp hmem
        have hEA_sub : E ∪ A ⊆ F :=
          (posBranchAux_nodes_props (V := univ) (r := edgeCount n)
            (fun _ _ B _ => ⟨card_le_univ B, subset_univ _⟩) (subset_univ _) F hFA).1
        have hAEA_sub : A' ∪ (E ∪ A) ⊆ G ∪ E_X :=
          (union_subset_union Subset.rfl hEA_sub).trans hFG
        have hA_sub : A ⊆ G ∪ E_X := (subset_union_right.trans subset_union_right).trans hAEA_sub
        by_cases hEA_sm : Small k ((A' ∪ (E ∪ A)) ∩ E_X)
        · obtain ⟨F', hF', hF'G, hpot⟩ := ih hEA_sm hFA
          refine ⟨F', ?_, hF'G, hpot⟩
          unfold posBranchAux
          rw [hf]
          exact mem_insert_of_mem (mem_biUnion.mpr ⟨A, hA, hF'⟩)
        · have hEA_mem : E ∪ A ∈ (posBranchAux (s + 1) Ds E).nodes := by
            unfold posBranchAux
            rw [hf]
            refine mem_insert_of_mem (mem_biUnion.mpr ⟨A, hA, ?_⟩)
            cases s with
            | zero =>
              dsimp only [posBranchAux]
              split_ifs <;> simp
            | succ s' =>
              dsimp only [posBranchAux]
              cases hf' : Ds.find? _ <;> simp
          refine ⟨E ∪ A, hEA_mem, hAEA_sub, ?_⟩
          rw [← union_assoc] at hEA_sm ⊢
          exact potential_ge_of_small_union_or_singleton hk hAE
            (hDs D₀ (List.mem_of_find?_eq_some hf) A hA hA_sub) hEA_sm

/-- Shifted prefix `Small k` witness lemma for `posBranch`: if `A'` is `Small k` on `E_X` and every
`D ∈ Ds` satisfies `SmallOn` (or holds on singletons when `k = 3, 4`), then any node
`F ∈ (posBranch s Ds).nodes` with `A' ∪ F ⊆ G ∪ E_X` and `¬Small k ((A' ∪ F) ∩ E_X)` yields a node
`F' ∈ (posBranch s Ds).nodes` with `A' ∪ F' ⊆ G ∪ E_X` and
`potential k ((A' ∪ F') ∩ E_X) ≥ (k + 1) / 4`. -/
theorem posBranch_shifted_exists_high_potential {k s : ℕ} (hk : 3 ≤ k)
    {Ds : List (PosDNF n)} {A' G E_X : Finset (Edge n)}
    (hA' : Small k (A' ∩ E_X))
    (hDs : ∀ D ∈ Ds, ∀ A ∈ D, A ⊆ G ∪ E_X →
      Small k (A ∩ E_X) ∨ ∃ e : Edge n, A = {e})
    {F : Finset (Edge n)} (hF : F ∈ (posBranch s Ds).nodes)
    (hFG : A' ∪ F ⊆ G ∪ E_X) (hnot : ¬Small k ((A' ∪ F) ∩ E_X)) :
    ∃ F' ∈ (posBranch s Ds).nodes, A' ∪ F' ⊆ G ∪ E_X ∧
      ((k : ℝ) + 1) / 4 ≤ potential k ((A' ∪ F') ∩ E_X) :=
  posBranchAux_exists_high_potential hk (by simpa using hA') hDs hF hFG hnot

/-- Prefix `Small k` witness lemma for `posBranch`: if every `D ∈ Ds` satisfies `SmallOn` (or
holds on singletons when `k = 3, 4`), then any node `F ∈ (posBranch s Ds).nodes` with
`F ⊆ G ∪ E_X` and `¬Small k (F ∩ E_X)` yields a node `F' ∈ (posBranch s Ds).nodes` with
`F' ⊆ G ∪ E_X` and `potential k (F' ∩ E_X) ≥ (k + 1) / 4`. -/
theorem posBranch_exists_high_potential {k s : ℕ} (hk : 3 ≤ k)
    {Ds : List (PosDNF n)} {G E_X : Finset (Edge n)}
    (hDs : ∀ D ∈ Ds, ∀ A ∈ D, A ⊆ G ∪ E_X →
      Small k (A ∩ E_X) ∨ ∃ e : Edge n, A = {e})
    {F : Finset (Edge n)} (hF : F ∈ (posBranch s Ds).nodes)
    (hFG : F ⊆ G ∪ E_X) (hnot : ¬Small k (F ∩ E_X)) :
    ∃ F' ∈ (posBranch s Ds).nodes, F' ⊆ G ∪ E_X ∧
      ((k : ℝ) + 1) / 4 ≤ potential k (F' ∩ E_X) := by
  simpa using posBranch_shifted_exists_high_potential hk (A' := ∅)
    (by simpa using small_empty (by omega)) hDs hF (by simpa using hFG) (by simpa using hnot)

/-! ### Difference expansion (`diffExpand`) for `D₀ ∧ ¬F.eval` -/

/-- Recursive expansion of `¬F.eval` starting from conditioned edge set `E` with depth `s`.
Returns accepted edge sets `accept` (each guarded by `reduceDNF E' F.dom`),
depth-truncated leaves `trunc`, and all intermediate nodes `nodes`. -/
private noncomputable def diffExpandAux : ℕ → PairDNF n → Finset (Edge n) → PosBranchOut n
  | 0, F, E =>
    if ∀ A ∈ F.dom, A ⊆ E → (F.neg A).eval E then
      ⟨{E}, {E}, {E}⟩
    else
      ⟨∅, {E}, {E}⟩
  | s + 1, F, E =>
    match F.dom.toList.find? (fun A => decide (A ⊆ E ∧ ¬(F.neg A).eval E)) with
    | some A =>
      let D := F.neg A
      let sub := fun C => diffExpandAux s F (E ∪ C)
      ⟨D.biUnion (fun C => (sub C).accept),
       D.biUnion (fun C => (sub C).trunc),
       insert E (D.biUnion (fun C => (sub C).nodes))⟩
    | none =>
      let D := F.dom.filter (fun A => ¬A ⊆ E)
      let sub := fun A => diffExpandAux s F (E ∪ A)
      ⟨insert E (D.biUnion (fun A => (sub A).accept)),
       D.biUnion (fun A => (sub A).trunc),
       insert E (D.biUnion (fun A => (sub A).nodes))⟩

/-- Top-level expansion of `D₀ ∧ ¬F.eval` starting from `E₀` (typically `E₀ = ∅`). -/
noncomputable def diffExpand (s : ℕ) (D₀ : PosDNF n) (F : PairDNF n) (E₀ : Finset (Edge n) := ∅) :
    PosBranchOut n :=
  ⟨D₀.biUnion (fun B => (diffExpandAux s F (E₀ ∪ B)).accept),
   D₀.biUnion (fun B => (diffExpandAux s F (E₀ ∪ B)).trunc),
   D₀.biUnion (fun B => (diffExpandAux s F (E₀ ∪ B)).nodes)⟩

/-- Convert the accepted sets of `diffExpand` into a `PairDNF` whose negative guards are
`reduceDNF E' F.dom` (so every negative term is nonempty and disjoint from `E'`). -/
@[expose] noncomputable def diffExpandToPairDNF (s : ℕ) (D₀ : PosDNF n) (F : PairDNF n)
    (E₀ : Finset (Edge n) := ∅) : PairDNF n :=
  ⟨(diffExpand s D₀ F E₀).accept, fun E' => reduceDNF E' F.dom⟩

private theorem diffExpandAux_accept_subset_nodes (s : ℕ) (F : PairDNF n) (E : Finset (Edge n)) :
    (diffExpandAux s F E).accept ⊆ (diffExpandAux s F E).nodes := by
  induction s generalizing E with
  | zero => unfold diffExpandAux; split_ifs <;> simp
  | succ s ih =>
    unfold diffExpandAux
    cases F.dom.toList.find? _ with
    | some A =>
      intro x hx
      obtain ⟨C, hC, hxC⟩ := mem_biUnion.mp hx
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨C, hC, ih (E ∪ C) hxC⟩)
    | none =>
      intro x hx
      rcases mem_insert.mp hx with rfl | h
      · exact mem_insert_self _ _
      · obtain ⟨A, hA, hxA⟩ := mem_biUnion.mp h
        exact mem_insert_of_mem (mem_biUnion.mpr ⟨A, hA, ih (E ∪ A) hxA⟩)

private theorem diffExpandAux_trunc_subset_nodes (s : ℕ) (F : PairDNF n) (E : Finset (Edge n)) :
    (diffExpandAux s F E).trunc ⊆ (diffExpandAux s F E).nodes := by
  induction s generalizing E with
  | zero => unfold diffExpandAux; split_ifs <;> simp
  | succ s ih =>
    unfold diffExpandAux
    cases F.dom.toList.find? _ with
    | some A =>
      intro x hx
      obtain ⟨C, hC, hxC⟩ := mem_biUnion.mp hx
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨C, hC, ih (E ∪ C) hxC⟩)
    | none =>
      intro x hx
      obtain ⟨A, hA, hxA⟩ := mem_biUnion.mp hx
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨A, hA, ih (E ∪ A) hxA⟩)

private theorem diffExpandAux_nodes_props {s r : ℕ} {V : Finset (Edge n)} {F : PairDNF n}
    (hF : (∀ A ∈ F.dom, A.card ≤ r ∧ A ⊆ V) ∧
      ∀ A ∈ F.dom, ∀ C ∈ F.neg A, C.card ≤ r ∧ C ⊆ V)
    {E : Finset (Edge n)} (hEV : E ⊆ V) :
    ∀ x ∈ (diffExpandAux s F E).nodes, E ⊆ x ∧ x.card ≤ E.card + s * r ∧ x ⊆ V := by
  induction s generalizing E with
  | zero =>
    intro x hx
    unfold diffExpandAux at hx
    split_ifs at hx <;> obtain rfl := mem_singleton.mp hx <;> exact ⟨Subset.rfl, by simp, hEV⟩
  | succ s ih =>
    intro x hx
    unfold diffExpandAux at hx
    cases hf : F.dom.toList.find? (fun A => decide (A ⊆ E ∧ ¬(F.neg A).eval E)) with
    | some A =>
      rw [hf] at hx
      rcases mem_insert.mp hx with rfl | hmem
      · exact ⟨Subset.rfl, by omega, hEV⟩
      · obtain ⟨C, hC, hxC⟩ := mem_biUnion.mp hmem
        have hA : A ∈ F.dom := mem_toList.mp (List.mem_of_find?_eq_some hf)
        have hCV := hF.2 A hA C hC
        have ⟨h1, h2, h3⟩ := ih (union_subset hEV hCV.2) x hxC
        have := card_union_le E C
        have : (s + 1) * r = r + s * r := by ring
        exact ⟨subset_union_left.trans h1, by omega, h3⟩
    | none =>
      rw [hf] at hx
      rcases mem_insert.mp hx with rfl | hmem
      · exact ⟨Subset.rfl, by omega, hEV⟩
      · obtain ⟨A, hA, hxA⟩ := mem_biUnion.mp hmem
        have hAV := hF.1 A (mem_filter.mp hA).1
        have ⟨h1, h2, h3⟩ := ih (union_subset hEV hAV.2) x hxA
        have := card_union_le E A
        have : (s + 1) * r = r + s * r := by ring
        exact ⟨subset_union_left.trans h1, by omega, h3⟩

private theorem diffExpandAux_sound_of_accept {s : ℕ} {F : PairDNF n} {E G x : Finset (Edge n)}
    (hx : x ∈ (diffExpandAux s F E).accept) (hxG : x ⊆ G)
    (hno : ¬(reduceDNF x F.dom).eval G) : ¬F.eval G := by
  induction s generalizing E with
  | zero =>
    unfold diffExpandAux at hx
    split_ifs at hx with h
    · obtain rfl := mem_singleton.mp hx
      rintro ⟨A, hA, hAG, hneg⟩
      by_cases hAx : A ⊆ x
      · exact hneg (PosDNF.eval_mono hxG (h A hA hAx))
      · exact hno ⟨A \ x, mem_image.mpr ⟨A, mem_filter.mpr ⟨hA, hAx⟩, rfl⟩,
          sdiff_subset.trans hAG⟩
    · simp at hx
  | succ s ih =>
    unfold diffExpandAux at hx
    cases hf : F.dom.toList.find? (fun A => decide (A ⊆ E ∧ ¬(F.neg A).eval E)) with
    | some A =>
      rw [hf] at hx
      obtain ⟨C, _, hxC⟩ := mem_biUnion.mp hx
      exact ih hxC
    | none =>
      rw [hf] at hx
      rcases mem_insert.mp hx with rfl | hmem
      · rintro ⟨A, hA, hAG, hneg⟩
        by_cases hAx : A ⊆ x
        · have hnone := List.find?_eq_none.mp hf A (mem_toList.mpr hA)
          simp only [decide_eq_true_eq, not_and, not_not] at hnone
          exact hneg (PosDNF.eval_mono hxG (hnone hAx))
        · exact hno ⟨A \ x, mem_image.mpr ⟨A, mem_filter.mpr ⟨hA, hAx⟩, rfl⟩,
            sdiff_subset.trans hAG⟩
      · obtain ⟨A, _, hxA⟩ := mem_biUnion.mp hmem
        exact ih hxA

/-- Unpack the `find?` predicate used by `diffExpandAux`. -/
private theorem find?_dom_spec {F : PairDNF n} {E A : Finset (Edge n)}
    (hf : F.dom.toList.find? (fun A => decide (A ⊆ E ∧ ¬(F.neg A).eval E)) = some A) :
    A ∈ F.dom ∧ A ⊆ E ∧ ¬(F.neg A).eval E := by
  have hA : A ∈ F.dom := mem_toList.mp (List.mem_of_find?_eq_some hf)
  have hspec := List.find?_some hf
  simp only [decide_eq_true_eq] at hspec
  exact ⟨hA, hspec.1, hspec.2⟩

private theorem diffExpandAux_complete {s : ℕ} {F : PairDNF n} {E G : Finset (Edge n)}
    (hEG : E ⊆ G) (hnot : ¬F.eval G) :
    (∃ x ∈ (diffExpandAux s F E).accept, x ⊆ G ∧ ¬(reduceDNF x F.dom).eval G) ∨
      (diffExpandAux s F E).trunc.eval G := by
  induction s generalizing E with
  | zero =>
    unfold diffExpandAux
    split_ifs
    · exact Or.inr ⟨E, mem_singleton_self E, hEG⟩
    · exact Or.inr ⟨E, mem_singleton_self E, hEG⟩
  | succ s ih =>
    unfold diffExpandAux
    cases hf : F.dom.toList.find? (fun A => decide (A ⊆ E ∧ ¬(F.neg A).eval E)) with
    | some A =>
      obtain ⟨hA, hAE, _⟩ := find?_dom_spec hf
      have hneg : (F.neg A).eval G := by
        by_contra hc
        exact hnot ⟨A, hA, hAE.trans hEG, hc⟩
      obtain ⟨C, hC, hCG⟩ := hneg
      rcases ih (union_subset hEG hCG) with ⟨x, hx, hxG, hno⟩ | ⟨x, hx, hxG⟩
      · exact Or.inl ⟨x, mem_biUnion.mpr ⟨C, hC, hx⟩, hxG, hno⟩
      · exact Or.inr ⟨x, mem_biUnion.mpr ⟨C, hC, hx⟩, hxG⟩
    | none =>
      by_cases hred : (reduceDNF E F.dom).eval G
      · obtain ⟨A', hA', hA'G⟩ := hred
        obtain ⟨_, _, A, hAD, hAnE, rfl⟩ := mem_reduceDNF_props hA'
        have hAG : A ⊆ G := fun e he => by
          by_cases heE : e ∈ E
          · exact hEG heE
          · exact hA'G (mem_sdiff.mpr ⟨he, heE⟩)
        rcases ih (union_subset hEG hAG) with ⟨x, hx, hxG, hno⟩ | ⟨x, hx, hxG⟩
        · exact Or.inl ⟨x, mem_insert_of_mem
            (mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨hAD, hAnE⟩, hx⟩), hxG, hno⟩
        · exact Or.inr ⟨x, mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨hAD, hAnE⟩, hx⟩, hxG⟩
      · exact Or.inl ⟨E, mem_insert_self _ _, hEG, hred⟩

private theorem diffExpandAux_weights_le {s r : ℕ} {p γ : ℝ} (hp0 : 0 ≤ p) (hγ0 : 0 ≤ γ)
    {F : PairDNF n}
    (hF : IsSpread p γ F.dom ∧ (∀ A ∈ F.dom, A.card ≤ r) ∧
      ∀ A ∈ F.dom, IsSpread p γ (F.neg A) ∧ ∀ C ∈ F.neg A, C.card ≤ r)
    (E : Finset (Edge n)) :
    ∑ x ∈ (diffExpandAux s F E).trunc, p ^ (x \ E).card ≤
        ((2 : ℝ) ^ (E.card + s * r) * γ) ^ s ∧
      ∑ x ∈ (diffExpandAux s F E).nodes, p ^ (x \ E).card ≤
        (1 + (2 : ℝ) ^ (E.card + s * r) * γ) ^ s := by
  induction s generalizing E with
  | zero =>
    unfold diffExpandAux; split_ifs <;> simp
  | succ s ih =>
    unfold diffExpandAux
    set C₀ := (2 : ℝ) ^ (E.card + (s + 1) * r) * γ
    have hstep : ∀ (D : PosDNF n), IsSpread p γ D → (∀ A ∈ D, A.card ≤ r) →
        (∀ A ∈ D, ¬A ⊆ E) →
        ∑ x ∈ D.biUnion (fun A => (diffExpandAux s F (E ∪ A)).trunc), p ^ (x \ E).card ≤
            C₀ ^ (s + 1) ∧
          ∑ x ∈ insert E (D.biUnion fun A => (diffExpandAux s F (E ∪ A)).nodes),
            p ^ (x \ E).card ≤ (1 + C₀) ^ (s + 1) := by
      intro D hDs hDr hnot
      have hC_base : (2 : ℝ) ^ E.card * γ ≤ C₀ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hγ0
      have hC_child : ∀ A ∈ D, (2 : ℝ) ^ ((E ∪ A).card + s * r) * γ ≤ C₀ := fun A hA => by
        refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ?_) hγ0
        have := card_union_le E A
        have := hDr A hA
        have : (s + 1) * r = r + s * r := by ring
        omega
      have hnodes_sub : ∀ A ∈ D, ∀ x ∈ (diffExpandAux s F (E ∪ A)).nodes, E ∪ A ⊆ x :=
        fun A _ x hx => (diffExpandAux_nodes_props (V := univ)
          ⟨fun B hB => ⟨hF.2.1 B hB, subset_univ _⟩,
           fun B hB K hK => ⟨(hF.2.2 B hB).2 K hK, subset_univ _⟩⟩
          (subset_univ _) x hx).1
      constructor
      · rw [pow_succ']
        refine sum_sdiff_biUnion_le hp0 (by positivity) hDs hnot hC_base
          (fun A hA x hx => hnodes_sub A hA x (diffExpandAux_trunc_subset_nodes s F (E ∪ A) hx))
          fun A hA => (ih (E ∪ A)).1.trans (pow_le_pow_left₀ (by positivity) (hC_child A hA) s)
      · exact sum_sdiff_insert_biUnion_le hp0 (by positivity) hDs hnot hC_base hnodes_sub
          fun A hA => (ih (E ∪ A)).2.trans
            (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (hC_child A hA)) s)
    cases hf : F.dom.toList.find? (fun A => decide (A ⊆ E ∧ ¬(F.neg A).eval E)) with
    | some A =>
      obtain ⟨hA, _, hnotE⟩ := find?_dom_spec hf
      simp only [PosDNF.eval, not_exists, not_and] at hnotE
      exact hstep (F.neg A) (hF.2.2 A hA).1 (hF.2.2 A hA).2 hnotE
    | none =>
      exact hstep (F.dom.filter (fun A => ¬A ⊆ E))
        (hF.1.mono_set hp0 (filter_subset _ _))
        (fun A hA => hF.2.1 A (mem_filter.mp hA).1)
        (fun A hA => (mem_filter.mp hA).2)

private theorem diffExpandAux_trunc_weight_le {s r : ℕ} {p γ : ℝ} (hp0 : 0 ≤ p) (hγ0 : 0 ≤ γ)
    {F : PairDNF n}
    (hF : IsSpread p γ F.dom ∧ (∀ A ∈ F.dom, A.card ≤ r) ∧
      ∀ A ∈ F.dom, IsSpread p γ (F.neg A) ∧ ∀ C ∈ F.neg A, C.card ≤ r)
    (E : Finset (Edge n)) :
    ∑ x ∈ (diffExpandAux s F E).trunc, p ^ (x \ E).card ≤
      ((2 : ℝ) ^ (E.card + s * r) * γ) ^ s :=
  (diffExpandAux_weights_le hp0 hγ0 hF E).1

private theorem diffExpandAux_nodes_weight_le {s r : ℕ} {p γ : ℝ} (hp0 : 0 ≤ p) (hγ0 : 0 ≤ γ)
    {F : PairDNF n}
    (hF : IsSpread p γ F.dom ∧ (∀ A ∈ F.dom, A.card ≤ r) ∧
      ∀ A ∈ F.dom, IsSpread p γ (F.neg A) ∧ ∀ C ∈ F.neg A, C.card ≤ r)
    (E : Finset (Edge n)) :
    ∑ x ∈ (diffExpandAux s F E).nodes, p ^ (x \ E).card ≤
      (1 + (2 : ℝ) ^ (E.card + s * r) * γ) ^ s :=
  (diffExpandAux_weights_le hp0 hγ0 hF E).2

/-- Single branching step in `diffExpandAux_extSum_le`. -/
private theorem diffExpandAux_extSum_branch {j r : ℕ} {p γ : ℝ} (hp0 : 0 ≤ p) (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) {F : PairDNF n} (E S : Finset (Edge n)) {D : PosDNF n}
    (hDs : IsSpread p γ D) (hDr : ∀ A ∈ D, A.card ≤ r)
    (ih : ∀ A ∈ D, extSum p (diffExpandAux j F (E ∪ A)).accept S ≤
      (if E ∪ A ⊆ S then γ else 1) * ((2 : ℝ) ^ ((E ∪ A).card + j * r + S.card + 2)) ^ j *
        p ^ ((E ∪ A) \ S).card) :
    ∑ A ∈ D, extSum p (diffExpandAux j F (E ∪ A)).accept S ≤
      (if E ⊆ S then γ else 1) * ((2 : ℝ) ^ (E.card + (j + 1) * r + S.card + 2) / 2) *
        ((2 : ℝ) ^ (E.card + (j + 1) * r + S.card + 2)) ^ j * p ^ (E \ S).card := by
  set B := (2 : ℝ) ^ (E.card + (j + 1) * r + S.card + 2)
  refine sum_extSum_branch_le (E := E) (S := S) (K := B ^ j) (M := B / 2)
    hp0 hγ0 hγ1 (by positivity) hDs
    (fun A hA => (ih A hA).trans (by
      have hBmono : ((2 : ℝ) ^ ((E ∪ A).card + j * r + S.card + 2)) ^ j ≤ B ^ j := by
        refine pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num) ?_) j
        have := card_union_le E A
        have := hDr A hA
        have : (j + 1) * r = r + j * r := by ring
        omega
      have hif : 0 ≤ (if E ∪ A ⊆ S then γ else 1) := by split_ifs <;> linarith
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hBmono hif) (pow_nonneg hp0 _)))
    (fun _ => by
      rw [le_div_iff₀ (by norm_num)]
      have : 2 * (2 : ℝ) ^ S.card * 2 = (2 : ℝ) ^ (S.card + 2) := by
        rw [pow_add]
        norm_num
        ring
      rw [this]
      exact pow_le_pow_right₀ (by norm_num) (by omega))
    (fun _ => by
      rw [le_div_iff₀ (by norm_num)]
      have : (2 : ℝ) ^ (E ∪ S).card * 2 * 2 = (2 : ℝ) ^ ((E ∪ S).card + 2) := by
        rw [pow_add]
        norm_num
        ring
      rw [this]
      exact pow_le_pow_right₀ (by norm_num) (by have := card_union_le E S; omega))

/-- Extension-spread bound for `diffExpandAux`: analogous to `posBranch_isSpread`. -/
private theorem diffExpandAux_extSum_le {j r : ℕ} {p γ : ℝ} (hp0 : 0 ≤ p) (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1)
    {F : PairDNF n}
    (hF : IsSpread p γ F.dom ∧ (∀ A ∈ F.dom, A.card ≤ r) ∧
      ∀ A ∈ F.dom, IsSpread p γ (F.neg A) ∧ ∀ C ∈ F.neg A, C.card ≤ r)
    (E S : Finset (Edge n)) :
    extSum p (diffExpandAux j F E).accept S ≤
      (if E ⊆ S then γ else 1) * ((2 : ℝ) ^ (E.card + j * r + S.card + 2)) ^ j *
        p ^ (E \ S).card := by
  induction j generalizing E with
  | zero =>
    unfold diffExpandAux extSum
    split_ifs with h1 h2
    · simp only [filter_singleton, not_ssubset_of_subset h2, ↓reduceIte, sum_empty]
      positivity
    · by_cases hSE : S ⊂ E
      · simp [filter_singleton, hSE]
      · simp only [filter_singleton, hSE, ↓reduceIte, sum_empty]
        positivity
    · simp only [filter_empty, sum_empty, zero_mul, add_zero, pow_zero, mul_one]
      positivity
    · simp only [filter_empty, sum_empty, zero_mul, add_zero, pow_zero, mul_one, one_mul]
      positivity
  | succ j ih =>
    unfold diffExpandAux
    set B := (2 : ℝ) ^ (E.card + (j + 1) * r + S.card + 2)
    cases hf : F.dom.toList.find? (fun A => decide (A ⊆ E ∧ ¬(F.neg A).eval E)) with
    | some A =>
      have hA : A ∈ F.dom := mem_toList.mp (List.mem_of_find?_eq_some hf)
      have hbr : ∑ C ∈ F.neg A, extSum p (diffExpandAux j F (E ∪ C)).accept S ≤
          (if E ⊆ S then γ else 1) * (B / 2) * B ^ j * p ^ (E \ S).card :=
        diffExpandAux_extSum_branch hp0 hγ0 hγ1 E S (hF.2.2 A hA).1 (hF.2.2 A hA).2
          fun C _ => ih (E ∪ C)
      refine (extSum_biUnion_le hp0 _ _ S).trans (hbr.trans ?_)
      change (if E ⊆ S then γ else 1) * (B / 2) * B ^ j * p ^ (E \ S).card ≤
        (if E ⊆ S then γ else 1) * B ^ (j + 1) * p ^ (E \ S).card
      rw [pow_succ']
      have hhalf : B / 2 ≤ B := by
        have : (0 : ℝ) ≤ B := by positivity
        linarith
      have h0 : 0 ≤ (if E ⊆ S then γ else 1) := by split_ifs <;> linarith
      have : (if E ⊆ S then γ else 1) * (B / 2) * B ^ j ≤
          (if E ⊆ S then γ else 1) * (B * B ^ j) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhalf h0) (by positivity)
      exact mul_le_mul_of_nonneg_right this (pow_nonneg hp0 _)
    | none =>
      set D := F.dom.filter (fun A => ¬A ⊆ E)
      have hins : extSum p (insert E (D.biUnion fun A => (diffExpandAux j F (E ∪ A)).accept)) S ≤
          (if S ⊂ E then p ^ (E \ S).card else 0) +
            extSum p (D.biUnion fun A => (diffExpandAux j F (E ∪ A)).accept) S := by
        unfold extSum
        by_cases hSE : S ⊂ E
        · simp only [filter_insert, hSE, ↓reduceIte]
          exact sum_insert_le_add _ _ (pow_nonneg hp0 _)
        · simp only [filter_insert, hSE, ↓reduceIte, zero_add, le_refl]
      refine hins.trans ?_
      have hbr : extSum p (D.biUnion fun A => (diffExpandAux j F (E ∪ A)).accept) S ≤
          (if E ⊆ S then γ else 1) * (B / 2) * B ^ j * p ^ (E \ S).card :=
        (extSum_biUnion_le hp0 D _ S).trans
          (diffExpandAux_extSum_branch hp0 hγ0 hγ1 E S (hF.1.mono_set hp0 (filter_subset _ _))
            (fun A hA => hF.2.1 A (mem_filter.mp hA).1) fun A _ => ih (E ∪ A))
      by_cases hES : E ⊆ S
      · simp only [not_ssubset_of_subset hES, ↓reduceIte, zero_add]
        refine hbr.trans ?_
        change (if E ⊆ S then γ else 1) * (B / 2) * B ^ j * p ^ (E \ S).card ≤
          (if E ⊆ S then γ else 1) * B ^ (j + 1) * p ^ (E \ S).card
        simp only [hES, ↓reduceIte, pow_succ']
        have hB0 : 0 ≤ B := by positivity
        have hhalf : B / 2 ≤ B := by linarith
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp0 _)
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhalf hγ0) (by positivity)
      · change (if S ⊂ E then p ^ (E \ S).card else 0) +
            extSum p (D.biUnion fun A => (diffExpandAux j F (E ∪ A)).accept) S ≤
          (if E ⊆ S then γ else 1) * B ^ (j + 1) * p ^ (E \ S).card
        simp only [hES, ↓reduceIte, one_mul] at hbr ⊢
        have h1 : (if S ⊂ E then p ^ (E \ S).card else 0) ≤
            (B / 2) * B ^ j * p ^ (E \ S).card := by
          have hB2 : (1 : ℝ) ≤ (B / 2) * B ^ j := by
            have hBge : (2 : ℝ) ≤ B := by
              calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
                _ ≤ B := pow_le_pow_right₀ (by norm_num) (by omega)
            have h1 : 1 ≤ B / 2 := by linarith
            have h2 : 1 ≤ B ^ j := one_le_pow₀ (by linarith)
            nlinarith
          split_ifs
          · calc p ^ (E \ S).card = 1 * p ^ (E \ S).card := (one_mul _).symm
              _ ≤ _ := mul_le_mul_of_nonneg_right hB2 (pow_nonneg hp0 _)
          · positivity
        rw [pow_succ']
        linarith

/-- Spreadness of `(diffExpand s D₀ F ∅).accept`. -/
theorem diffExpand_isSpread {s r₀ r : ℕ} {p γ : ℝ} (hp0 : 0 ≤ p) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {D₀ : PosDNF n} (hD₀ : IsSpread p γ D₀ ∧ ∀ B ∈ D₀, B.card ≤ r₀)
    {F : PairDNF n}
    (hF : IsSpread p γ F.dom ∧ (∀ A ∈ F.dom, A.card ≤ r) ∧
      ∀ A ∈ F.dom, IsSpread p γ (F.neg A) ∧ ∀ C ∈ F.neg A, C.card ≤ r) :
    IsSpread p (γ * ((2 : ℝ) ^ (2 * (r₀ + s * r) + 2)) ^ (s + 1))
      (diffExpand s D₀ F ∅).accept := by
  intro S
  by_cases hS : r₀ + s * r ≤ S.card
  · rw [extSum_eq_zero_of_width (r := r₀ + s * r) (fun x hx => by
      obtain ⟨B, hB, hxB⟩ := mem_biUnion.mp hx
      have h := (diffExpandAux_nodes_props (V := univ)
        ⟨fun A hA => ⟨hF.2.1 A hA, subset_univ _⟩,
         fun A hA C hC => ⟨(hF.2.2 A hA).2 C hC, subset_univ _⟩⟩
        (subset_univ _) x (diffExpandAux_accept_subset_nodes s F (∅ ∪ B) hxB)).2.1
      simp only [empty_union] at h
      have := hD₀.2 B hB
      omega) hS]
    positivity
  · set K := (2 : ℝ) ^ (2 * (r₀ + s * r) + 2)
    have hbi : extSum p (diffExpand s D₀ F ∅).accept S ≤
        ∑ B ∈ D₀, extSum p (diffExpandAux s F B).accept S := by
      simpa only [diffExpand, empty_union] using
        extSum_biUnion_le hp0 D₀ (fun B => (diffExpandAux s F B).accept) S
    refine hbi.trans ?_
    have hbr := sum_extSum_branch_le (E := ∅) (S := S) (K := K ^ s) (M := K)
      hp0 hγ0 hγ1 (by positivity) hD₀.1
      (fun B hB => (diffExpandAux_extSum_le hp0 hγ0 hγ1 hF B S).trans (by
        have hKmono : ((2 : ℝ) ^ (B.card + s * r + S.card + 2)) ^ s ≤ K ^ s := by
          refine pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num) ?_) s
          have := hD₀.2 B hB; omega
        have hif : 0 ≤ (if B ⊆ S then γ else 1) := by split_ifs <;> linarith
        simpa only [empty_union] using
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKmono hif) (pow_nonneg hp0 _)))
      (fun _ => by rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by omega))
      (fun h => absurd (empty_subset S) h)
    refine hbr.trans_eq ?_
    simp only [empty_subset, ↓reduceIte, empty_sdiff, card_empty, pow_zero, mul_one, pow_succ',
      mul_assoc]

/-- Prefix `Small k` witness lemma for `diffExpandAux`. -/
private theorem diffExpandAux_exists_high_potential {k s : ℕ} (hk : 3 ≤ k)
    {F : PairDNF n} {E G E_X : Finset (Edge n)}
    (hE : Small k (E ∩ E_X)) (hF : F.SmallOn k G E_X)
    {x : Finset (Edge n)} (hx : x ∈ (diffExpandAux s F E).nodes)
    (hxG : x ⊆ G ∪ E_X) (hnot : ¬Small k (x ∩ E_X)) :
    ∃ x' ∈ (diffExpandAux s F E).nodes, x' ⊆ G ∪ E_X ∧
      ((k : ℝ) + 1) / 4 ≤ potential k (x' ∩ E_X) := by
  induction s generalizing E with
  | zero =>
    unfold diffExpandAux at hx
    split_ifs at hx <;> obtain rfl := mem_singleton.mp hx <;> exact absurd hE hnot
  | succ s ih =>
    have hstep : ∀ (D : PosDNF n)
        (hnodes : (diffExpandAux (s + 1) F E).nodes =
          insert E (D.biUnion fun C => (diffExpandAux s F (E ∪ C)).nodes))
        (hD_sm : ∀ C ∈ D, E ∪ C ⊆ G ∪ E_X → Small k (C ∩ E_X)),
        ∃ x' ∈ (diffExpandAux (s + 1) F E).nodes, x' ⊆ G ∪ E_X ∧
          ((k : ℝ) + 1) / 4 ≤ potential k (x' ∩ E_X) := by
      intro D hnodes hD_sm
      rw [hnodes] at hx ⊢
      rcases mem_insert.mp hx with rfl | hmem
      · exact absurd hE hnot
      · obtain ⟨C, hC, hxC⟩ := mem_biUnion.mp hmem
        have hEC_sub : E ∪ C ⊆ G ∪ E_X :=
          (diffExpandAux_nodes_props (V := univ) (r := edgeCount n)
            ⟨fun B _ => ⟨card_le_univ B, subset_univ _⟩,
             fun _ _ K _ => ⟨card_le_univ K, subset_univ _⟩⟩
            (subset_univ _) x hxC).1.trans hxG
        have hC_sm : Small k (C ∩ E_X) := hD_sm C hC hEC_sub
        by_cases hEC_sm : Small k ((E ∪ C) ∩ E_X)
        · obtain ⟨x', hx', hx'G, hpot⟩ := ih hEC_sm hxC
          exact ⟨x', mem_insert_of_mem (mem_biUnion.mpr ⟨C, hC, hx'⟩), hx'G, hpot⟩
        · refine ⟨E ∪ C, mem_insert_of_mem (mem_biUnion.mpr ⟨C, hC, ?_⟩), hEC_sub, ?_⟩
          · cases s with
            | zero => dsimp only [diffExpandAux]; split_ifs <;> simp
            | succ _ => dsimp only [diffExpandAux]; cases F.dom.toList.find? _ <;> simp
          · rw [union_inter_distrib_right] at hEC_sm ⊢
            exact potential_ge_of_small_union (by omega) hE hC_sm hEC_sm
    cases hf : F.dom.toList.find? (fun A => decide (A ⊆ E ∧ ¬(F.neg A).eval E)) with
    | some A =>
      obtain ⟨hA, hAE, _⟩ := find?_dom_spec hf
      refine hstep (F.neg A) ?_ fun C hC hEC_sub =>
        hF.2 A hA (hAE.trans (subset_union_left.trans hEC_sub)) C hC
          (subset_union_right.trans hEC_sub)
      rw [diffExpandAux, hf]
    | none =>
      refine hstep (F.dom.filter (fun A => ¬A ⊆ E)) ?_ fun A hA hEA_sub =>
        hF.1 A (mem_filter.mp hA).1 (subset_union_right.trans hEA_sub)
      rw [diffExpandAux, hf]

/-- Every accepted leaf of `diffExpand` is a node of the expansion tree. -/
theorem diffExpand_accept_subset_nodes (s : ℕ) (D₀ : PosDNF n) (F : PairDNF n)
    (E₀ : Finset (Edge n) := ∅) :
    (diffExpand s D₀ F E₀).accept ⊆ (diffExpand s D₀ F E₀).nodes := by
  intro x hx
  obtain ⟨B, hB, hxB⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨B, hB, diffExpandAux_accept_subset_nodes s F (E₀ ∪ B) hxB⟩

/-- Every truncated leaf of `diffExpand` is a node of the expansion tree. -/
theorem diffExpand_trunc_subset_nodes (s : ℕ) (D₀ : PosDNF n) (F : PairDNF n)
    (E₀ : Finset (Edge n) := ∅) :
    (diffExpand s D₀ F E₀).trunc ⊆ (diffExpand s D₀ F E₀).nodes := by
  intro x hx
  obtain ⟨B, hB, hxB⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨B, hB, diffExpandAux_trunc_subset_nodes s F (E₀ ∪ B) hxB⟩

/-- Every node of `diffExpand s D₀ F ∅` extends some `B ∈ D₀`, has size at most `r₀ + s * r`, and
lies inside `V`. -/
theorem diffExpand_nodes_props {s r₀ r : ℕ} {V : Finset (Edge n)} {D₀ : PosDNF n} {F : PairDNF n}
    (hD₀ : ∀ B ∈ D₀, B.card ≤ r₀ ∧ B ⊆ V)
    (hF : (∀ A ∈ F.dom, A.card ≤ r ∧ A ⊆ V) ∧
      ∀ A ∈ F.dom, ∀ C ∈ F.neg A, C.card ≤ r ∧ C ⊆ V) :
    ∀ x ∈ (diffExpand s D₀ F ∅).nodes,
      (∃ B ∈ D₀, B ⊆ x) ∧ x.card ≤ r₀ + s * r ∧ x ⊆ V := by
  intro x hx
  obtain ⟨B, hB, hxB⟩ := mem_biUnion.mp hx
  rw [empty_union] at hxB
  have h := diffExpandAux_nodes_props hF (hD₀ B hB).2 x hxB
  have hBr := (hD₀ B hB).1
  exact ⟨⟨B, hB, h.1⟩, by omega, h.2.2⟩

/-- Soundness of `diffExpandToPairDNF`: whenever `(diffExpandToPairDNF s D₀ F ∅).eval G` holds,
both `D₀.eval G` and `¬F.eval G` hold. -/
theorem diffExpandToPairDNF_eval_sound {s : ℕ} {D₀ : PosDNF n} {F : PairDNF n}
    {G : Finset (Edge n)} (he : (diffExpandToPairDNF s D₀ F ∅).eval G) :
    D₀.eval G ∧ ¬F.eval G := by
  obtain ⟨x, hx, hxG, hno⟩ := he
  obtain ⟨B, hB, hxB⟩ := mem_biUnion.mp hx
  rw [empty_union] at hxB
  have hBx : B ⊆ x :=
    (diffExpandAux_nodes_props (V := univ) (r := edgeCount n)
      ⟨fun A _ => ⟨card_le_univ A, subset_univ _⟩,
       fun _ _ C _ => ⟨card_le_univ C, subset_univ _⟩⟩
      (subset_univ _) x (diffExpandAux_accept_subset_nodes s F B hxB)).1
  exact ⟨⟨B, hB, hBx.trans hxG⟩, diffExpandAux_sound_of_accept hxB hxG hno⟩

/-- Completeness of `diffExpandToPairDNF`: if `D₀.eval G` and `¬F.eval G`, then either
`(diffExpandToPairDNF s D₀ F ∅).eval G` or a depth-truncated leaf of `diffExpand s D₀ F ∅` holds
on `G`. -/
theorem diffExpandToPairDNF_eval_complete {s : ℕ} {D₀ : PosDNF n} {F : PairDNF n}
    {G : Finset (Edge n)} (hD₀ : D₀.eval G) (hnot : ¬F.eval G) :
    (diffExpandToPairDNF s D₀ F ∅).eval G ∨ (diffExpand s D₀ F ∅).trunc.eval G := by
  obtain ⟨B, hB, hBG⟩ := hD₀
  rcases diffExpandAux_complete (s := s) hBG hnot with ⟨x, hx, hxG, hno⟩ | ⟨x, hx, hxG⟩
  · exact Or.inl ⟨x, mem_biUnion.mpr ⟨B, hB, by simpa using hx⟩, hxG, hno⟩
  · exact Or.inr ⟨x, mem_biUnion.mpr ⟨B, hB, by simpa using hx⟩, hxG⟩

/-- Total weight of depth-truncated leaves of `diffExpand s D₀ F ∅`. -/
theorem diffExpand_trunc_weight_le {s r₀ r : ℕ} {p γ : ℝ} (hp0 : 0 ≤ p) (hγ0 : 0 ≤ γ)
    {D₀ : PosDNF n} (hD₀ : ∀ B ∈ D₀, B.card ≤ r₀)
    {F : PairDNF n}
    (hF : IsSpread p γ F.dom ∧ (∀ A ∈ F.dom, A.card ≤ r) ∧
      ∀ A ∈ F.dom, IsSpread p γ (F.neg A) ∧ ∀ C ∈ F.neg A, C.card ≤ r) :
    weightSum p (diffExpand s D₀ F ∅).trunc ≤
      weightSum p D₀ * ((2 : ℝ) ^ (r₀ + s * r) * γ) ^ s := by
  simp only [diffExpand, empty_union]
  refine weightSum_biUnion_le hp0
    (fun B _ x hx => (diffExpandAux_nodes_props (V := univ)
      ⟨fun A hA => ⟨hF.2.1 A hA, subset_univ _⟩,
       fun A hA C hC => ⟨(hF.2.2 A hA).2 C hC, subset_univ _⟩⟩
      (subset_univ _) x (diffExpandAux_trunc_subset_nodes s F B hx)).1)
    fun B hB => (diffExpandAux_trunc_weight_le hp0 hγ0 hF B).trans ?_
  refine pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ?_) hγ0) s
  have := hD₀ B hB; omega

/-- Total weight of all intermediate nodes of `diffExpand s D₀ F ∅`. -/
theorem diffExpand_nodes_weight_le {s r₀ r : ℕ} {p γ : ℝ} (hp0 : 0 ≤ p) (hγ0 : 0 ≤ γ)
    {D₀ : PosDNF n} (hD₀ : ∀ B ∈ D₀, B.card ≤ r₀)
    {F : PairDNF n}
    (hF : IsSpread p γ F.dom ∧ (∀ A ∈ F.dom, A.card ≤ r) ∧
      ∀ A ∈ F.dom, IsSpread p γ (F.neg A) ∧ ∀ C ∈ F.neg A, C.card ≤ r) :
    weightSum p (diffExpand s D₀ F ∅).nodes ≤
      weightSum p D₀ * (1 + (2 : ℝ) ^ (r₀ + s * r) * γ) ^ s := by
  simp only [diffExpand, empty_union]
  refine weightSum_biUnion_le hp0
    (fun B _ x hx => (diffExpandAux_nodes_props (V := univ)
      ⟨fun A hA => ⟨hF.2.1 A hA, subset_univ _⟩,
       fun A hA C hC => ⟨(hF.2.2 A hA).2 C hC, subset_univ _⟩⟩
      (subset_univ _) x hx).1)
    fun B hB => (diffExpandAux_nodes_weight_le hp0 hγ0 hF B).trans ?_
  refine pow_le_pow_left₀ (add_nonneg zero_le_one (by positivity))
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ?_) hγ0)) s
  have := hD₀ B hB; omega

/-- Well-formedness of `diffExpandToPairDNF`: if `D₀` is bounded and spread and `F` is well-formed
with `γ ≤ 1`, then `diffExpandToPairDNF s D₀ F ∅` is well-formed with width `max (r₀ + s * r) r`
and spread `γ * (2 ^ (2 * (r₀ + s * r) + 2)) ^ (s + 1)`. -/
theorem PairDNF.wellFormed_diffExpandToPairDNF {s r₀ r : ℕ} {V : Finset (Edge n)} {p γ : ℝ}
    (hp0 : 0 ≤ p) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {D₀ : PosDNF n} (hD₀b : D₀.BoundedIn V r₀) (hD₀s : IsSpread p γ D₀)
    {F : PairDNF n} (hF : F.WellFormed V p γ r) :
    (diffExpandToPairDNF s D₀ F ∅).WellFormed V p
      (γ * ((2 : ℝ) ^ (2 * (r₀ + s * r) + 2)) ^ (s + 1)) (max (r₀ + s * r) r) := by
  have hFprops : (∀ A ∈ F.dom, A.card ≤ r ∧ A ⊆ V) ∧
      ∀ A ∈ F.dom, ∀ C ∈ F.neg A, C.card ≤ r ∧ C ⊆ V :=
    ⟨fun A hA => ⟨(hF.1 A hA).2.1, (hF.1 A hA).2.2⟩,
     fun A hA C hC => ⟨((hF.2.2 A hA).1 C hC).2.1, ((hF.2.2 A hA).1 C hC).2.2⟩⟩
  have hFspread : IsSpread p γ F.dom ∧ (∀ A ∈ F.dom, A.card ≤ r) ∧
      ∀ A ∈ F.dom, IsSpread p γ (F.neg A) ∧ ∀ C ∈ F.neg A, C.card ≤ r :=
    ⟨hF.2.1, fun A hA => (hF.1 A hA).2.1,
     fun A hA => ⟨(hF.2.2 A hA).2.1, fun C hC => ((hF.2.2 A hA).1 C hC).2.1⟩⟩
  refine ⟨fun x hx => ?_, diffExpand_isSpread hp0 hγ0 hγ1 ⟨hD₀s, fun B hB => (hD₀b B hB).2.1⟩
    hFspread, fun x hx => ?_⟩
  · have hnp := diffExpand_nodes_props (fun B hB => ⟨(hD₀b B hB).2.1, (hD₀b B hB).2.2⟩) hFprops
      x (diffExpand_accept_subset_nodes s D₀ F ∅ hx)
    obtain ⟨B, hB, hBx⟩ := hnp.1
    exact ⟨(hD₀b B hB).1.mono hBx, hnp.2.1.trans (le_max_left _ _), hnp.2.2⟩
  · have hnp := diffExpand_nodes_props (fun B hB => ⟨(hD₀b B hB).2.1, (hD₀b B hB).2.2⟩) hFprops
      x (diffExpand_accept_subset_nodes s D₀ F ∅ hx)
    refine ⟨fun B' hB' => ?_, ?_, fun B' hB' => (mem_reduceDNF_props hB').2.1⟩
    · obtain ⟨hne, _, A, hA, _, rfl⟩ := mem_reduceDNF_props hB'
      exact ⟨hne, ((card_le_card sdiff_subset).trans (hF.1 A hA).2.1).trans (le_max_right _ _),
        sdiff_subset.trans (hF.1 A hA).2.2⟩
    · refine (isSpread_reduceDNF hp0 hγ0 hF.2.1 x).mono_gamma ?_
      have h2le : (2 : ℝ) ^ x.card ≤ ((2 : ℝ) ^ (2 * (r₀ + s * r) + 2)) ^ (s + 1) := by
        calc (2 : ℝ) ^ x.card
            ≤ (2 : ℝ) ^ (2 * (r₀ + s * r) + 2) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
          _ = ((2 : ℝ) ^ (2 * (r₀ + s * r) + 2)) ^ 1 := (pow_one _).symm
          _ ≤ ((2 : ℝ) ^ (2 * (r₀ + s * r) + 2)) ^ (s + 1) :=
              pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by omega)
      rw [mul_comm γ]
      exact mul_le_mul_of_nonneg_right h2le hγ0

/-- `SmallOn` preservation for `diffExpandToPairDNF`: if every active node of `diffExpand` on
`G ∪ E_X` is `Small k` on `E_X` and `F.dom` is `SmallOn`, then `diffExpandToPairDNF` is
`PairDNF.SmallOn`. -/
theorem PairDNF.smallOn_diffExpandToPairDNF_of_nodes {k s : ℕ} {D₀ : PosDNF n} {F : PairDNF n}
    {G E_X : Finset (Edge n)}
    (hnodes : RossmanClique.SmallOn k G E_X (diffExpand s D₀ F ∅).nodes)
    (hFdom : RossmanClique.SmallOn k G E_X F.dom) :
    (diffExpandToPairDNF s D₀ F ∅).SmallOn k G E_X := by
  refine ⟨fun x hx hxG => hnodes x (diffExpand_accept_subset_nodes s D₀ F ∅ hx) hxG,
    fun x hx hxG B' hB' hB'G => ?_⟩
  obtain ⟨_, _, A, hA, _, rfl⟩ := mem_reduceDNF_props hB'
  have hAG : A ⊆ G ∪ E_X := fun e he => by
    by_cases hex : e ∈ x
    · exact hxG hex
    · exact hB'G (mem_sdiff.mpr ⟨he, hex⟩)
  exact (hFdom A hA hAG).mono (inter_subset_inter sdiff_subset Subset.rfl)

/-- Prefix `Small k` witness lemma for `diffExpand`: if `D₀` and `F` satisfy `SmallOn`, then any
node `x ∈ (diffExpand s D₀ F ∅).nodes` with `x ⊆ G ∪ E_X` and `¬Small k (x ∩ E_X)` yields a node
`x' ∈ (diffExpand s D₀ F ∅).nodes` with `x' ⊆ G ∪ E_X` and `potential k (x' ∩ E_X) ≥ (k + 1) / 4`.
-/
theorem diffExpand_exists_high_potential {k s : ℕ} (hk : 3 ≤ k)
    {D₀ : PosDNF n} {F : PairDNF n} {G E_X : Finset (Edge n)}
    (hD₀ : SmallOn k G E_X D₀) (hF : F.SmallOn k G E_X)
    {x : Finset (Edge n)} (hx : x ∈ (diffExpand s D₀ F ∅).nodes)
    (hxG : x ⊆ G ∪ E_X) (hnot : ¬Small k (x ∩ E_X)) :
    ∃ x' ∈ (diffExpand s D₀ F ∅).nodes, x' ⊆ G ∪ E_X ∧
      ((k : ℝ) + 1) / 4 ≤ potential k (x' ∩ E_X) := by
  obtain ⟨B, hB, hxB⟩ := mem_biUnion.mp hx
  rw [empty_union] at hxB
  have hBx : B ⊆ x :=
    (diffExpandAux_nodes_props (V := univ) (r := edgeCount n)
      ⟨fun A _ => ⟨card_le_univ A, subset_univ _⟩,
       fun _ _ C _ => ⟨card_le_univ C, subset_univ _⟩⟩
      (subset_univ _) x hxB).1
  obtain ⟨x', hx', hx'G, hpot⟩ :=
    diffExpandAux_exists_high_potential hk (hD₀ B hB (hBx.trans hxG)) hF hxB hxG hnot
  exact ⟨x', mem_biUnion.mpr ⟨B, hB, by simpa using hx'⟩, hx'G, hpot⟩

end Cslib.Circuits.Boolean.RossmanClique
