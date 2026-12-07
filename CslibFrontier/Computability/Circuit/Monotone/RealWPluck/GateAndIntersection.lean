/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact `k`-ary Weighted-Max Gate Identity and Intersection Counting

Proves the two deterministic combinatorial pillars underlying weighted-max spread plucking
(`WPluck`) for fan-in-`k` monotone real circuits, extending Razborov's approximation method
[Razborov1985] and robust-sunflower circuit lower bounds [CavalarKumarRossman2022]:

1. **Exact `k`-ary weighted-max gate identity (`lemma1_kary_gate_identity`):** combining `k`
   tropical weighted-max families `F_1, ..., F_k` through any coordinatewise non-decreasing
   real gate `φ : ℝ^k → ℝ` via `WeightedFamily.combine` evaluates pointwise to
   `φ(F_{F_1}(x), ..., F_{F_k}(x))` with zero error.
2. **Intersection-counting and potential bounds (`lemma3_fanin2_intersection`,
   `lemma3_fanink_intersection`):** for `r`-unspread families of width at most `ℓ`, bounds every
   cardinality layer `sizeLayer` and the total-size potential `familyPotential` of the pairwise
   union family `pairUnionFamily` and the `k`-ary union family `kUnionFamily` via the recursive
   coefficients `interBoundA`.

## Main results

* `Cslib.Circuits.Monotone.RealWPluck.lemma1_kary_gate_identity`: exact pointwise evaluation
  identity `(WeightedFamily.combine k φ F).eval x = φ (fun i => (F i).eval x)`.
* `Cslib.Circuits.Monotone.RealWPluck.lemma3_fanin2_intersection`: fan-in-2 layer cardinality
  and width-`≤ ℓ` potential bounds for the pairwise union of two `r`-unspread families.
* `Cslib.Circuits.Monotone.RealWPluck.lemma3_fanink_intersection`: general fan-in-`k` layer
  cardinality, recursive coefficient `interBoundA`, and width-`≤ ℓ` potential bounds.

## References

* [B. P. Cavalar, M. Kumar, and B. Rossman, *Monotone circuit lower bounds from robust
  sunflowers*][CavalarKumarRossman2022]
* [A. A. Razborov, *Lower bounds on the monotone complexity of some Boolean
  functions*][Razborov1985]
-/

public section

namespace Cslib.Circuits.Monotone.RealWPluck

open scoped BigOperators

/-! ### Exact `k`-ary weighted-max gate identity -/

/-- **Exact `k`-ary Weighted-Max Gate Identity.**
For any `k : ℕ`, any coordinatewise non-decreasing `φ : ℝ^k → ℝ`, any weighted families
`F_1, ..., F_k` on `U`, and every `x ⊆ U`,
`F_{⋆_φ(F_1, ..., F_k)}(x) = φ(F_{F_1}(x), ..., F_{F_k}(x))`. -/
theorem lemma1_kary_gate_identity {U : Type*} [DecidableEq U]
    {k : ℕ} (φ : (Fin k → ℝ) → ℝ) (hφ : IsMonotoneGate k φ)
    (F : Fin k → WeightedFamily U) (x : Finset U) :
    (WeightedFamily.combine k φ F).eval x = φ (fun i => (F i).eval x) := by
  let piF := Fintype.piFinset (fun i : Fin k => (F i).dom)
  apply le_antisymm
  · unfold WeightedFamily.eval
    refine Finset.sup'_le _ _ fun T hT => ?_
    obtain ⟨hTdom, hTx⟩ := Finset.mem_filter.mp hT
    obtain ⟨ts₀, hts₀_mem, hts₀_eq⟩ := Finset.mem_image.mp hTdom
    let S := piF.filter (fun ts => Finset.biUnion Finset.univ ts = T)
    have hne : S.Nonempty := ⟨ts₀, Finset.mem_filter.mpr ⟨hts₀_mem, hts₀_eq⟩⟩
    have hw : (WeightedFamily.combine k φ F).weight T =
        S.sup' hne (fun ts => φ (fun i => (F i).weight (ts i))) := by
      simp only [WeightedFamily.combine, piF, S, hne, ↓reduceDIte]
    rw [hw]
    refine Finset.sup'_le _ _ fun ts hts => ?_
    obtain ⟨hts_pi, hts_bi⟩ := Finset.mem_filter.mp hts
    apply hφ
    intro i
    have hi_dom : ts i ∈ (F i).dom := Fintype.mem_piFinset.mp hts_pi i
    have hi_sub : ts i ⊆ x := by
      refine Finset.Subset.trans ?_ hTx
      rw [← hts_bi]
      exact Finset.subset_biUnion_of_mem ts (Finset.mem_univ i)
    have hi_filt : ts i ∈ (F i).dom.filter (fun A => A ⊆ x) :=
      Finset.mem_filter.mpr ⟨hi_dom, hi_sub⟩
    exact Finset.le_sup' (F i).weight hi_filt
  · have hex : ∀ i : Fin k, ∃ T ∈ (F i).dom.filter (fun A => A ⊆ x),
        (F i).eval x = (F i).weight T := fun i => by
      have hne_i : ((F i).dom.filter (fun A => A ⊆ x)).Nonempty :=
        ⟨∅, Finset.mem_filter.mpr ⟨(F i).empty_mem, Finset.empty_subset x⟩⟩
      obtain ⟨T, hT, hEq⟩ := Finset.exists_mem_eq_sup' hne_i (F i).weight
      exact ⟨T, hT, hEq⟩
    choose ts hts_mem hts_eq using hex
    let T := Finset.biUnion Finset.univ ts
    have hts_pi : ts ∈ piF :=
      Fintype.mem_piFinset.mpr fun i => (Finset.mem_filter.mp (hts_mem i)).left
    have hT_dom : T ∈ (WeightedFamily.combine k φ F).dom :=
      Finset.mem_image.mpr ⟨ts, hts_pi, rfl⟩
    have hT_sub : T ⊆ x :=
      Finset.biUnion_subset.mpr fun i _ => (Finset.mem_filter.mp (hts_mem i)).right
    have hT_filt : T ∈ (WeightedFamily.combine k φ F).dom.filter (fun A => A ⊆ x) :=
      Finset.mem_filter.mpr ⟨hT_dom, hT_sub⟩
    let S := piF.filter (fun ts' => Finset.biUnion Finset.univ ts' = T)
    have hts_S : ts ∈ S := Finset.mem_filter.mpr ⟨hts_pi, rfl⟩
    have hne : S.Nonempty := ⟨ts, hts_S⟩
    have hw : (WeightedFamily.combine k φ F).weight T =
        S.sup' hne (fun ts' => φ (fun i => (F i).weight (ts' i))) := by
      simp only [WeightedFamily.combine, piF, S, hne, ↓reduceDIte]
    have h1 : φ (fun i => (F i).eval x) ≤ (WeightedFamily.combine k φ F).weight T := by
      have hfun : (fun i => (F i).eval x) = (fun i => (F i).weight (ts i)) :=
        funext hts_eq
      rw [hfun, hw]
      exact Finset.le_sup' (f := fun ts' => φ (fun i => (F i).weight (ts' i))) hts_S
    exact le_trans h1 (Finset.le_sup' (WeightedFamily.combine k φ F).weight hT_filt)

/-! ### Layer-cardinality and union-family counting helpers -/

private lemma unspread_filter_card_le {U : Type*} [DecidableEq U]
    {ℓ : ℕ} {r : ℝ} (hr : 0 ≤ r) {D : Finset (Finset U)} (hD : IsUnspread r ℓ D)
    (K : Finset U) (s : ℕ) :
    ((D.filter (fun T => T.card = s ∧ K ⊆ T)).card : ℝ) ≤ r ^ (s - K.card) := by
  by_cases hmid : K.card < s ∧ s ≤ ℓ
  · exact le_of_lt (hD.right K s hmid.left hmid.right)
  · by_cases heq : s = K.card
    · subst heq
      have hsub : D.filter (fun T => T.card = K.card ∧ K ⊆ T) ⊆ {K} := by
        intro T hT
        obtain ⟨_, hcard, hKT⟩ := Finset.mem_filter.mp hT
        rw [Finset.mem_singleton]
        exact (Finset.eq_of_subset_of_card_le hKT (by omega)).symm
      have hcard : (D.filter (fun T => T.card = K.card ∧ K ⊆ T)).card ≤ 1 := by
        simpa using Finset.card_le_card hsub
      rw [Nat.sub_self, pow_zero]
      exact_mod_cast hcard
    · have hempty : D.filter (fun T => T.card = s ∧ K ⊆ T) = ∅ := by
        ext T
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hT hcard hKT
        have hTle := hD.left T hT
        have hKle := Finset.card_le_card hKT
        omega
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      exact pow_nonneg hr _

private lemma card_sizeLayer_unspread {U : Type*} [DecidableEq U]
    {ℓ : ℕ} {r : ℝ} (hr : 0 ≤ r) {D : Finset (Finset U)} (hD : IsUnspread r ℓ D) (t : ℕ) :
    ((sizeLayer D t).card : ℝ) ≤ (interBoundA ℓ 1 t : ℝ) * r ^ t := by
  unfold interBoundA sizeLayer
  by_cases ht : t ≤ ℓ
  · simp only [ht, ↓reduceIte, Nat.cast_one, one_mul]
    have hEq : D.filter (fun T => T.card = t) =
        D.filter (fun T => T.card = t ∧ (∅ : Finset U) ⊆ T) := by
      ext T
      simp only [Finset.mem_filter, Finset.empty_subset, and_true]
    rw [hEq]
    simpa using unspread_filter_card_le hr hD ∅ t
  · simp only [ht, ↓reduceIte, Nat.cast_zero, zero_mul]
    have hempty : D.filter (fun T => T.card = t) = ∅ := by
      ext T
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hT hcard
      have := hD.left T hT
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero]

private lemma card_sizeLayer_pairUnion_step {U : Type*} [DecidableEq U]
    {ℓ W : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {A D : Finset (Finset U)} (hA_width : ∀ T ∈ A, T.card ≤ W)
    (B : ℕ → ℕ) (hA_card : ∀ u ≤ W, ((sizeLayer A u).card : ℝ) ≤ (B u : ℝ) * r ^ u)
    (hD : IsUnspread r ℓ D) (t : ℕ) :
    ((sizeLayer (pairUnionFamily A D) t).card : ℝ) ≤
      ((∑ u ∈ Finset.Icc (t - ℓ) (min t W), B u * 2 ^ u : ℕ) : ℝ) * r ^ t := by
  let P := (A ×ˢ D).filter (fun p => (p.fst ∪ p.snd).card = t)
  have hsub_img : sizeLayer (pairUnionFamily A D) t ⊆ P.image (fun p => p.fst ∪ p.snd) := by
    intro T hT
    obtain ⟨hTu, hTcard⟩ := Finset.mem_filter.mp hT
    obtain ⟨p, hp_prod, hp_eq⟩ := Finset.mem_image.mp hTu
    refine Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp_prod, ?_⟩, hp_eq⟩
    rw [hp_eq, hTcard]
  have hcard_le_P : (sizeLayer (pairUnionFamily A D) t).card ≤ P.card :=
    le_trans (Finset.card_le_card hsub_img) Finset.card_image_le
  let F := fun u (K : Finset U) => D.filter (fun T₂ => T₂.card = t - u + K.card ∧ K ⊆ T₂)
  have hP_sub : P ⊆ (Finset.Icc (t - ℓ) (min t W)).biUnion (fun u =>
      (sizeLayer A u).biUnion (fun T₁ =>
        T₁.powerset.biUnion (fun K => (F u K).image (fun T₂ => (T₁, T₂))))) := by
    rintro ⟨T₁, T₂⟩ hp
    obtain ⟨hp_prod, hcard_union⟩ := Finset.mem_filter.mp hp
    dsimp only at hcard_union
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp_prod
    have hu_le_W : T₁.card ≤ W := hA_width T₁ hp1
    have h2_le_l : T₂.card ≤ ℓ := hD.left T₂ hp2
    have hu_le_t : T₁.card ≤ t := by
      rw [← hcard_union]
      exact Finset.card_le_card Finset.subset_union_left
    have ht_sub_le_u : t - ℓ ≤ T₁.card := by
      have hcu : (T₁ ∪ T₂).card ≤ T₁.card + T₂.card := Finset.card_union_le T₁ T₂
      omega
    refine Finset.mem_biUnion.mpr
      ⟨T₁.card, Finset.mem_Icc.mpr ⟨ht_sub_le_u, le_min hu_le_t hu_le_W⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨T₁, Finset.mem_filter.mpr ⟨hp1, rfl⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨T₁ ∩ T₂, Finset.mem_powerset.mpr Finset.inter_subset_left, ?_⟩
    refine Finset.mem_image.mpr
      ⟨T₂, Finset.mem_filter.mpr ⟨hp2, ?_, Finset.inter_subset_right⟩, rfl⟩
    have hie := Finset.card_union_add_card_inter T₁ T₂
    omega
  have hP_nat : P.card ≤ ∑ u ∈ Finset.Icc (t - ℓ) (min t W),
      ∑ T₁ ∈ sizeLayer A u, ∑ K ∈ T₁.powerset, (F u K).card := by
    calc P.card
        ≤ ((Finset.Icc (t - ℓ) (min t W)).biUnion (fun u =>
            (sizeLayer A u).biUnion (fun T₁ =>
              T₁.powerset.biUnion (fun K => (F u K).image (fun T₂ => (T₁, T₂)))))).card :=
          Finset.card_le_card hP_sub
      _ ≤ ∑ u ∈ Finset.Icc (t - ℓ) (min t W),
            ((sizeLayer A u).biUnion (fun T₁ =>
              T₁.powerset.biUnion (fun K => (F u K).image (fun T₂ => (T₁, T₂))))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ u ∈ Finset.Icc (t - ℓ) (min t W), ∑ T₁ ∈ sizeLayer A u,
            (T₁.powerset.biUnion (fun K => (F u K).image (fun T₂ => (T₁, T₂)))).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
      _ ≤ ∑ u ∈ Finset.Icc (t - ℓ) (min t W), ∑ T₁ ∈ sizeLayer A u, ∑ K ∈ T₁.powerset,
            ((F u K).image (fun T₂ => (T₁, T₂))).card :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
      _ ≤ ∑ u ∈ Finset.Icc (t - ℓ) (min t W), ∑ T₁ ∈ sizeLayer A u, ∑ K ∈ T₁.powerset,
            (F u K).card :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
            Finset.sum_le_sum fun _ _ => Finset.card_image_le
  have hreal : ((sizeLayer (pairUnionFamily A D) t).card : ℝ) ≤
      ∑ u ∈ Finset.Icc (t - ℓ) (min t W),
        ∑ T₁ ∈ sizeLayer A u, ∑ K ∈ T₁.powerset, ((F u K).card : ℝ) := by
    have hnat : (sizeLayer (pairUnionFamily A D) t).card ≤
        ∑ u ∈ Finset.Icc (t - ℓ) (min t W),
          ∑ T₁ ∈ sizeLayer A u, ∑ K ∈ T₁.powerset, (F u K).card :=
      le_trans hcard_le_P hP_nat
    exact_mod_cast hnat
  refine le_trans hreal ?_
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun u hu => ?_
  have hu_le_min : u ≤ min t W := (Finset.mem_Icc.mp hu).right
  have hu_le_t : u ≤ t := le_trans hu_le_min (min_le_left t W)
  have hu_le_W : u ≤ W := le_trans hu_le_min (min_le_right t W)
  have hinner : ∑ T₁ ∈ sizeLayer A u, ∑ K ∈ T₁.powerset, ((F u K).card : ℝ) ≤
      ((sizeLayer A u).card : ℝ) * ((2 ^ u : ℕ) : ℝ) * r ^ (t - u) := by
    calc ∑ T₁ ∈ sizeLayer A u, ∑ K ∈ T₁.powerset, ((F u K).card : ℝ)
        ≤ ∑ T₁ ∈ sizeLayer A u, ∑ _K ∈ T₁.powerset, r ^ (t - u) := by
          refine Finset.sum_le_sum fun T₁ _ => Finset.sum_le_sum fun K _ => ?_
          simpa [Nat.add_sub_cancel] using unspread_filter_card_le hr hD K (t - u + K.card)
      _ = ∑ T₁ ∈ sizeLayer A u, ((2 ^ u : ℕ) : ℝ) * r ^ (t - u) := by
          refine Finset.sum_congr rfl fun T₁ hT₁ => ?_
          have hT₁_card : T₁.card = u := (Finset.mem_filter.mp hT₁).right
          rw [Finset.sum_const, Finset.card_powerset, hT₁_card, nsmul_eq_mul]
      _ = ((sizeLayer A u).card : ℝ) * (((2 ^ u : ℕ) : ℝ) * r ^ (t - u)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((sizeLayer A u).card : ℝ) * ((2 ^ u : ℕ) : ℝ) * r ^ (t - u) := by ring
  refine le_trans hinner ?_
  have hA := hA_card u hu_le_W
  have h2r_nn : 0 ≤ ((2 ^ u : ℕ) : ℝ) * r ^ (t - u) :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr _)
  calc ((sizeLayer A u).card : ℝ) * ((2 ^ u : ℕ) : ℝ) * r ^ (t - u)
      = ((sizeLayer A u).card : ℝ) * (((2 ^ u : ℕ) : ℝ) * r ^ (t - u)) := by ring
    _ ≤ ((B u : ℝ) * r ^ u) * (((2 ^ u : ℕ) : ℝ) * r ^ (t - u)) :=
        mul_le_mul_of_nonneg_right hA h2r_nn
    _ = ((B u * 2 ^ u : ℕ) : ℝ) * (r ^ u * r ^ (t - u)) := by push_cast; ring
    _ = ((B u * 2 ^ u : ℕ) : ℝ) * r ^ t := by rw [← pow_add, Nat.add_sub_of_le hu_le_t]

private lemma kUnionFamily_one {U : Type*} [DecidableEq U] (D : Fin 1 → Finset (Finset U)) :
    kUnionFamily 1 D = D 0 := by
  ext T
  simp only [kUnionFamily, Finset.mem_image, Fintype.mem_piFinset]
  constructor
  · rintro ⟨ts, hts, rfl⟩
    have hEq : Finset.biUnion Finset.univ ts = ts 0 := by
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Unique.exists_iff]
      rfl
    rw [hEq]
    exact hts 0
  · intro hT
    refine ⟨fun _ => T, fun i => ?_, ?_⟩
    · fin_cases i
      exact hT
    · ext a
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, exists_const]

private lemma kUnionFamily_succ {U : Type*} [DecidableEq U] {k : ℕ}
    (D : Fin (k + 1) → Finset (Finset U)) :
    kUnionFamily (k + 1) D =
      pairUnionFamily (kUnionFamily k (fun i => D i.castSucc)) (D (Fin.last k)) := by
  ext T
  simp only [kUnionFamily, pairUnionFamily, Finset.mem_image, Finset.mem_product,
    Fintype.mem_piFinset]
  constructor
  · rintro ⟨ts, hts, rfl⟩
    refine ⟨(Finset.biUnion Finset.univ (fun i : Fin k => ts i.castSucc), ts (Fin.last k)),
      ⟨⟨fun i => ts i.castSucc, fun i => hts i.castSucc, rfl⟩, hts (Fin.last k)⟩, ?_⟩
    ext a
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨i, hi⟩ | hi)
      · exact ⟨i.castSucc, hi⟩
      · exact ⟨Fin.last k, hi⟩
    · rintro ⟨i, hi⟩
      exact Fin.lastCases (fun hj => Or.inr hj) (fun j hj => Or.inl ⟨j, hj⟩) i hi
  · rintro ⟨⟨T₁, T₂⟩, ⟨⟨ts, hts, rfl⟩, hT₂⟩, rfl⟩
    refine ⟨Fin.snoc ts T₂, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa using hT₂
      · intro j
        simpa using hts j
    · ext a
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨i, hi⟩
        exact Fin.lastCases (fun hj => Or.inr (by simpa using hj))
          (fun j hj => Or.inl ⟨j, by simpa using hj⟩) i hi
      · rintro (⟨j, hj⟩ | h2)
        · exact ⟨j.castSucc, by simpa using hj⟩
        · exact ⟨Fin.last k, by simpa using h2⟩

private lemma pairUnionFamily_eq_kUnionFamily_two {U : Type*} [DecidableEq U]
    (D₁ D₂ : Finset (Finset U)) :
    pairUnionFamily D₁ D₂ = kUnionFamily 2 ![D₁, D₂] := by
  rw [kUnionFamily_succ, kUnionFamily_one]
  rfl

private lemma kUnionFamily_width {U : Type*} [DecidableEq U] {k ℓ : ℕ}
    (D : Fin k → Finset (Finset U)) (hD : ∀ i, ∀ T ∈ D i, T.card ≤ ℓ) :
    ∀ T ∈ kUnionFamily k D, T.card ≤ k * ℓ := by
  induction k with
  | zero =>
    intro T hT
    obtain ⟨ts, _, rfl⟩ := Finset.mem_image.mp hT
    simp only [Finset.univ_eq_empty, Finset.biUnion_empty, Finset.card_empty, zero_mul, le_refl]
  | succ k ih =>
    intro T hT
    rw [kUnionFamily_succ] at hT
    obtain ⟨⟨T₁, T₂⟩, hmem, rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hmem
    dsimp only
    have hc1 := ih (fun i => D i.castSucc) (fun i => hD i.castSucc) T₁ h1
    have hc2 := hD (Fin.last k) T₂ h2
    have hcu := Finset.card_union_le T₁ T₂
    have hmul : (k + 1) * ℓ = k * ℓ + ℓ := Nat.succ_mul k ℓ
    omega

private lemma card_sizeLayer_kUnionFamily_le {U : Type*} [DecidableEq U]
    {k ℓ : ℕ} {r : ℝ} (hk : 1 ≤ k) (hr : 0 ≤ r)
    (D : Fin k → Finset (Finset U)) (hD : ∀ i, IsUnspread r ℓ (D i)) (t : ℕ) :
    ((sizeLayer (kUnionFamily k D) t).card : ℝ) ≤ (interBoundA ℓ k t : ℝ) * r ^ t := by
  induction k generalizing t with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      rw [kUnionFamily_one]
      exact card_sizeLayer_unspread hr (hD 0) t
    | succ m =>
      rw [kUnionFamily_succ]
      have hwidth : ∀ T ∈ kUnionFamily (m + 1) (fun i => D i.castSucc),
          T.card ≤ (m + 1) * ℓ :=
        kUnionFamily_width _ fun i => (hD i.castSucc).left
      have hcard : ∀ u ≤ (m + 1) * ℓ,
          ((sizeLayer (kUnionFamily (m + 1) (fun i => D i.castSucc)) u).card : ℝ) ≤
            (interBoundA ℓ (m + 1) u : ℝ) * r ^ u := fun u _ =>
        ih (Nat.succ_pos m) (fun i => D i.castSucc) (fun i => hD i.castSucc) u
      have hstep := card_sizeLayer_pairUnion_step hr hwidth (interBoundA ℓ (m + 1)) hcard
        (hD (Fin.last (m + 1))) t
      simpa [interBoundA] using hstep

/-! ### Bounds on the recursive coefficients `interBoundA` and geometric sums -/

private lemma interBoundA_succ_eq (ℓ k t : ℕ) (hk : 1 ≤ k) :
    interBoundA ℓ (k + 1) t =
      ∑ u ∈ Finset.Icc (t - ℓ) (min t (k * ℓ)), interBoundA ℓ k u * 2 ^ u := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rfl

private lemma sum_two_pow_Icc_zero (m : ℕ) :
    ∑ u ∈ Finset.Icc 0 m, 2 ^ u = 2 ^ (m + 1) - 1 := by
  induction m with
  | zero =>
    simp only [Finset.Icc_self, Finset.sum_singleton, pow_zero, zero_add, pow_one]
    norm_num
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.zero_le _), ih]
    have hpos : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by norm_num)
    have hpow : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by
      rw [pow_succ]
      ring
    omega

private lemma interBoundA_two_le (ℓ t : ℕ) (ht : t ≤ ℓ) :
    interBoundA ℓ 2 t = 2 ^ (t + 1) - 1 := by
  rw [interBoundA_succ_eq ℓ 1 t le_rfl, Nat.sub_eq_zero_of_le ht, one_mul, min_eq_left ht]
  have hcongr : ∑ u ∈ Finset.Icc 0 t, interBoundA ℓ 1 u * 2 ^ u =
      ∑ u ∈ Finset.Icc 0 t, 2 ^ u := by
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu_le : u ≤ ℓ := le_trans (Finset.mem_Icc.mp hu).right ht
    simp only [interBoundA, hu_le, ↓reduceIte, one_mul]
  rw [hcongr, sum_two_pow_Icc_zero]

private lemma interBoundA_two_lt (ℓ t : ℕ) :
    interBoundA ℓ 2 t < 2 ^ (ℓ + 1) := by
  rw [interBoundA_succ_eq ℓ 1 t le_rfl, one_mul]
  have hsub : Finset.Icc (t - ℓ) (min t ℓ) ⊆ Finset.Icc 0 ℓ := by
    intro u hu
    simp only [Finset.mem_Icc] at hu ⊢
    omega
  calc ∑ u ∈ Finset.Icc (t - ℓ) (min t ℓ), interBoundA ℓ 1 u * 2 ^ u
      ≤ ∑ u ∈ Finset.Icc 0 ℓ, interBoundA ℓ 1 u * 2 ^ u :=
        Finset.sum_le_sum_of_subset hsub
    _ = ∑ u ∈ Finset.Icc 0 ℓ, 2 ^ u := by
        refine Finset.sum_congr rfl fun u hu => ?_
        have hu_le : u ≤ ℓ := (Finset.mem_Icc.mp hu).right
        simp only [interBoundA, hu_le, ↓reduceIte, one_mul]
    _ = 2 ^ (ℓ + 1) - 1 := sum_two_pow_Icc_zero ℓ
    _ < 2 ^ (ℓ + 1) := Nat.sub_lt (Nat.pow_pos (by norm_num)) (by norm_num)

private lemma interBoundA_lt_all (ℓ k t : ℕ) (hk : 2 ≤ k) :
    interBoundA ℓ k t < 2 ^ (k * (k - 1) / 2 * ℓ + k - 1) := by
  induction k, hk using Nat.le_induction generalizing t with
  | base =>
    simpa using interBoundA_two_lt ℓ t
  | succ k hk ih =>
    rw [interBoundA_succ_eq ℓ k t (by omega)]
    have hsub : Finset.Icc (t - ℓ) (min t (k * ℓ)) ⊆ Finset.Icc 0 (k * ℓ) := by
      intro u hu
      simp only [Finset.mem_Icc] at hu ⊢
      omega
    have hne : (Finset.Icc 0 (k * ℓ)).Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩
    have hlt : ∑ u ∈ Finset.Icc 0 (k * ℓ), interBoundA ℓ k u * 2 ^ u <
        ∑ u ∈ Finset.Icc 0 (k * ℓ), 2 ^ (k * (k - 1) / 2 * ℓ + k - 1) * 2 ^ u := by
      refine Finset.sum_lt_sum_of_nonempty hne fun u _ => ?_
      exact Nat.mul_lt_mul_of_pos_right (ih u) (Nat.pow_pos (by norm_num))
    have hstep : ∑ u ∈ Finset.Icc (t - ℓ) (min t (k * ℓ)), interBoundA ℓ k u * 2 ^ u <
        2 ^ (k * (k - 1) / 2 * ℓ + k - 1) * 2 ^ (k * ℓ + 1) := by
      calc ∑ u ∈ Finset.Icc (t - ℓ) (min t (k * ℓ)), interBoundA ℓ k u * 2 ^ u
          ≤ ∑ u ∈ Finset.Icc 0 (k * ℓ), interBoundA ℓ k u * 2 ^ u :=
            Finset.sum_le_sum_of_subset hsub
        _ < ∑ u ∈ Finset.Icc 0 (k * ℓ),
              2 ^ (k * (k - 1) / 2 * ℓ + k - 1) * 2 ^ u := hlt
        _ = 2 ^ (k * (k - 1) / 2 * ℓ + k - 1) * ∑ u ∈ Finset.Icc 0 (k * ℓ), 2 ^ u := by
            rw [← Finset.mul_sum]
        _ = 2 ^ (k * (k - 1) / 2 * ℓ + k - 1) * (2 ^ (k * ℓ + 1) - 1) := by
            rw [sum_two_pow_Icc_zero]
        _ ≤ 2 ^ (k * (k - 1) / 2 * ℓ + k - 1) * 2 ^ (k * ℓ + 1) :=
            Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    refine lt_of_lt_of_eq hstep ?_
    rw [← pow_add]
    congr 1
    have htri : k * (k - 1) / 2 + k = (k + 1) * k / 2 := by
      have h3 : (k + 1) * k = k * (k - 1) + 2 * k := by
        cases k with
        | zero => omega
        | succ a =>
          simp only [Nat.add_sub_cancel]
          ring
      rw [h3, Nat.add_mul_div_left _ _ (by norm_num)]
    have hmul : (k + 1) * k / 2 * ℓ = k * (k - 1) / 2 * ℓ + k * ℓ := by
      rw [← htri, Nat.add_mul]
    simp only [Nat.add_sub_cancel]
    omega

private lemma geom_two_pow_bound (k t : ℕ) (hk : 1 ≤ k) :
    2 ^ (k - 1) * (∑ u ∈ Finset.Icc 0 t, (2 ^ k) ^ u) ≤ 2 ^ (k * t + k) := by
  induction t with
  | zero =>
    simp only [Finset.Icc_self, Finset.sum_singleton, pow_zero, mul_one, mul_zero, zero_add]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le k 1)
  | succ t ih =>
    rw [Finset.sum_Icc_succ_top (Nat.zero_le _), mul_add]
    have h1 : 2 ^ (k - 1) * (2 ^ k) ^ (t + 1) = 2 ^ (k - 1) * 2 ^ (k * t + k) := by
      rw [← pow_mul, mul_add, mul_one]
    have h2 : 2 ^ (k - 1) * ∑ u ∈ Finset.Icc 0 t, (2 ^ k) ^ u +
        2 ^ (k - 1) * (2 ^ k) ^ (t + 1) ≤
        2 ^ (k * t + k) + 2 ^ (k - 1) * 2 ^ (k * t + k) := by
      rw [h1]
      exact Nat.add_le_add_right ih _
    refine le_trans h2 ?_
    have h3 : 2 ^ (k - 1) + 1 ≤ 2 ^ k := by
      have hpow : 2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
        have hk1 : k = (k - 1) + 1 := by omega
        conv_lhs => rw [hk1, pow_succ]
        ring
      have hpos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ _ (by norm_num)
      omega
    calc 2 ^ (k * t + k) + 2 ^ (k - 1) * 2 ^ (k * t + k)
        = (2 ^ (k - 1) + 1) * 2 ^ (k * t + k) := by ring
      _ ≤ 2 ^ k * 2 ^ (k * t + k) := Nat.mul_le_mul_right _ h3
      _ = 2 ^ (k * (t + 1) + k) := by
          rw [← pow_add]
          congr 1
          ring

private lemma interBoundA_lt_small (ℓ k t : ℕ) (hk : 2 ≤ k) (ht : t ≤ ℓ) :
    interBoundA ℓ k t < 2 ^ ((k - 1) * t + k - 1) := by
  induction k, hk using Nat.le_induction generalizing t with
  | base =>
    rw [interBoundA_two_le ℓ t ht]
    have hpos : 0 < 2 ^ (t + 1) := Nat.pow_pos (by norm_num)
    have hexp : (2 - 1) * t + 2 - 1 = t + 1 := by omega
    rw [hexp]
    omega
  | succ k hk ih =>
    rw [interBoundA_succ_eq ℓ k t (by omega)]
    have hsub0 : t - ℓ = 0 := Nat.sub_eq_zero_of_le ht
    have hmin : min t (k * ℓ) = t :=
      min_eq_left (le_trans ht (Nat.le_mul_of_pos_left ℓ (by omega)))
    rw [hsub0, hmin]
    have hne : (Finset.Icc 0 t).Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩
    have hlt : ∑ u ∈ Finset.Icc 0 t, interBoundA ℓ k u * 2 ^ u <
        ∑ u ∈ Finset.Icc 0 t, 2 ^ ((k - 1) * u + k - 1) * 2 ^ u := by
      refine Finset.sum_lt_sum_of_nonempty hne fun u hu => ?_
      have hu_le : u ≤ ℓ := le_trans (Finset.mem_Icc.mp hu).right ht
      exact Nat.mul_lt_mul_of_pos_right (ih u hu_le) (Nat.pow_pos (by norm_num))
    have hsum_eq : ∑ u ∈ Finset.Icc 0 t, 2 ^ ((k - 1) * u + k - 1) * 2 ^ u =
        2 ^ (k - 1) * ∑ u ∈ Finset.Icc 0 t, (2 ^ k) ^ u := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← pow_add, ← pow_mul, ← pow_add]
      congr 1
      have hku : (k - 1) * u + u = k * u := by
        have hk1 : k = (k - 1) + 1 := by omega
        conv_rhs => rw [hk1, Nat.add_mul, Nat.one_mul]
      omega
    refine lt_of_lt_of_le hlt ?_
    rw [hsum_eq]
    have hgb := geom_two_pow_bound k t (by omega)
    have hexp : (k + 1 - 1) * t + (k + 1) - 1 = k * t + k := by
      simp only [Nat.add_sub_cancel]
      omega
    simpa [hexp] using hgb

private lemma familyPotential_filter_eq_sum_layers {U : Type*}
    (F : Finset (Finset U)) (ℓ : ℕ) :
    familyPotential (F.filter (fun T => T.card ≤ ℓ)) =
      ∑ t ∈ Finset.Icc 1 ℓ, t * (sizeLayer F t).card := by
  unfold familyPotential sizeLayer
  have hmaps : ∀ T ∈ F.filter (fun T => T.card ≤ ℓ), T.card ∈ Finset.Icc 0 ℓ := fun T hT =>
    Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_filter.mp hT).right⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hsplit : Finset.Icc 0 ℓ = insert 0 (Finset.Icc 1 ℓ) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc, Nat.one_le_iff_ne_zero, ne_eq,
    not_true_eq_false, false_and, not_false_eq_true])]
  have hzero :
      ∑ x ∈ (F.filter (fun T => T.card ≤ ℓ)).filter (fun T => T.card = 0), x.card = 0 :=
    Finset.sum_eq_zero fun x hx => (Finset.mem_filter.mp hx).right
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht_le : t ≤ ℓ := (Finset.mem_Icc.mp ht).right
  have hfilt : (F.filter (fun T => T.card ≤ ℓ)).filter (fun T => T.card = t) =
      F.filter (fun T => T.card = t) := by
    ext T
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hF, _⟩, hcard⟩
      exact ⟨hF, hcard⟩
    · rintro ⟨hF, hcard⟩
      exact ⟨⟨hF, hcard ▸ ht_le⟩, hcard⟩
  rw [hfilt]
  calc ∑ x ∈ F.filter (fun T => T.card = t), x.card
      = ∑ _x ∈ F.filter (fun T => T.card = t), t :=
        Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).right
    _ = (F.filter (fun T => T.card = t)).card * t := by rw [Finset.sum_const, smul_eq_mul]
    _ = t * (F.filter (fun T => T.card = t)).card := mul_comm _ _

private lemma geom_sum_Icc_one_le {q : ℝ} (hq : 4 ≤ q) (ℓ : ℕ) :
    ∑ t ∈ Finset.Icc 1 ℓ, q ^ t ≤ (4 / 3 : ℝ) * q ^ ℓ := by
  induction ℓ with
  | zero =>
    rw [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty, pow_zero, mul_one]
    norm_num
  | succ ℓ ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos ℓ)]
    have hq_nn : 0 ≤ q ^ ℓ := pow_nonneg (by linarith) ℓ
    have hstep : (4 / 3 : ℝ) * q ^ ℓ + q ^ (ℓ + 1) ≤ (4 / 3 : ℝ) * q ^ (ℓ + 1) := by
      rw [pow_succ]
      nlinarith
    linarith

/-! ### Fan-in-2 and fan-in-`k` intersection-counting and potential bounds -/

/-- **Fan-In-2 Intersection-Counting and Potential Bounds.**
For `r ≥ 2`, any `ℓ : ℕ`, and `r`-unspread families `D₁, D₂` of width `≤ ℓ`:
`|U_2^{(t)}| ≤ (2^{t+1} - 1) r^t < 2 (2r)^t` for `t ∈ [1, ℓ]`,
`Φ(U_2^{(≤ ℓ)}) ≤ (8/3) ℓ (2r)^ℓ`, and `|U_2^{(t)}| < 2^{ℓ+1} r^t` for `t ∈ [ℓ+1, 2ℓ]`. -/
theorem lemma3_fanin2_intersection {U : Type*} [DecidableEq U]
    {ℓ : ℕ} {r : ℝ} (hr : 2 ≤ r)
    {D₁ D₂ : Finset (Finset U)} (h₁ : IsUnspread r ℓ D₁) (h₂ : IsUnspread r ℓ D₂) :
    (∀ t, 1 ≤ t → t ≤ ℓ →
      ((sizeLayer (pairUnionFamily D₁ D₂) t).card : ℝ) ≤
        ((2 ^ (t + 1) - 1 : ℕ) : ℝ) * r ^ t ∧
      ((2 ^ (t + 1) - 1 : ℕ) : ℝ) * r ^ t < 2 * (2 * r) ^ t) ∧
    (familyPotential ((pairUnionFamily D₁ D₂).filter (fun T => T.card ≤ ℓ)) : ℝ) ≤
      (8 / 3 : ℝ) * (ℓ : ℝ) * (2 * r) ^ ℓ ∧
    (∀ t, ℓ + 1 ≤ t → t ≤ 2 * ℓ →
      ((sizeLayer (pairUnionFamily D₁ D₂) t).card : ℝ) < (2 ^ (ℓ + 1) : ℝ) * r ^ t) := by
  have hr0 : 0 ≤ r := by linarith
  have hrpos : 0 < r := by linarith
  have hD : ∀ i : Fin 2, IsUnspread r ℓ (![D₁, D₂] i) := by
    intro i
    fin_cases i
    · exact h₁
    · exact h₂
  have hlayer : ∀ t, ((sizeLayer (pairUnionFamily D₁ D₂) t).card : ℝ) ≤
      (interBoundA ℓ 2 t : ℝ) * r ^ t := fun t => by
    rw [pairUnionFamily_eq_kUnionFamily_two]
    exact card_sizeLayer_kUnionFamily_le (by norm_num) hr0 ![D₁, D₂] hD t
  have hpart1 : ∀ t, 1 ≤ t → t ≤ ℓ →
      ((sizeLayer (pairUnionFamily D₁ D₂) t).card : ℝ) ≤
        ((2 ^ (t + 1) - 1 : ℕ) : ℝ) * r ^ t ∧
      ((2 ^ (t + 1) - 1 : ℕ) : ℝ) * r ^ t < 2 * (2 * r) ^ t := by
    intro t _ ht
    constructor
    · have hA := interBoundA_two_le ℓ t ht
      simpa [hA] using hlayer t
    · have hnat : (2 ^ (t + 1) - 1 : ℕ) < 2 ^ (t + 1) :=
        Nat.sub_lt (Nat.pow_pos (by norm_num)) (by norm_num)
      have hreal : ((2 ^ (t + 1) - 1 : ℕ) : ℝ) < (2 : ℝ) ^ (t + 1) := by exact_mod_cast hnat
      calc ((2 ^ (t + 1) - 1 : ℕ) : ℝ) * r ^ t
          < (2 : ℝ) ^ (t + 1) * r ^ t := mul_lt_mul_of_pos_right hreal (pow_pos hrpos t)
        _ = 2 * (2 * r) ^ t := by
            rw [pow_succ, mul_pow]
            ring
  refine ⟨hpart1, ?_, ?_⟩
  · rw [familyPotential_filter_eq_sum_layers, Nat.cast_sum]
    calc ∑ t ∈ Finset.Icc 1 ℓ, ((t * (sizeLayer (pairUnionFamily D₁ D₂) t).card : ℕ) : ℝ)
        ≤ ∑ t ∈ Finset.Icc 1 ℓ, (ℓ : ℝ) * (2 * (2 * r) ^ t) := by
          refine Finset.sum_le_sum fun t ht => ?_
          obtain ⟨ht1, htl⟩ := Finset.mem_Icc.mp ht
          rw [Nat.cast_mul]
          have h1 := le_of_lt (lt_of_le_of_lt (hpart1 t ht1 htl).left (hpart1 t ht1 htl).right)
          have h2 : (t : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast htl
          exact mul_le_mul h2 h1 (Nat.cast_nonneg _) (by positivity)
      _ = 2 * (ℓ : ℝ) * ∑ t ∈ Finset.Icc 1 ℓ, (2 * r) ^ t := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by ring
      _ ≤ 2 * (ℓ : ℝ) * ((4 / 3 : ℝ) * (2 * r) ^ ℓ) := by
          have hsum := geom_sum_Icc_one_le (q := 2 * r) (by linarith) ℓ
          exact mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (8 / 3 : ℝ) * (ℓ : ℝ) * (2 * r) ^ ℓ := by ring
  · intro t _ _
    have hlt : (interBoundA ℓ 2 t : ℝ) < (2 ^ (ℓ + 1) : ℝ) := by
      exact_mod_cast interBoundA_two_lt ℓ t
    exact lt_of_le_of_lt (hlayer t) (mul_lt_mul_of_pos_right hlt (pow_pos hrpos t))

/-- **General Fan-In-`k` Intersection-Counting and Potential Bounds.**
For `k ≥ 2`, `r ≥ 2`, `ℓ ≥ 1`, and `r`-unspread families `D_1, ..., D_k` of width `≤ ℓ`:
`|U_k^{(t)}| ≤ A_k(ℓ, t) r^t` with `A_k(ℓ, t) < 2^{k(k-1)/2 · ℓ + k - 1}` on `[0, kℓ]`,
`A_k(ℓ, t) < 2^{(k-1)t + k - 1}` and `|U_k^{(t)}| < 2^{k-1} (2^{k-1} r)^t` on `[0, ℓ]`,
and `Φ(U_k^{(≤ ℓ)}) < 2^k ℓ (2^{k-1} r)^ℓ`. -/
theorem lemma3_fanink_intersection {U : Type*} [DecidableEq U]
    {k ℓ : ℕ} {r : ℝ} (hk : 2 ≤ k) (hℓ : 1 ≤ ℓ) (hr : 2 ≤ r)
    (D : Fin k → Finset (Finset U)) (hD : ∀ i, IsUnspread r ℓ (D i)) :
    (∀ t ≤ k * ℓ,
      ((sizeLayer (kUnionFamily k D) t).card : ℝ) ≤ (interBoundA ℓ k t : ℝ) * r ^ t ∧
      interBoundA ℓ k t < 2 ^ (k * (k - 1) / 2 * ℓ + k - 1)) ∧
    (∀ t ≤ ℓ,
      interBoundA ℓ k t < 2 ^ ((k - 1) * t + k - 1) ∧
      ((sizeLayer (kUnionFamily k D) t).card : ℝ) <
        (2 ^ (k - 1) : ℝ) * ((2 ^ (k - 1) : ℝ) * r) ^ t) ∧
    (familyPotential ((kUnionFamily k D).filter (fun T => T.card ≤ ℓ)) : ℝ) <
      (2 ^ k : ℝ) * (ℓ : ℝ) * ((2 ^ (k - 1) : ℝ) * r) ^ ℓ := by
  have hr0 : 0 ≤ r := by linarith
  have hrpos : 0 < r := by linarith
  have hlayer : ∀ t, ((sizeLayer (kUnionFamily k D) t).card : ℝ) ≤
      (interBoundA ℓ k t : ℝ) * r ^ t := fun t =>
    card_sizeLayer_kUnionFamily_le (by omega) hr0 D hD t
  have hpart2 : ∀ t ≤ ℓ,
      interBoundA ℓ k t < 2 ^ ((k - 1) * t + k - 1) ∧
      ((sizeLayer (kUnionFamily k D) t).card : ℝ) <
        (2 ^ (k - 1) : ℝ) * ((2 ^ (k - 1) : ℝ) * r) ^ t := by
    intro t ht
    have hlt_nat := interBoundA_lt_small ℓ k t hk ht
    refine ⟨hlt_nat, ?_⟩
    have hlt_real : (interBoundA ℓ k t : ℝ) < (2 : ℝ) ^ ((k - 1) * t + k - 1) := by
      exact_mod_cast hlt_nat
    have hexp : (k - 1) * t + k - 1 = (k - 1) + (k - 1) * t := by omega
    calc ((sizeLayer (kUnionFamily k D) t).card : ℝ)
        ≤ (interBoundA ℓ k t : ℝ) * r ^ t := hlayer t
      _ < (2 : ℝ) ^ ((k - 1) * t + k - 1) * r ^ t :=
          mul_lt_mul_of_pos_right hlt_real (pow_pos hrpos t)
      _ = (2 ^ (k - 1) : ℝ) * ((2 ^ (k - 1) : ℝ) * r) ^ t := by
          rw [hexp, pow_add, pow_mul, mul_pow]
          ring
  refine ⟨fun t _ => ⟨hlayer t, interBoundA_lt_all ℓ k t hk⟩, hpart2, ?_⟩
  rw [familyPotential_filter_eq_sum_layers, Nat.cast_sum]
  let q : ℝ := (2 ^ (k - 1) : ℝ) * r
  have h2k1 : (2 : ℝ) ≤ (2 ^ (k - 1) : ℝ) := by
    have : 2 ≤ 2 ^ (k - 1) := by
      have h1 : 1 ≤ k - 1 := by omega
      simpa using Nat.pow_le_pow_right (n := 2) (by norm_num) h1
    exact_mod_cast this
  have hq4 : 4 ≤ q := by
    dsimp [q]
    nlinarith
  have hne : (Finset.Icc 1 ℓ).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hℓ⟩⟩
  have hsum_lt : ∑ t ∈ Finset.Icc 1 ℓ, ((t * (sizeLayer (kUnionFamily k D) t).card : ℕ) : ℝ) <
      ∑ t ∈ Finset.Icc 1 ℓ, (ℓ : ℝ) * ((2 ^ (k - 1) : ℝ) * q ^ t) := by
    refine Finset.sum_lt_sum_of_nonempty hne fun t ht => ?_
    obtain ⟨ht1, htl⟩ := Finset.mem_Icc.mp ht
    rw [Nat.cast_mul]
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
    have ht_le : (t : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast htl
    have hc_lt := (hpart2 t htl).right
    calc (t : ℝ) * ((sizeLayer (kUnionFamily k D) t).card : ℝ)
        < (t : ℝ) * ((2 ^ (k - 1) : ℝ) * q ^ t) := mul_lt_mul_of_pos_left hc_lt ht_pos
      _ ≤ (ℓ : ℝ) * ((2 ^ (k - 1) : ℝ) * q ^ t) :=
          mul_le_mul_of_nonneg_right ht_le (by dsimp [q]; positivity)
  refine lt_of_lt_of_le hsum_lt ?_
  have hpull : ∑ t ∈ Finset.Icc 1 ℓ, (ℓ : ℝ) * ((2 ^ (k - 1) : ℝ) * q ^ t) =
      (2 ^ (k - 1) : ℝ) * (ℓ : ℝ) * ∑ t ∈ Finset.Icc 1 ℓ, q ^ t := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by ring
  rw [hpull]
  have hgeom := geom_sum_Icc_one_le hq4 ℓ
  have h2k : (2 : ℝ) * (2 ^ (k - 1) : ℝ) = (2 ^ k : ℝ) := by
    have hk1 : k = (k - 1) + 1 := by omega
    conv_rhs => rw [hk1, pow_succ]
    ring
  have hq_nn : 0 ≤ q ^ ℓ := pow_nonneg (by linarith) ℓ
  have h43_le_2 : (4 / 3 : ℝ) * q ^ ℓ ≤ 2 * q ^ ℓ := by linarith
  calc (2 ^ (k - 1) : ℝ) * (ℓ : ℝ) * ∑ t ∈ Finset.Icc 1 ℓ, q ^ t
      ≤ (2 ^ (k - 1) : ℝ) * (ℓ : ℝ) * ((4 / 3 : ℝ) * q ^ ℓ) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ ≤ (2 ^ (k - 1) : ℝ) * (ℓ : ℝ) * (2 * q ^ ℓ) :=
        mul_le_mul_of_nonneg_left h43_le_2 (by positivity)
    _ = (2 ^ k : ℝ) * (ℓ : ℝ) * q ^ ℓ := by
        rw [← h2k]
        ring

end Cslib.Circuits.Monotone.RealWPluck
