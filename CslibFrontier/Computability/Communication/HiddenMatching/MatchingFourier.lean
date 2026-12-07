/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.HiddenMatching.Defs
public import CslibFrontier.Foundations.BooleanAnalysis.LevelK
import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Foundations.BooleanAnalysis.LevelWeight
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matching-inclusion Fourier identities and `L₁` bias bounds

This module proves the combinatorial matching-inclusion identity and the Fourier-analytic bias
bounds underlying the `Ω(√n)` public-coin one-way classical lower bounds for both Hidden Matching
(`HM_n`) [BarYossefJayramKerenidis2004] and Boolean Hidden Matching (`BHM_{n, ⌊n/2⌋}`)
[GavinskyKempeKerenidisRazDeWolf2007]:

1. **Exact matching-inclusion probability (`card_partialMatching`, `prob_exists_edgeVertices_eq`):**
   Every ordered `m`-edge partial matching `M : PartialMatching n m` corresponds to `2 ^ m`
   injections `Fin m × Bool ↪ Fin (2 * n)` (`embeddingEquivPartialMatching`). For every subset
   `S ⊆ Fin (2 * n)` of even size `2 * k` (`k ≤ m ≤ n`), the exact fraction of `M` whose edges
   cover `S` as `M.edgeVertices T` for some `T ⊆ Fin m` is `choose m k / choose (2 * n) (2 * k)`.
2. **Combinatorial ratio decay (`choose_div_choose_two_mul_le`):**
   For `1 ≤ k ≤ m` with `2 * m ≤ n`, `choose m k / choose (2 * n) (2 * k) ≤ (k / (2 * n)) ^ k`.
3. **Level-`2k` and Parseval bias bounds (`hm_set_expect_edge_sq_le`, `bhm_set_l1_bias_sq_le`):**
   Combining the matching-inclusion identity with the Level-`k` inequalities
   `Cslib.BitString.sum_filter_card_le_fourierCoeff_indicator_sq_le_log_pow` [ODonnell2014,
   Section 9.5] and Parseval's identity bounds both:
   * the expected squared degree-2 edge-parity Fourier weight for `HM_n` by
     `(9 * L ^ 2 + 3) * α ^ 2 / (2 * n - 1)`, and
   * the expected `L₁` distinguishing bias `(1 / 4) * ∑ w, |p_M w - q_M w|` for `BHM_{n, m}`
     (`2 * m ≤ n`) by `√((9 * L ^ 2 + 3) / (4 * n))` whenever `3 * L ≤ √n`.

## Main results

* `Cslib.Communication.card_partialMatching`, `Cslib.Communication.card_partialMatching_pos`:
  exact cardinality of `PartialMatching n m`.
* `Cslib.Communication.chi_parityVec`: `χ_T(M x) = χ_{M(T)}(x)`.
* `Cslib.Communication.prob_exists_edgeVertices_eq`: exact matching-inclusion probability
  `choose m k / choose (2 * n) (2 * k)`.
* `Cslib.Communication.choose_div_choose_two_mul_le`:
  `choose m k / choose (2 * n) (2 * k) ≤ (k / (2 * n)) ^ k` for `1 ≤ k ≤ m`, `2 * m ≤ n`.
* `Cslib.Communication.hm_set_expect_edge_sq_le`: degree-2 matching Fourier bound for `HM_n`.
* `Cslib.Communication.bhm_set_l1_bias_sq_le`: `L₁` distinguishing bias bound for `BHM_{n, m}`.

## References

* [Z. Bar-Yossef, T. S. Jayram, I. Kerenidis, *Exponential Separation of Quantum and Classical
  One-Way Communication Complexity*][BarYossefJayramKerenidis2004]
* [D. Gavinsky, J. Kempe, I. Kerenidis, R. Raz, R. de Wolf, *Exponential Separations for One-Way
  Quantum Communication Complexity, with Applications to Cryptography*]
  [GavinskyKempeKerenidisRazDeWolf2007]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.Communication

open Cslib.BitString Finset Real
open scoped BigOperators

/-! ### 1. Cardinality of `PartialMatching n m` and edge-orientation bijection -/

section MatchingCount

/-- Every embedding `Fin m × Bool ↪ Fin (2 * n)` uniquely decomposes into a canonically oriented
`PartialMatching n m` and a per-edge orientation flip vector `Fin m → Bool`. -/
private def embeddingEquivPartialMatching (n m : ℕ) :
    (Fin m × Bool ↪ Fin (2 * n)) ≃ PartialMatching n m × (Fin m → Bool) where
  toFun e :=
    let flip : Fin m → Bool := fun r => decide (e (r, true) < e (r, false))
    let M : PartialMatching n m :=
      { embed :=
          ⟨fun p => e (p.fst, p.snd ^^ flip p.fst), by
            intro p₁ p₂ h
            rcases Prod.mk.inj (e.injective h) with ⟨hf, hs⟩
            rw [hf] at hs
            have hb : p₁.snd = p₂.snd := by
              cases hb1 : p₁.snd <;> cases hb2 : p₂.snd <;> cases hfl : flip p₂.fst <;>
                simp_all
            exact Prod.ext hf hb⟩
        ordered := fun r => by
          change e (r, false ^^ decide (e (r, true) < e (r, false))) <
            e (r, true ^^ decide (e (r, true) < e (r, false)))
          by_cases hlt : e (r, true) < e (r, false)
          · simp only [hlt, decide_true, Bool.false_xor, Bool.true_xor, Bool.not_true]
          · simp only [hlt, decide_false, Bool.false_xor, Bool.true_xor, Bool.not_false]
            have hne : e (r, false) ≠ e (r, true) := fun h =>
              Bool.false_ne_true (congrArg Prod.snd (e.injective h))
            exact lt_of_le_of_ne (not_lt.mp hlt) hne }
    (M, flip)
  invFun p :=
    ⟨fun q => p.fst.embed (q.fst, q.snd ^^ p.snd q.fst), by
      intro q₁ q₂ h
      rcases Prod.mk.inj (p.fst.embed.injective h) with ⟨hf, hs⟩
      rw [hf] at hs
      have hb : q₁.snd = q₂.snd := by
        cases hb1 : q₁.snd <;> cases hb2 : q₂.snd <;> cases hfl : p.snd q₂.fst <;>
          simp_all
      exact Prod.ext hf hb⟩
  left_inv e := by
    refine Function.Embedding.ext fun ⟨r, b⟩ => ?_
    change e (r, (b ^^ decide (e (r, true) < e (r, false))) ^^
      decide (e (r, true) < e (r, false))) = e (r, b)
    rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  right_inv p := by
    rcases p with ⟨M, flip⟩
    have hflip : (fun r : Fin m =>
        decide (M.embed (r, true ^^ flip r) < M.embed (r, false ^^ flip r))) = flip := by
      funext r
      have hord := M.ordered r
      cases hf : flip r
      · simp only [Bool.true_xor, Bool.false_xor, Bool.not_false, decide_eq_false_iff_not, not_lt]
        exact hord.le
      · simp only [Bool.true_xor, Bool.false_xor, Bool.not_true, decide_eq_true_eq]
        exact hord
    refine Prod.ext (PartialMatching.ext (Function.Embedding.ext fun ⟨r, b⟩ => ?_)) hflip
    have hr : decide (M.embed (r, true ^^ flip r) < M.embed (r, false ^^ flip r)) = flip r :=
      congrFun hflip r
    change M.embed (r, (b ^^ decide (M.embed (r, true ^^ flip r) < M.embed (r, false ^^ flip r))) ^^
      flip r) = M.embed (r, b)
    rw [hr, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-- Exact cardinality of `PartialMatching n m`:
`Fintype.card (PartialMatching n m) * 2 ^ m = (2 * n).descFactorial (2 * m)`. -/
theorem card_partialMatching (n m : ℕ) :
    Fintype.card (PartialMatching n m) * 2 ^ m = (2 * n).descFactorial (2 * m) := by
  have hcard := Fintype.card_congr (embeddingEquivPartialMatching n m)
  rw [Fintype.card_embedding_eq, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    mul_comm m 2] at hcard
  exact hcard.symm

/-- `PartialMatching n m` is nonempty whenever `m ≤ n`. -/
theorem card_partialMatching_pos {n m : ℕ} (hmn : m ≤ n) :
    0 < Fintype.card (PartialMatching n m) := by
  have h := card_partialMatching n m
  have hpos : 0 < (2 * n).descFactorial (2 * m) :=
    Nat.descFactorial_pos.mpr (by omega)
  have h2 : 0 < 2 ^ m := Nat.two_pow_pos m
  nlinarith

/-- Vertex set covered by an edge subset `T` under a raw embedding `e`. -/
private def embEdgeVertices {n m : ℕ} (e : Fin m × Bool ↪ Fin (2 * n)) (T : Finset (Fin m)) :
    Finset (Fin (2 * n)) :=
  (T ×ˢ (Finset.univ : Finset Bool)).image e

private theorem embEdgeVertices_eq_partialMatching {n m : ℕ} (e : Fin m × Bool ↪ Fin (2 * n))
    (T : Finset (Fin m)) :
    embEdgeVertices e T = (embeddingEquivPartialMatching n m e).fst.edgeVertices T := by
  ext v
  simp only [embEdgeVertices, PartialMatching.edgeVertices, mem_image, mem_product, mem_univ,
    and_true, Prod.exists, embeddingEquivPartialMatching, Equiv.coe_fn_mk]
  constructor
  · rintro ⟨r, b, hr, rfl⟩
    refine ⟨r, b ^^ decide (e (r, true) < e (r, false)), hr, ?_⟩
    change e (r, (b ^^ decide (e (r, true) < e (r, false))) ^^
      decide (e (r, true) < e (r, false))) = e (r, b)
    rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · rintro ⟨r, b, hr, rfl⟩
    exact ⟨r, b ^^ decide (e (r, true) < e (r, false)), hr, rfl⟩

/-- Exact count of raw embeddings `e` covering a fixed `2k`-set `S` on a fixed `k`-set `T`. -/
private theorem card_filter_embEdgeVertices_eq {n m k : ℕ} (hmn : m ≤ n)
    (T : Finset (Fin m)) (hT : #T = k) (S : Finset (Fin (2 * n))) (hS : #S = 2 * k) :
    #(Finset.univ.filter fun e : Fin m × Bool ↪ Fin (2 * n) => embEdgeVertices e T = S) =
      (2 * k).factorial * (2 * n - 2 * k).descFactorial (2 * m - 2 * k) := by
  have hkm : k ≤ m := by
    have : #T ≤ Fintype.card (Fin m) := card_le_univ T
    rw [hT, Fintype.card_fin] at this
    exact this
  let A : Finset (Fin m × Bool) := T ×ˢ (Finset.univ : Finset Bool)
  let B : Finset (Fin m × Bool) := Aᶜ
  have hAcard : #A = 2 * k := by
    rw [card_product, hT, card_univ, Fintype.card_bool, mul_comm]
  have hBcard : #B = 2 * m - 2 * k := by
    have hsum := card_add_card_compl A
    rw [hAcard, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm m 2] at hsum
    change #Aᶜ = 2 * m - 2 * k
    omega
  have hScCard : #(Sᶜ : Finset (Fin (2 * n))) = 2 * n - 2 * k := by
    have hsum := card_add_card_compl S
    rw [hS, Fintype.card_fin] at hsum
    omega
  -- Bijection between valid embeddings and pairs `(A ↪ S) × (Aᶜ ↪ Sᶜ)`.
  let φ : {e : Fin m × Bool ↪ Fin (2 * n) // embEdgeVertices e T = S} ≃
      ({p // p ∈ A} ↪ {v // v ∈ S}) × ({p // p ∈ B} ↪ {v // v ∈ Sᶜ}) :=
    { toFun := fun ⟨e, he⟩ =>
        (⟨fun p => ⟨e p.val, by
            rw [← he]
            exact mem_image_of_mem e p.property⟩,
          fun p₁ p₂ h => Subtype.ext (e.injective (congrArg Subtype.val h))⟩,
         ⟨fun p => ⟨e p.val, by
            rw [mem_compl, ← he, embEdgeVertices, mem_image]
            rintro ⟨q, hq, hqe⟩
            have hpq : q = p.val := e.injective hqe
            have hpB : p.val ∉ A := mem_compl.mp p.property
            exact hpB (hpq ▸ hq)⟩,
          fun p₁ p₂ h => Subtype.ext (e.injective (congrArg Subtype.val h))⟩)
      invFun := fun ⟨f, g⟩ =>
        let emb : Fin m × Bool ↪ Fin (2 * n) :=
          ⟨fun p => if hp : p ∈ A then (f ⟨p, hp⟩).val else (g ⟨p, mem_compl.mpr hp⟩).val, by
            intro p₁ p₂ h
            dsimp only at h
            by_cases h1 : p₁ ∈ A <;> by_cases h2 : p₂ ∈ A
            · rw [dite_eq_left h1, dite_eq_left h2] at h
              exact congrArg Subtype.val (f.injective (Subtype.ext h))
            · rw [dite_eq_left h1, dite_eq_right h2] at h
              have hm1 := (f ⟨p₁, h1⟩).property
              have hm2 := mem_compl.mp (g ⟨p₂, mem_compl.mpr h2⟩).property
              exact False.elim (hm2 (h ▸ hm1))
            · rw [dite_eq_right h1, dite_eq_left h2] at h
              have hm1 := mem_compl.mp (g ⟨p₁, mem_compl.mpr h1⟩).property
              have hm2 := (f ⟨p₂, h2⟩).property
              exact False.elim (hm1 (h.symm ▸ hm2))
            · rw [dite_eq_right h1, dite_eq_right h2] at h
              exact congrArg Subtype.val (g.injective (Subtype.ext h))⟩
        ⟨emb, by
          have hsub : embEdgeVertices emb T ⊆ S := by
            intro v hv
            obtain ⟨p, hp, rfl⟩ := mem_image.mp hv
            have hpA : p ∈ A := hp
            change (if h : p ∈ A then (f ⟨p, h⟩).val else _) ∈ S
            rw [dite_eq_left hpA]
            exact (f ⟨p, hpA⟩).property
          refine eq_of_subset_of_card_le hsub ?_
          rw [embEdgeVertices, card_image_of_injective _ emb.injective, hS,
            card_product, hT, card_univ, Fintype.card_bool, mul_comm]⟩
      left_inv := fun ⟨e, _⟩ => by
        refine Subtype.ext (Function.Embedding.ext fun p => ?_)
        change (if hp : p ∈ A then e p else e p) = e p
        by_cases hp : p ∈ A
        · rw [dite_eq_left hp]
        · rw [dite_eq_right hp]
      right_inv := fun ⟨f, g⟩ => by
        refine Prod.ext (Function.Embedding.ext fun p => Subtype.ext ?_)
          (Function.Embedding.ext fun p => Subtype.ext ?_)
        · change (if hp : p.val ∈ A then (f ⟨p.val, hp⟩).val else _) = (f p).val
          rw [dite_eq_left p.property]
        · have hp : p.val ∉ A := mem_compl.mp p.property
          change (if h : p.val ∈ A then _ else (g ⟨p.val, mem_compl.mpr h⟩).val) = (g p).val
          rw [dite_eq_right hp] }
  rw [← Fintype.card_subtype, Fintype.card_congr φ, Fintype.card_prod,
    Fintype.card_embedding_eq, Fintype.card_embedding_eq,
    Fintype.card_coe, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe,
    hAcard, hS, hBcard, hScCard, Nat.descFactorial_self]

/-- Helper combinatorial identity:
`choose (2 * n) (2 * k) * ((2 * k)! * (2 * n - 2 * k).descFactorial (2 * m - 2 * k)) =
  (2 * n).descFactorial (2 * m)` for `k ≤ m ≤ n`. -/
private theorem choose_mul_fact_mul_descFactorial {n m k : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) :
    Nat.choose (2 * n) (2 * k) *
      ((2 * k).factorial * (2 * n - 2 * k).descFactorial (2 * m - 2 * k)) =
      (2 * n).descFactorial (2 * m) := by
  have hfac_pos : 0 < (2 * n - 2 * m).factorial := Nat.factorial_pos _
  refine Nat.eq_of_mul_eq_mul_right hfac_pos ?_
  have h1 : (2 * n - 2 * k).descFactorial (2 * m - 2 * k) * (2 * n - 2 * m).factorial =
      (2 * n - 2 * k).factorial := by
    have hsub : (2 * n - 2 * k) - (2 * m - 2 * k) = 2 * n - 2 * m := by omega
    have h := Nat.factorial_mul_descFactorial (n := 2 * n - 2 * k) (k := 2 * m - 2 * k) (by omega)
    rw [hsub, mul_comm] at h
    exact h
  have h2 : (2 * n).descFactorial (2 * m) * (2 * n - 2 * m).factorial = (2 * n).factorial := by
    rw [mul_comm]
    exact Nat.factorial_mul_descFactorial (by omega)
  have h3 : Nat.choose (2 * n) (2 * k) * (2 * k).factorial * (2 * n - 2 * k).factorial =
      (2 * n).factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  calc Nat.choose (2 * n) (2 * k) *
        ((2 * k).factorial * (2 * n - 2 * k).descFactorial (2 * m - 2 * k)) *
        (2 * n - 2 * m).factorial
      = Nat.choose (2 * n) (2 * k) * (2 * k).factorial *
        ((2 * n - 2 * k).descFactorial (2 * m - 2 * k) * (2 * n - 2 * m).factorial) := by ring
    _ = Nat.choose (2 * n) (2 * k) * (2 * k).factorial * (2 * n - 2 * k).factorial := by rw [h1]
    _ = (2 * n).factorial := h3
    _ = (2 * n).descFactorial (2 * m) * (2 * n - 2 * m).factorial := h2.symm

/-- Exact count of `M : PartialMatching n m` with `M.edgeVertices T = S` for fixed `|T| = k`,
`|S| = 2k`. -/
private theorem card_partialMatching_edgeVertices_eq {n m k : ℕ} (hmn : m ≤ n)
    (T : Finset (Fin m)) (hT : #T = k) (S : Finset (Fin (2 * n))) (hS : #S = 2 * k) :
    #(Finset.univ.filter fun M : PartialMatching n m => M.edgeVertices T = S) *
      Nat.choose (2 * n) (2 * k) = Fintype.card (PartialMatching n m) := by
  have hkm : k ≤ m := by
    have : #T ≤ Fintype.card (Fin m) := card_le_univ T
    rw [hT, Fintype.card_fin] at this
    exact this
  have h2m : 0 < 2 ^ m := Nat.two_pow_pos m
  have hcount :
      #(Finset.univ.filter fun e : Fin m × Bool ↪ Fin (2 * n) => embEdgeVertices e T = S) =
      #(Finset.univ.filter fun M : PartialMatching n m => M.edgeVertices T = S) * 2 ^ m := by
    have hequiv :
        {e : Fin m × Bool ↪ Fin (2 * n) // embEdgeVertices e T = S} ≃
        {M : PartialMatching n m // M.edgeVertices T = S} × (Fin m → Bool) :=
      { toFun := fun ⟨e, he⟩ =>
          (⟨(embeddingEquivPartialMatching n m e).fst,
            (embEdgeVertices_eq_partialMatching e T).symm.trans he⟩,
           (embeddingEquivPartialMatching n m e).snd)
        invFun := fun ⟨⟨M, hM⟩, flip⟩ =>
          ⟨(embeddingEquivPartialMatching n m).symm (M, flip), by
            rw [embEdgeVertices_eq_partialMatching, Equiv.apply_symm_apply]
            exact hM⟩
        left_inv := fun ⟨e, _⟩ => Subtype.ext ((embeddingEquivPartialMatching n m).left_inv e)
        right_inv := fun ⟨⟨M, _⟩, flip⟩ => by
          have hr : embeddingEquivPartialMatching n m
              ((embeddingEquivPartialMatching n m).symm (M, flip)) = (M, flip) :=
            (embeddingEquivPartialMatching n m).apply_symm_apply (M, flip)
          have h1 : (embeddingEquivPartialMatching n m
              ((embeddingEquivPartialMatching n m).symm (M, flip))).fst = M := congrArg Prod.fst hr
          have h2 : (embeddingEquivPartialMatching n m
              ((embeddingEquivPartialMatching n m).symm (M, flip))).snd = flip :=
            congrArg Prod.snd hr
          exact Prod.ext (Subtype.ext h1) h2 }
    rw [← Fintype.card_subtype, Fintype.card_congr hequiv, Fintype.card_prod,
      Fintype.card_subtype, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  refine Nat.eq_of_mul_eq_mul_right h2m ?_
  calc #(Finset.univ.filter fun M : PartialMatching n m => M.edgeVertices T = S) *
        Nat.choose (2 * n) (2 * k) * 2 ^ m
      = Nat.choose (2 * n) (2 * k) *
        (#(Finset.univ.filter fun M : PartialMatching n m => M.edgeVertices T = S) * 2 ^ m) := by
          ring
    _ = Nat.choose (2 * n) (2 * k) *
        #(Finset.univ.filter fun e : Fin m × Bool ↪ Fin (2 * n) => embEdgeVertices e T = S) := by
          rw [hcount]
    _ = (2 * n).descFactorial (2 * m) := by
          rw [card_filter_embEdgeVertices_eq hmn T hT S hS]
          exact choose_mul_fact_mul_descFactorial hkm hmn
    _ = Fintype.card (PartialMatching n m) * 2 ^ m := (card_partialMatching n m).symm

/-- `M.edgeVertices` is injective on edge subsets `T : Finset (Fin m)`. -/
private theorem edgeVertices_injective {n m : ℕ} (M : PartialMatching n m) :
    Function.Injective M.edgeVertices := by
  intro T₁ T₂ h
  ext r
  have hmem (T : Finset (Fin m)) : M.left r ∈ M.edgeVertices T ↔ r ∈ T := by
    rw [PartialMatching.mem_edgeVertices_iff]
    constructor
    · rintro ⟨r', hr', heq | heq⟩
      · have hrr' : r = r' := (Prod.mk.inj (M.embed.injective heq)).1
        exact hrr' ▸ hr'
      · exact False.elim (Bool.false_ne_true (Prod.mk.inj (M.embed.injective heq)).2)
    · intro hr
      exact ⟨r, hr, Or.inl rfl⟩
  rw [← hmem T₁, ← hmem T₂, h]

/-- **Exact matching-inclusion probability** [GavinskyKempeKerenidisRazDeWolf2007]:
for any `S ⊆ Fin (2 * n)` of size `2 * k` (`k ≤ m ≤ n`), the fraction of `M : PartialMatching n m`
satisfying `∃ T, M.edgeVertices T = S` is exactly `choose m k / choose (2 * n) (2 * k)`. -/
theorem prob_exists_edgeVertices_eq {n m k : ℕ} (hkm : k ≤ m) (hmn : m ≤ n)
    (S : Finset (Fin (2 * n))) (hS : #S = 2 * k) :
    ((#(Finset.univ.filter fun M : PartialMatching n m => ∃ T, M.edgeVertices T = S) : ℝ) /
      Fintype.card (PartialMatching n m)) =
      (Nat.choose m k : ℝ) / (Nat.choose (2 * n) (2 * k) : ℝ) := by
  classical
  let Ts : Finset (Finset (Fin m)) := Finset.univ.powersetCard k
  have hunion :
      (Finset.univ.filter fun M : PartialMatching n m => ∃ T, M.edgeVertices T = S) =
      Ts.biUnion (fun T => Finset.univ.filter fun M : PartialMatching n m =>
        M.edgeVertices T = S) := by
    ext M
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, Ts, mem_powersetCard,
      subset_univ]
    constructor
    · rintro ⟨T, hT⟩
      have hcard : #T = k := by
        have := M.card_edgeVertices T
        rw [hT, hS] at this
        omega
      exact ⟨T, hcard, hT⟩
    · rintro ⟨T, -, hT⟩
      exact ⟨T, hT⟩
  have hdisj : Set.PairwiseDisjoint (Ts : Set (Finset (Fin m)))
      (fun T => Finset.univ.filter fun M : PartialMatching n m => M.edgeVertices T = S) := by
    intro T₁ _ T₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro M h1 h2
    have e1 := (mem_filter.mp h1).2
    have e2 := (mem_filter.mp h2).2
    exact hne (edgeVertices_injective M (e1.trans e2.symm))
  have hcard_nat :
      #(Finset.univ.filter fun M : PartialMatching n m => ∃ T, M.edgeVertices T = S) *
        Nat.choose (2 * n) (2 * k) =
      Nat.choose m k * Fintype.card (PartialMatching n m) := by
    rw [hunion, card_biUnion hdisj, sum_mul]
    have hterm : ∀ T ∈ Ts,
        #(Finset.univ.filter fun M : PartialMatching n m => M.edgeVertices T = S) *
          Nat.choose (2 * n) (2 * k) = Fintype.card (PartialMatching n m) := fun T hT =>
      card_partialMatching_edgeVertices_eq hmn T (mem_powersetCard.mp hT).2 S hS
    rw [sum_congr rfl hterm, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
      smul_eq_mul]
  have hcard_pos : (0 : ℝ) < Fintype.card (PartialMatching n m) := by
    exact_mod_cast card_partialMatching_pos hmn
  have hch_pos : (0 : ℝ) < Nat.choose (2 * n) (2 * k) := by
    exact_mod_cast Nat.choose_pos (by omega : 2 * k ≤ 2 * n)
  rw [div_eq_div_iff hcard_pos.ne' hch_pos.ne']
  exact_mod_cast hcard_nat

end MatchingCount

/-! ### 2. Combinatorial ratio bound `choose m k / choose (2n) (2k) ≤ (k / (2n)) ^ k` -/

section RatioBound

/-- Exact product formula for `choose m k / choose (2 * n) (2 * k)`. -/
private theorem choose_div_choose_two_mul_eq_prod {n m k : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) :
    (Nat.choose m k : ℝ) / (Nat.choose (2 * n) (2 * k) : ℝ) =
      ∏ j ∈ range k,
        (((m - j : ℕ) : ℝ) * ((2 * j + 1 : ℕ) : ℝ)) /
          (((n - j : ℕ) : ℝ) * ((2 * n - 2 * j - 1 : ℕ) : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkm' : k ≤ m := by omega
    rw [prod_range_succ, ← ih hkm']
    have hch1 : (Nat.choose m (k + 1) : ℝ) * (k + 1 : ℕ) =
        (Nat.choose m k : ℝ) * ((m - k : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq m k
    have hch2_a : (Nat.choose (2 * n) (2 * k + 1) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) =
        (Nat.choose (2 * n) (2 * k) : ℝ) * ((2 * n - 2 * k : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq (2 * n) (2 * k)
    have hch2_b : (Nat.choose (2 * n) (2 * k + 2) : ℝ) * ((2 * k + 2 : ℕ) : ℝ) =
        (Nat.choose (2 * n) (2 * k + 1) : ℝ) * ((2 * n - (2 * k + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq (2 * n) (2 * k + 1)
    have hpos_ch0 : (0 : ℝ) < Nat.choose (2 * n) (2 * k) := by
      exact_mod_cast Nat.choose_pos (by omega : 2 * k ≤ 2 * n)
    have hpos_ch2 : (0 : ℝ) < Nat.choose (2 * n) (2 * (k + 1)) := by
      exact_mod_cast Nat.choose_pos (by omega : 2 * (k + 1) ≤ 2 * n)
    have hpos_nk : (0 : ℝ) < (n - k : ℕ) := by exact_mod_cast (by omega : 0 < n - k)
    have hpos_2nk : (0 : ℝ) < (2 * n - 2 * k - 1 : ℕ) := by
      exact_mod_cast (by omega : 0 < 2 * n - 2 * k - 1)
    have h2n2k : ((2 * n - 2 * k : ℕ) : ℝ) = 2 * ((n - k : ℕ) : ℝ) := by
      have : 2 * n - 2 * k = 2 * (n - k) := by omega
      rw [this, Nat.cast_mul, Nat.cast_ofNat]
    have h2k2 : ((2 * k + 2 : ℕ) : ℝ) = 2 * ((k + 1 : ℕ) : ℝ) := by
      have : 2 * k + 2 = 2 * (k + 1) := by omega
      rw [this, Nat.cast_mul, Nat.cast_ofNat]
    have hsub : 2 * n - (2 * k + 1) = 2 * n - 2 * k - 1 := by omega
    have h2k2eq : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h2k2eq] at hpos_ch2 ⊢
    rw [hsub] at hch2_b
    have hch2_comb :
        (Nat.choose (2 * n) (2 * k + 2) : ℝ) * ((k + 1 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) =
        (Nat.choose (2 * n) (2 * k) : ℝ) * ((n - k : ℕ) : ℝ) * ((2 * n - 2 * k - 1 : ℕ) : ℝ) := by
      have hmul :
          (Nat.choose (2 * n) (2 * k + 2) : ℝ) * ((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) =
          (Nat.choose (2 * n) (2 * k) : ℝ) * ((2 * n - 2 * k : ℕ) : ℝ) *
            ((2 * n - 2 * k - 1 : ℕ) : ℝ) := by
        calc (Nat.choose (2 * n) (2 * k + 2) : ℝ) * ((2 * k + 2 : ℕ) : ℝ) *
              ((2 * k + 1 : ℕ) : ℝ)
            = (Nat.choose (2 * n) (2 * k + 1) : ℝ) * ((2 * n - 2 * k - 1 : ℕ) : ℝ) *
              ((2 * k + 1 : ℕ) : ℝ) := by rw [hch2_b]
          _ = ((Nat.choose (2 * n) (2 * k + 1) : ℝ) * ((2 * k + 1 : ℕ) : ℝ)) *
              ((2 * n - 2 * k - 1 : ℕ) : ℝ) := by ring
          _ = (Nat.choose (2 * n) (2 * k) : ℝ) * ((2 * n - 2 * k : ℕ) : ℝ) *
              ((2 * n - 2 * k - 1 : ℕ) : ℝ) := by rw [hch2_a]
      rw [h2k2, h2n2k] at hmul
      linarith
    have hkp1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have h2kp1 : (0 : ℝ) < (2 * k + 1 : ℕ) := by positivity
    rw [div_mul_div_comm, div_eq_div_iff hpos_ch2.ne' (mul_ne_zero hpos_ch0.ne'
      (mul_ne_zero hpos_nk.ne' hpos_2nk.ne'))]
    have hgoal :
        (Nat.choose m (k + 1) : ℝ) *
          ((Nat.choose (2 * n) (2 * k) : ℝ) * (((n - k : ℕ) : ℝ) * ((2 * n - 2 * k - 1 : ℕ) : ℝ))) *
          ((k + 1 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) =
        ((Nat.choose m k : ℝ) * (((m - k : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ))) *
          (Nat.choose (2 * n) (2 * k + 2) : ℝ) * ((k + 1 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) := by
      calc (Nat.choose m (k + 1) : ℝ) *
            ((Nat.choose (2 * n) (2 * k) : ℝ) *
              (((n - k : ℕ) : ℝ) * ((2 * n - 2 * k - 1 : ℕ) : ℝ))) *
            ((k + 1 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ)
          = ((Nat.choose m (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) *
            ((Nat.choose (2 * n) (2 * k) : ℝ) * ((n - k : ℕ) : ℝ) *
              ((2 * n - 2 * k - 1 : ℕ) : ℝ)) * ((2 * k + 1 : ℕ) : ℝ) := by ring
        _ = ((Nat.choose m k : ℝ) * ((m - k : ℕ) : ℝ)) *
            ((Nat.choose (2 * n) (2 * k + 2) : ℝ) * ((k + 1 : ℕ) : ℝ) *
              ((2 * k + 1 : ℕ) : ℝ)) * ((2 * k + 1 : ℕ) : ℝ) := by rw [hch1, hch2_comb]
        _ = ((Nat.choose m k : ℝ) * (((m - k : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ))) *
            (Nat.choose (2 * n) (2 * k + 2) : ℝ) * ((k + 1 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) := by
              ring
    exact mul_right_cancel₀ hkp1.ne' (mul_right_cancel₀ h2kp1.ne' hgoal)

private theorem prod_range_le_pow {f : ℕ → ℝ} {c : ℝ} {k : ℕ}
    (hf0 : ∀ j < k, 0 ≤ f j) (hfc : ∀ j < k, f j ≤ c) :
    ∏ j ∈ range k, f j ≤ c ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, pow_succ]
    have hprod0 : 0 ≤ ∏ j ∈ range k, f j :=
      prod_nonneg fun j hj => hf0 j (lt_trans (mem_range.mp hj) (Nat.lt_succ_self k))
    have hc0 : 0 ≤ c := (hf0 k (Nat.lt_succ_self k)).trans (hfc k (Nat.lt_succ_self k))
    exact mul_le_mul (ih (fun j hj => hf0 j (Nat.lt_succ_of_lt hj))
      (fun j hj => hfc j (Nat.lt_succ_of_lt hj))) (hfc k (Nat.lt_succ_self k))
      (hf0 k (Nat.lt_succ_self k)) (pow_nonneg hc0 k)

/-- **Combinatorial ratio decay** [GavinskyKempeKerenidisRazDeWolf2007]:
for `1 ≤ k ≤ m` and `2 * m ≤ n`,
`choose m k / choose (2 * n) (2 * k) ≤ (k / (2 * n)) ^ k`. -/
theorem choose_div_choose_two_mul_le {n m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (hmn : 2 * m ≤ n) :
    (Nat.choose m k : ℝ) / (Nat.choose (2 * n) (2 * k) : ℝ) ≤ ((k : ℝ) / (2 * n)) ^ k := by
  have hmn' : m ≤ n := by omega
  rw [choose_div_choose_two_mul_eq_prod hkm hmn']
  have hsplit :
      (∏ j ∈ range k, (((m - j : ℕ) : ℝ) * ((2 * j + 1 : ℕ) : ℝ)) /
        (((n - j : ℕ) : ℝ) * ((2 * n - 2 * j - 1 : ℕ) : ℝ))) =
      (∏ j ∈ range k, ((m - j : ℕ) : ℝ) / ((n - j : ℕ) : ℝ)) *
      (∏ j ∈ range k, ((2 * k - 2 * j - 1 : ℕ) : ℝ) / ((2 * n - 2 * j - 1 : ℕ) : ℝ)) := by
    have h1 :
        (∏ j ∈ range k, (((m - j : ℕ) : ℝ) * ((2 * j + 1 : ℕ) : ℝ)) /
          (((n - j : ℕ) : ℝ) * ((2 * n - 2 * j - 1 : ℕ) : ℝ))) =
        (∏ j ∈ range k, ((m - j : ℕ) : ℝ) / ((n - j : ℕ) : ℝ)) *
        ((∏ j ∈ range k, ((2 * j + 1 : ℕ) : ℝ)) /
          (∏ j ∈ range k, ((2 * n - 2 * j - 1 : ℕ) : ℝ))) := by
      simp only [div_mul_div_comm, prod_div_distrib, prod_mul_distrib]
    have hrefl :
        (∏ j ∈ range k, ((2 * j + 1 : ℕ) : ℝ)) =
        ∏ j ∈ range k, ((2 * k - 2 * j - 1 : ℕ) : ℝ) := by
      rw [← Finset.prod_range_reflect (fun j => ((2 * j + 1 : ℕ) : ℝ)) k]
      refine prod_congr rfl fun j hj => ?_
      have hjlt : j < k := mem_range.mp hj
      congr 1
      omega
    rw [h1, hrefl, ← prod_div_distrib]
  rw [hsplit]
  have hp1 : (∏ j ∈ range k, ((m - j : ℕ) : ℝ) / ((n - j : ℕ) : ℝ)) ≤ (1 / 2 : ℝ) ^ k := by
    refine prod_range_le_pow (fun _ _ => by positivity) fun j hjlt => ?_
    have hpos : (0 : ℝ) < (n - j : ℕ) := by exact_mod_cast (by omega : 0 < n - j)
    rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
    have hnat : (m - j) * 2 ≤ 1 * (n - j) := by omega
    exact_mod_cast hnat
  have hp2 : (∏ j ∈ range k, ((2 * k - 2 * j - 1 : ℕ) : ℝ) / ((2 * n - 2 * j - 1 : ℕ) : ℝ)) ≤
      ((k : ℝ) / n) ^ k := by
    refine prod_range_le_pow (fun _ _ => by positivity) fun j hjlt => ?_
    have hpos1 : (0 : ℝ) < (2 * n - 2 * j - 1 : ℕ) := by
      exact_mod_cast (by omega : 0 < 2 * n - 2 * j - 1)
    have hpos2 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [div_le_div_iff₀ hpos1 hpos2]
    have hnat : (2 * k - 2 * j - 1) * n ≤ k * (2 * n - 2 * j - 1) := by
      have hk_le_n : k ≤ n := by omega
      have ha1 : 2 * j ≤ 2 * k := by omega
      have ha2 : 1 ≤ 2 * k - 2 * j := by omega
      have hb1 : 2 * j ≤ 2 * n := by omega
      have hb2 : 1 ≤ 2 * n - 2 * j := by omega
      zify [ha1, ha2, hb1, hb2]
      nlinarith
    exact_mod_cast hnat
  have hnonneg2 : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
  calc (∏ j ∈ range k, ((m - j : ℕ) : ℝ) / ((n - j : ℕ) : ℝ)) *
        (∏ j ∈ range k, ((2 * k - 2 * j - 1 : ℕ) : ℝ) / ((2 * n - 2 * j - 1 : ℕ) : ℝ))
      ≤ (1 / 2 : ℝ) ^ k * ((k : ℝ) / n) ^ k :=
        mul_le_mul hp1 hp2 (prod_nonneg fun _ _ => by positivity) hnonneg2
    _ = ((k : ℝ) / (2 * n)) ^ k := by
        rw [← mul_pow]
        congr 1
        ring

end RatioBound

/-! ### 3. Character identity and Fourier bias bounds for `HM_n` and `BHM_{n, m}` -/

section FourierBounds

/-- Pulling back the character `χ_T` along `x ↦ M.parityVec x` gives the character
`χ_{M.edgeVertices T}` on `BitString (2 * n)`. -/
theorem chi_parityVec {n m : ℕ} (M : PartialMatching n m) (T : Finset (Fin m))
    (x : BitString (2 * n)) :
    BitString.chi ℝ T (M.parityVec x) = BitString.chi ℝ (M.edgeVertices T) x := by
  rw [BitString.chi, BitString.chi, PartialMatching.edgeVertices,
    prod_image (fun _ _ _ _ h => M.embed.injective h), prod_product]
  refine prod_congr rfl fun r _ => ?_
  rw [Fintype.prod_bool]
  change (-1 : ℝ) ^ (x (M.left r) ^^ x (M.right r)).toNat =
    (-1 : ℝ) ^ (x (M.right r)).toNat * (-1 : ℝ) ^ (x (M.left r)).toNat
  cases x (M.left r) <;> cases x (M.right r) <;> norm_num

/-- Elementary tail inequality: `k * (3 / 4) ^ (k - 1) ≤ 2` for every `k ≥ 1`. -/
private theorem nat_mul_three_fourths_pow_le_two :
    ∀ k : ℕ, 1 ≤ k → (k : ℝ) * (3 / 4 : ℝ) ^ (k - 1) ≤ 2
  | 0, hk => by omega
  | 1, _ => by norm_num
  | 2, _ => by norm_num
  | 3, _ => by norm_num
  | 4, _ => by norm_num
  | k + 5, _ => by
    have ih := nat_mul_three_fourths_pow_le_two (k + 4) (by omega)
    have hstep : ((k + 5 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ (k + 4) ≤
        ((k + 4 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ (k + 3) := by
      rw [pow_succ]
      have hlin : ((k + 5 : ℕ) : ℝ) * (3 / 4 : ℝ) ≤ ((k + 4 : ℕ) : ℝ) := by
        push_cast
        linarith
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) (k + 3)]
    exact hstep.trans ih

/-- Elementary bound `(e * k / (2 * n)) ^ k ≤ 3 / n` for all `1 ≤ k` with `2 * k ≤ n`. -/
private theorem exp_mul_div_pow_le_three_div {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    (Real.exp 1 * k / (2 * n)) ^ k ≤ 3 / (n : ℝ) := by
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hratio : Real.exp 1 * k / (2 * n) ≤ 3 / 4 := by
    have hknr : 2 * (k : ℝ) ≤ n := by exact_mod_cast hkn
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
    nlinarith [show (0 : ℝ) ≤ k by positivity]
  have hsplit : (Real.exp 1 * k / (2 * n)) ^ k =
      (Real.exp 1 * k / (2 * n)) * (Real.exp 1 * k / (2 * n)) ^ (k - 1) := by
    cases k with
    | zero => omega
    | succ k' => simp [pow_succ']
  rw [hsplit]
  have hpow : (Real.exp 1 * k / (2 * n)) ^ (k - 1) ≤ (3 / 4 : ℝ) ^ (k - 1) :=
    pow_le_pow_left₀ (by positivity) hratio (k - 1)
  have hfirst : Real.exp 1 * k / (2 * n) ≤ 3 * k / (2 * n) := by
    gcongr
  calc (Real.exp 1 * k / (2 * n)) * (Real.exp 1 * k / (2 * n)) ^ (k - 1)
      ≤ (3 * k / (2 * n)) * (3 / 4 : ℝ) ^ (k - 1) :=
        mul_le_mul hfirst hpow (by positivity) (by positivity)
    _ = (3 / (2 * n)) * ((k : ℝ) * (3 / 4 : ℝ) ^ (k - 1)) := by ring
    _ ≤ (3 / (2 * n)) * 2 := by
        gcongr
        exact nat_mul_three_fourths_pow_le_two k hk
    _ = 3 / n := by ring

/-- Parseval bound on the sum of squared Fourier coefficients of an indicator `1_A`:
`∑ S, fourierCoeff (A.indicator 1) S ^ 2 = α`. -/
private theorem sum_fourierCoeff_sq_indicator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Set (ι → Bool)) :
    ∑ S : Finset ι, BitString.fourierCoeff (A.indicator 1) S ^ 2 =
      𝔼 x, A.indicator (1 : (ι → Bool) → ℝ) x := by
  have h := BitString.expect_mul_eq_sum_fourierCoeff_mul (A.indicator 1) (A.indicator 1)
  simp_rw [sq]
  rw [← h]
  refine Finset.expect_congr rfl fun x _ => ?_
  by_cases hx : x ∈ A <;> simp [Set.indicator, hx]

/-- Level-2 Fourier weight bound for any indicator `1_A` with positive density `α`:
`W²[1_A] ≤ (9 * (log α⁻¹) ^ 2 + 3) * α ^ 2`. -/
private theorem levelWeight_two_indicator_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Set (ι → Bool)) (hα : 0 < 𝔼 x, A.indicator (1 : (ι → Bool) → ℝ) x) :
    BitString.levelWeight 2 (A.indicator 1) ≤
      (9 * Real.log (𝔼 x, A.indicator (1 : (ι → Bool) → ℝ) x)⁻¹ ^ 2 + 3) *
        (𝔼 x, A.indicator (1 : (ι → Bool) → ℝ) x) ^ 2 := by
  set α := 𝔼 x, A.indicator (1 : (ι → Bool) → ℝ) x
  set L := Real.log α⁻¹
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  by_cases hL : 1 ≤ L
  · have hkα : (2 : ℝ) ≤ 2 * L := by linarith
    have hW := BitString.sum_filter_card_le_fourierCoeff_indicator_sq_le_log_pow
      (k := 2) (by decide) A hkα
    have hsub : BitString.levelWeight 2 (A.indicator 1) ≤
        ∑ S with #S ≤ 2, BitString.fourierCoeff (A.indicator 1) S ^ 2 := by
      rw [BitString.levelWeight]
      refine sum_le_sum_of_subset_of_nonneg (fun S hS => ?_) (fun _ _ _ => sq_nonneg _)
      simp only [mem_filter, mem_univ, true_and] at hS ⊢
      omega
    have hcoef : (2 * Real.exp 1 / (2 : ℕ) * L) ^ 2 ≤ 9 * L ^ 2 + 3 := by
      have hsimpl : (2 * Real.exp 1 / (2 : ℕ) * L) ^ 2 = Real.exp 1 ^ 2 * L ^ 2 := by
        push_cast; ring
      have hesq : Real.exp 1 ^ 2 < 9 := by nlinarith [Real.exp_pos 1]
      rw [hsimpl]
      nlinarith [sq_nonneg L]
    exact hsub.trans (hW.trans (by gcongr))
  · push Not at hL
    have hW_parseval : BitString.levelWeight 2 (A.indicator 1) ≤ α := by
      dsimp only [α]
      rw [BitString.levelWeight, ← sum_fourierCoeff_sq_indicator A]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
    have hinv_lt : α⁻¹ < Real.exp 1 := by
      rw [← Real.exp_log (inv_pos.mpr hα)]
      exact Real.exp_strictMono hL
    have hα_le : α ≤ 3 * α ^ 2 := by
      have h1 : 1 < Real.exp 1 * α := by
        have := mul_lt_mul_of_pos_right hinv_lt hα
        rwa [inv_mul_cancel₀ hα.ne'] at this
      nlinarith
    have h3 : 3 * α ^ 2 ≤ (9 * L ^ 2 + 3) * α ^ 2 := by
      nlinarith [sq_nonneg L, sq_nonneg α]
    exact hW_parseval.trans (hα_le.trans h3)

/-- Density of a finset `A : Finset (BitString k)` equals `A.card / 2 ^ k`. -/
private theorem expect_indicator_finset_eq {k : ℕ} (A : Finset (BitString k)) :
    𝔼 x, (A : Set (BitString k)).indicator (1 : BitString k → ℝ) x =
      (A.card : ℝ) / (2 ^ k : ℝ) := by
  classical
  rw [Finset.expect_eq_sum_div_card, card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  congr 1
  have hsum : (∑ x : BitString k, (A : Set (BitString k)).indicator (1 : BitString k → ℝ) x) =
      ∑ x ∈ A, (1 : ℝ) := by
    rw [← sum_subset (subset_univ A)]
    · refine sum_congr rfl fun x hx => ?_
      simp [Set.indicator, hx]
    · intro x _ hx
      simp [Set.indicator, hx]
  rw [hsum, sum_const, nsmul_eq_mul, mul_one]

/-- **Expected degree-2 matching Fourier weight bound for `HM_n`**
[BarYossefJayramKerenidis2004]: for `n ≥ 1` and any nonempty
`A : Finset (BitString (2 * n))` with density `α` and `L = log α⁻¹`,
`(1 / |PartialMatching n n|) * ∑ M, ∑ r, f̂_A({M.left r, M.right r})² ≤ (9 L² + 3) α² / (2n - 1)`.
-/
theorem hm_set_expect_edge_sq_le {n : ℕ} (hn : 1 ≤ n) (A : Finset (BitString (2 * n)))
    (hA : A.Nonempty) :
    (Fintype.card (PartialMatching n n) : ℝ)⁻¹ *
      ∑ M : PartialMatching n n, ∑ r : Fin n,
        BitString.fourierCoeff ((A : Set (BitString (2 * n))).indicator 1)
          {M.left r, M.right r} ^ 2 ≤
      (9 * Real.log (𝔼 x, (A : Set (BitString (2 * n))).indicator
            (1 : BitString (2 * n) → ℝ) x)⁻¹ ^ 2 + 3) *
        (𝔼 x, (A : Set (BitString (2 * n))).indicator (1 : BitString (2 * n) → ℝ) x) ^ 2 /
          (2 * n - 1) := by
  classical
  have hα : 0 < 𝔼 x, (A : Set (BitString (2 * n))).indicator (1 : BitString (2 * n) → ℝ) x := by
    rw [expect_indicator_finset_eq]
    have hApos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
    positivity
  have hinner (M : PartialMatching n n) :
      (∑ r : Fin n, BitString.fourierCoeff ((A : Set (BitString (2 * n))).indicator 1)
        {M.left r, M.right r} ^ 2) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (2 * n)) => #S = 2),
        if (∃ T, M.edgeVertices T = S) then
          BitString.fourierCoeff ((A : Set (BitString (2 * n))).indicator 1) S ^ 2
        else 0 := by
    have hedge (r : Fin n) : M.edgeVertices {r} = {M.left r, M.right r} := by
      ext v
      simp only [PartialMatching.mem_edgeVertices_iff, mem_singleton, mem_insert,
        exists_eq_left]
    rw [← sum_filter]
    have hfilt :
        ((Finset.univ.filter fun S : Finset (Fin (2 * n)) => #S = 2).filter
          fun S => ∃ T, M.edgeVertices T = S) =
        Finset.univ.image (fun r : Fin n => ({M.left r, M.right r} : Finset (Fin (2 * n)))) := by
      ext S
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · rintro ⟨hS2, T, rfl⟩
        have hT1 : #T = 1 := by
          have := M.card_edgeVertices T
          omega
        obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp hT1
        exact ⟨r, (hedge r).symm⟩
      · rintro ⟨r, rfl⟩
        exact ⟨by rw [card_pair (M.left_ne_right r)], {r}, hedge r⟩
    have hinj : Function.Injective
        (fun r : Fin n => ({M.left r, M.right r} : Finset (Fin (2 * n)))) := by
      intro r₁ r₂ h
      dsimp only at h
      have h' : M.edgeVertices {r₁} = M.edgeVertices {r₂} := by
        rw [hedge, hedge, h]
      exact Finset.singleton_injective (edgeVertices_injective M h')
    rw [hfilt, sum_image (fun _ _ _ _ h => hinj h)]
  simp_rw [hinner]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hterm : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin (2 * n)) => #S = 2),
      (Fintype.card (PartialMatching n n) : ℝ)⁻¹ *
        ∑ M : PartialMatching n n,
          (if (∃ T, M.edgeVertices T = S) then
            BitString.fourierCoeff ((A : Set (BitString (2 * n))).indicator 1) S ^ 2
          else 0) =
      ((2 * n - 1 : ℝ)⁻¹) *
        BitString.fourierCoeff ((A : Set (BitString (2 * n))).indicator 1) S ^ 2 := by
    intro S hS
    have hS2 : #S = 2 := (mem_filter.mp hS).2
    rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_assoc, ← div_eq_inv_mul,
      prob_exists_edgeVertices_eq (k := 1) hn le_rfl S hS2]
    congr 1
    have hch1 : Nat.choose n 1 = n := Nat.choose_one_right n
    have hch2 : Nat.choose (2 * n) 2 = n * (2 * n - 1) := by
      rw [Nat.choose_two_right]
      have : 2 * n * (2 * n - 1) = 2 * (n * (2 * n - 1)) := by ring
      rw [this, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    rw [hch1, hch2, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * n), Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one]
    have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [div_mul_eq_div_div, div_self hnr, one_div]
  rw [sum_congr rfl hterm, ← Finset.mul_sum, div_eq_inv_mul]
  have hpos : (0 : ℝ) ≤ (2 * (n : ℝ) - 1)⁻¹ := by
    have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact inv_nonneg.mpr (by linarith)
  have hlw := levelWeight_two_indicator_le (A : Set (BitString (2 * n))) hα
  rw [BitString.levelWeight] at hlw
  exact mul_le_mul_of_nonneg_left hlw hpos

/-- For a fixed nonempty set `A ⊆ BitString (2 * n)` and matching `M : PartialMatching n m`,
the scaled difference `d_M(w) = 2^m (p_M(w) - q_M(w))` has Fourier coefficients
`0` on even `|T|` and `(2 / α) * f̂_A(M(T))` on odd `|T|`. -/
private theorem bhm_single_matching_l1_sq_le {n m : ℕ} (A : Finset (BitString (2 * n)))
    (hA : A.Nonempty) (M : PartialMatching n m) :
    ((1 / 4 : ℝ) * ∑ w : BitString m,
        |((A.filter fun x => M.parityVec x = w).card : ℝ) / A.card -
          ((A.filter fun x => M.parityVec x = fun r => !w r).card : ℝ) / A.card|) ^ 2 ≤
      (4 * (𝔼 x, (A : Set (BitString (2 * n))).indicator
            (1 : BitString (2 * n) → ℝ) x) ^ 2)⁻¹ *
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) => Odd #T),
          BitString.fourierCoeff ((A : Set (BitString (2 * n))).indicator 1)
            (M.edgeVertices T) ^ 2 := by
  classical
  set α := 𝔼 x, (A : Set (BitString (2 * n))).indicator (1 : BitString (2 * n) → ℝ) x
  have hApos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hα_eq : α = (A.card : ℝ) / (2 ^ (2 * n) : ℝ) := expect_indicator_finset_eq A
  have hα_pos : 0 < α := by
    rw [hα_eq]
    positivity
  let p : BitString m → ℝ := fun w => ((A.filter fun x => M.parityVec x = w).card : ℝ) / A.card
  let q : BitString m → ℝ := fun w =>
    ((A.filter fun x => M.parityVec x = fun r => !w r).card : ℝ) / A.card
  let f : BitString m → ℝ := fun w => (2 ^ m : ℝ) * p w
  let g : BitString m → ℝ := fun w => (2 ^ m : ℝ) * q w
  let d : BitString m → ℝ := fun w => f w - g w
  have hcardm : (Fintype.card (BitString m) : ℝ) = (2 ^ m : ℝ) := by
    simp [Fintype.card_fin, Fintype.card_bool]
  have hcard2n : (Fintype.card (BitString (2 * n)) : ℝ) = (2 ^ (2 * n) : ℝ) := by
    simp [Fintype.card_fin, Fintype.card_bool]
  have hL1_eq : (∑ w : BitString m, |p w - q w|) = 𝔼 w : BitString m, |d w| := by
    rw [Finset.expect_eq_sum_div_card, card_univ, hcardm, Finset.sum_div]
    refine sum_congr rfl fun w _ => ?_
    have hdw : d w = (2 ^ m : ℝ) * (p w - q w) := by dsimp only [d, f, g]; ring
    rw [hdw, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ m)]
    field_simp
  have hfc_f (T : Finset (Fin m)) :
      BitString.fourierCoeff f T =
        BitString.fourierCoeff ((A : Set (BitString (2 * n))).indicator 1)
          (M.edgeVertices T) / α := by
    rw [BitString.fourierCoeff, BitString.fourierCoeff, Finset.expect_eq_sum_div_card,
      Finset.expect_eq_sum_div_card, card_univ, card_univ, hcardm, hcard2n, hα_eq]
    have hlhs :
        (∑ w : BitString m, f w * BitString.chi ℝ T w) / (2 ^ m : ℝ) =
        (A.card : ℝ)⁻¹ * ∑ x ∈ A, BitString.chi ℝ T (M.parityVec x) := by
      rw [Finset.sum_div]
      have hsimp : ∀ w : BitString m,
          f w * BitString.chi ℝ T w / (2 ^ m : ℝ) =
          (A.card : ℝ)⁻¹ * ∑ x ∈ A.filter (fun x => M.parityVec x = w),
            BitString.chi ℝ T (M.parityVec x) := by
        intro w
        have hconst : (∑ x ∈ A.filter (fun x => M.parityVec x = w),
            BitString.chi ℝ T (M.parityVec x)) =
            ((A.filter fun x => M.parityVec x = w).card : ℝ) * BitString.chi ℝ T w := by
          rw [sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2]), sum_const, nsmul_eq_mul]
        rw [hconst]
        dsimp only [f, p]
        field_simp
      rw [sum_congr rfl (fun w _ => hsimp w), ← Finset.mul_sum,
        Finset.sum_fiberwise_of_maps_to (fun _ _ => mem_univ _)]
    rw [hlhs]
    have hrhs :
        (∑ x : BitString (2 * n),
          (A : Set (BitString (2 * n))).indicator (1 : BitString (2 * n) → ℝ) x *
            BitString.chi ℝ (M.edgeVertices T) x) =
        ∑ x ∈ A, BitString.chi ℝ T (M.parityVec x) := by
      rw [← sum_subset (subset_univ A)]
      · refine sum_congr rfl fun x hx => ?_
        simp only [Set.indicator, Finset.mem_coe, ite_eq_left hx, Pi.one_apply, one_mul,
          chi_parityVec]
      · intro x _ hx
        simp only [Set.indicator, Finset.mem_coe, ite_eq_right hx, zero_mul]
    rw [hrhs]
    field_simp
  have hfc_g (T : Finset (Fin m)) :
      BitString.fourierCoeff g T = (-1 : ℝ) ^ #T * BitString.fourierCoeff f T := by
    have hg_eq : g = fun w => f (w + fun _ => true) := by
      funext w
      dsimp only [f, g, p, q]
      have hnot : (fun r : Fin m => !w r) = w + fun _ => true := by
        funext r
        simp [Pi.add_apply, Bool.add_eq_xor]
      rw [hnot]
    rw [hg_eq, BitString.fourierCoeff_comp_add, BitString.chi_const_true]
  have hfc_d (T : Finset (Fin m)) :
      BitString.fourierCoeff d T =
        if Odd #T then
          (2 / α) * BitString.fourierCoeff ((A : Set (BitString (2 * n))).indicator 1)
            (M.edgeVertices T)
        else 0 := by
    change BitString.fourierCoeff (fun w => f w - g w) T = _
    rw [BitString.fourierCoeff_sub, hfc_g, hfc_f]
    by_cases hodd : Odd #T
    · rw [ite_eq_left hodd, Odd.neg_one_pow hodd]
      ring
    · rw [ite_eq_right hodd, (Nat.not_odd_iff_even.mp hodd).neg_one_pow]
      ring
  have hcs : (𝔼 w : BitString m, |d w|) ^ 2 ≤ 𝔼 w : BitString m, d w ^ 2 := by
    rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, card_univ]
    have hcardpos : (0 : ℝ) < Fintype.card (BitString m) := by positivity
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hcardpos) hcardpos]
    have hsq := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (BitString m)))
      (f := fun w => |d w|)
    simp only [card_univ, sq_abs] at hsq
    nlinarith
  have hparseval :
      𝔼 w : BitString m, d w ^ 2 = ∑ T : Finset (Fin m), BitString.fourierCoeff d T ^ 2 := by
    have h := BitString.expect_mul_eq_sum_fourierCoeff_mul d d
    simpa only [sq] using h
  rw [hL1_eq, mul_pow]
  calc (1 / 4 : ℝ) ^ 2 * (𝔼 w : BitString m, |d w|) ^ 2
      ≤ (1 / 4 : ℝ) ^ 2 * (𝔼 w : BitString m, d w ^ 2) := by gcongr
    _ = (1 / 16 : ℝ) * ∑ T : Finset (Fin m), BitString.fourierCoeff d T ^ 2 := by
        rw [hparseval]; norm_num
    _ = (4 * α ^ 2)⁻¹ *
          ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) => Odd #T),
            BitString.fourierCoeff ((A : Set (BitString (2 * n))).indicator 1)
              (M.edgeVertices T) ^ 2 := by
        simp_rw [hfc_d]
        have hsq_ite : ∀ T : Finset (Fin m),
            (if Odd #T then
              (2 / α) * BitString.fourierCoeff ((A : Set (BitString (2 * n))).indicator 1)
                (M.edgeVertices T)
            else 0) ^ 2 =
            if Odd #T then
              (4 / α ^ 2) * BitString.fourierCoeff ((A : Set (BitString (2 * n))).indicator 1)
                (M.edgeVertices T) ^ 2
            else 0 := by
          intro T
          by_cases hodd : Odd #T
          · rw [ite_eq_left hodd, ite_eq_left hodd, mul_pow, div_pow]; norm_num
          · rw [ite_eq_right hodd, ite_eq_right hodd, zero_pow two_ne_zero]
        simp_rw [hsq_ite]
        rw [← sum_filter, ← Finset.mul_sum, ← mul_assoc]
        congr 1
        field_simp
        ring

/-- Pure real-analytic level-sum bound combining the low-degree Level-`2k` inequality and the
high-degree Parseval tail bound. -/
private theorem bhm_levelWeight_sum_le {n m : ℕ} (hm : 1 ≤ m) (hmn : 2 * m ≤ n) {α L : ℝ}
    (hα_pos : 0 < α) (hL_def : L = Real.log α⁻¹) (hL_nonneg : 0 ≤ L)
    (hL : 3 * L ≤ Real.sqrt n) (W : ℕ → ℝ) (hW0 : ∀ k, 0 ≤ W k)
    (hW_low : ∀ k ∈ Icc 1 m, (k : ℝ) ≤ L →
      W k ≤ (2 * Real.exp 1 / (2 * k : ℕ) * L) ^ (2 * k) * α ^ 2)
    (hW_high : ∑ k ∈ (Icc 1 m).filter (fun k : ℕ => ¬(k : ℝ) ≤ L), W k ≤ α) :
    (4 * α ^ 2)⁻¹ * ∑ k ∈ Icc 1 m,
        ((Nat.choose m k : ℝ) / (Nat.choose (2 * n) (2 * k) : ℝ)) * W k ≤
      (9 * L ^ 2 + 3) / (4 * n) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hratio_step :
      ∑ k ∈ Icc 1 m, ((Nat.choose m k : ℝ) / (Nat.choose (2 * n) (2 * k) : ℝ)) * W k ≤
      ∑ k ∈ Icc 1 m, ((k : ℝ) / (2 * n)) ^ k * W k := by
    refine sum_le_sum fun k hk => ?_
    exact mul_le_mul_of_nonneg_right
      (choose_div_choose_two_mul_le (mem_Icc.mp hk).1 (mem_Icc.mp hk).2 hmn) (hW0 k)
  let lowK : Finset ℕ := (Icc 1 m).filter (fun k : ℕ => (k : ℝ) ≤ L)
  let highK : Finset ℕ := (Icc 1 m).filter (fun k : ℕ => ¬(k : ℝ) ≤ L)
  have hsplitK :
      ∑ k ∈ Icc 1 m, ((k : ℝ) / (2 * n)) ^ k * W k =
      (∑ k ∈ lowK, ((k : ℝ) / (2 * n)) ^ k * W k) +
      (∑ k ∈ highK, ((k : ℝ) / (2 * n)) ^ k * W k) :=
    (sum_filter_add_sum_filter_not (Icc 1 m) (fun k : ℕ => (k : ℝ) ≤ L)
      (fun k => ((k : ℝ) / (2 * n)) ^ k * W k)).symm
  have hlow : ∑ k ∈ lowK, ((k : ℝ) / (2 * n)) ^ k * W k ≤ (9 * L ^ 2 / n) * α ^ 2 := by
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hesq : Real.exp 1 ^ 2 < 9 := by nlinarith [Real.exp_pos 1]
    have hLsq : 9 * L ^ 2 ≤ n := by
      have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg n]) hL
      rw [Real.sq_sqrt hnr.le] at hsq
      nlinarith
    set r := 9 * L ^ 2 / (2 * n)
    have hr0 : 0 ≤ r := by positivity
    have hr_half : r ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hterm_le : ∀ k ∈ lowK, ((k : ℝ) / (2 * n)) ^ k * W k ≤ r ^ k * α ^ 2 := by
      intro k hk
      have hkIcc : k ∈ Icc 1 m := (mem_filter.mp hk).1
      have hk1 : 1 ≤ k := (mem_Icc.mp hkIcc).1
      have hkL : (k : ℝ) ≤ L := (mem_filter.mp hk).2
      have hW' := hW_low k hkIcc hkL
      have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have hkr_pos : (0 : ℝ) < k := by positivity
      have hbase : ((k : ℝ) / (2 * n)) ^ k * (2 * Real.exp 1 / (2 * k : ℕ) * L) ^ (2 * k) ≤
          r ^ k := by
        have h1 : (2 * Real.exp 1 / ((2 * k : ℕ) : ℝ) * L) ^ (2 * k) =
            ((Real.exp 1 * L / k) ^ 2) ^ k := by
          rw [← pow_mul, mul_comm 2 k]
          congr 1
          push_cast
          field_simp
        rw [h1, ← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ k
        have h2 : ((k : ℝ) / (2 * n)) * (Real.exp 1 * L / k) ^ 2 =
            Real.exp 1 ^ 2 * L ^ 2 / (2 * n * k) := by
          field_simp
        rw [h2]
        calc Real.exp 1 ^ 2 * L ^ 2 / (2 * n * k)
            ≤ 9 * L ^ 2 / (2 * n * 1) := by
              have hnum : Real.exp 1 ^ 2 * L ^ 2 ≤ 9 * L ^ 2 := by nlinarith [sq_nonneg L]
              have hden : (2 * (n : ℝ) * 1) ≤ 2 * n * k := by nlinarith
              exact div_le_div₀ (by positivity) hnum (by positivity) hden
          _ = r := by ring
      calc ((k : ℝ) / (2 * n)) ^ k * W k
          ≤ ((k : ℝ) / (2 * n)) ^ k *
              ((2 * Real.exp 1 / (2 * k : ℕ) * L) ^ (2 * k) * α ^ 2) :=
            mul_le_mul_of_nonneg_left hW' (by positivity)
        _ = (((k : ℝ) / (2 * n)) ^ k * (2 * Real.exp 1 / (2 * k : ℕ) * L) ^ (2 * k)) * α ^ 2 :=
            by ring
        _ ≤ r ^ k * α ^ 2 := mul_le_mul_of_nonneg_right hbase (sq_nonneg α)
    have hgeom : ∑ k ∈ lowK, r ^ k ≤ 2 * r := by
      have hsub : ∑ k ∈ lowK, r ^ k ≤ ∑ k ∈ Icc 1 m, r ^ k :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => pow_nonneg hr0 _
      have hIcc : ∑ k ∈ Icc 1 m, r ^ k = r * ∑ j ∈ range m, r ^ j := by
        have hbij : Icc 1 m = (range m).image (fun j => j + 1) := by
          ext k
          simp only [mem_Icc, mem_image, mem_range]
          constructor
          · intro hk; exact ⟨k - 1, by omega, by omega⟩
          · rintro ⟨j, hj, rfl⟩; omega
        rw [hbij, sum_image (fun _ _ _ _ h => by omega), Finset.mul_sum]
        refine sum_congr rfl fun j _ => by rw [pow_succ']
      have hsum_r : ∑ j ∈ range m, r ^ j ≤ 2 := by
        have hle : (∑ j ∈ range m, r ^ j) * (1 - r) ≤ 1 := by
          rw [geom_sum_mul_neg]
          linarith [pow_nonneg hr0 m]
        nlinarith [sum_nonneg fun j (_ : j ∈ range m) => pow_nonneg hr0 j]
      calc ∑ k ∈ lowK, r ^ k
          ≤ ∑ k ∈ Icc 1 m, r ^ k := hsub
        _ = r * ∑ j ∈ range m, r ^ j := hIcc
        _ ≤ r * 2 := mul_le_mul_of_nonneg_left hsum_r hr0
        _ = 2 * r := by ring
    calc ∑ k ∈ lowK, ((k : ℝ) / (2 * n)) ^ k * W k
        ≤ ∑ k ∈ lowK, r ^ k * α ^ 2 := sum_le_sum hterm_le
      _ = (∑ k ∈ lowK, r ^ k) * α ^ 2 := (Finset.sum_mul _ _ _).symm
      _ ≤ (2 * r) * α ^ 2 := mul_le_mul_of_nonneg_right hgeom (sq_nonneg α)
      _ = (9 * L ^ 2 / n) * α ^ 2 := by dsimp only [r]; ring
  have hhigh : ∑ k ∈ highK, ((k : ℝ) / (2 * n)) ^ k * W k ≤ (3 / n) * α ^ 2 := by
    have hterm_tail : ∀ k ∈ highK, ((k : ℝ) / (2 * n)) ^ k ≤ (3 / n) * α := by
      intro k hk
      have hk1 : 1 ≤ k := (mem_Icc.mp (mem_filter.mp hk).1).1
      have hkm : k ≤ m := (mem_Icc.mp (mem_filter.mp hk).1).2
      have hLk : L < (k : ℝ) := not_le.mp (mem_filter.mp hk).2
      have hinv_le : α⁻¹ ≤ Real.exp k := by
        rw [← Real.exp_log (inv_pos.mpr hα_pos), ← hL_def]
        exact Real.exp_le_exp.mpr hLk.le
      have hmul : α⁻¹ * ((k : ℝ) / (2 * n)) ^ k ≤ 3 / n := by
        calc α⁻¹ * ((k : ℝ) / (2 * n)) ^ k
            ≤ Real.exp k * ((k : ℝ) / (2 * n)) ^ k :=
              mul_le_mul_of_nonneg_right hinv_le (by positivity)
          _ = (Real.exp 1 * k / (2 * n)) ^ k := by
              rw [← mul_one (k : ℝ), Real.exp_natCast_mul, ← mul_pow]
              ring
          _ ≤ 3 / n := exp_mul_div_pow_le_three_div hk1 (by omega)
      have hmul' := mul_le_mul_of_nonneg_right hmul hα_pos.le
      rwa [mul_comm α⁻¹, mul_assoc, inv_mul_cancel₀ hα_pos.ne', mul_one] at hmul'
    calc ∑ k ∈ highK, ((k : ℝ) / (2 * n)) ^ k * W k
        ≤ ∑ k ∈ highK, ((3 / n) * α) * W k :=
          sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hterm_tail k hk) (hW0 k)
      _ = ((3 / n) * α) * ∑ k ∈ highK, W k := (Finset.mul_sum _ _ _).symm
      _ ≤ ((3 / n) * α) * α := mul_le_mul_of_nonneg_left hW_high (by positivity)
      _ = (3 / n) * α ^ 2 := by ring
  have hcomb :
      ∑ k ∈ Icc 1 m, ((Nat.choose m k : ℝ) / (Nat.choose (2 * n) (2 * k) : ℝ)) * W k ≤
      ((9 * L ^ 2 + 3) / n) * α ^ 2 := by
    have hsum := hratio_step.trans (hsplitK.le.trans (add_le_add hlow hhigh))
    linarith [show (9 * L ^ 2 / (n : ℝ)) * α ^ 2 + (3 / n) * α ^ 2 =
      ((9 * L ^ 2 + 3) / n) * α ^ 2 by ring]
  calc (4 * α ^ 2)⁻¹ * ∑ k ∈ Icc 1 m,
        ((Nat.choose m k : ℝ) / (Nat.choose (2 * n) (2 * k) : ℝ)) * W k
      ≤ (4 * α ^ 2)⁻¹ * (((9 * L ^ 2 + 3) / n) * α ^ 2) :=
        mul_le_mul_of_nonneg_left hcomb (by positivity)
    _ = (9 * L ^ 2 + 3) / (4 * n) := by field_simp

/-- **Expected `L₁` distinguishing bias bound for `BHM_{n, m}`**
[GavinskyKempeKerenidisRazDeWolf2007]: for `1 ≤ m` with `2 * m ≤ n` and any nonempty
set `A : Finset (BitString (2 * n))` of density `α` with `L = log α⁻¹` satisfying `3 * L ≤ √n`,
the average over `M : PartialMatching n m` of `(1 / 4) * ∑ w, |p_M w - q_M w|` has square at
most `(9 * L ^ 2 + 3) / (4 * n)`. -/
theorem bhm_set_l1_bias_sq_le {n m : ℕ} (hm : 1 ≤ m) (hmn : 2 * m ≤ n)
    (A : Finset (BitString (2 * n))) (hA : A.Nonempty)
    (hL : 3 * Real.log (𝔼 x, (A : Set (BitString (2 * n))).indicator
        (1 : BitString (2 * n) → ℝ) x)⁻¹ ≤ Real.sqrt n) :
    ((Fintype.card (PartialMatching n m) : ℝ)⁻¹ *
      ∑ M : PartialMatching n m, (1 / 4 : ℝ) * ∑ w : BitString m,
        |((A.filter fun x => M.parityVec x = w).card : ℝ) / A.card -
          ((A.filter fun x => M.parityVec x = fun r => !w r).card : ℝ) / A.card|) ^ 2 ≤
      (9 * Real.log (𝔼 x, (A : Set (BitString (2 * n))).indicator
            (1 : BitString (2 * n) → ℝ) x)⁻¹ ^ 2 + 3) / (4 * n) := by
  classical
  set α := 𝔼 x, (A : Set (BitString (2 * n))).indicator (1 : BitString (2 * n) → ℝ) x
  set L := Real.log α⁻¹
  have hmn' : m ≤ n := by omega
  have hcardM_pos : (0 : ℝ) < Fintype.card (PartialMatching n m) := by
    exact_mod_cast card_partialMatching_pos hmn'
  have hα_eq : α = (A.card : ℝ) / (2 ^ (2 * n) : ℝ) := expect_indicator_finset_eq A
  have hα_pos : 0 < α := by
    rw [hα_eq]
    have hApos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
    positivity
  have hα_le_one : α ≤ 1 := by
    rw [hα_eq]
    refine (div_le_one (by positivity)).mpr ?_
    have hcard : A.card ≤ 2 ^ (2 * n) := by
      have := card_le_univ A
      simpa [Fintype.card_fin, Fintype.card_bool] using this
    exact_mod_cast hcard
  have hL_nonneg : 0 ≤ L := Real.log_nonneg ((one_le_inv₀ hα_pos).mpr hα_le_one)
  let β : PartialMatching n m → ℝ := fun M =>
    (1 / 4 : ℝ) * ∑ w : BitString m,
      |((A.filter fun x => M.parityVec x = w).card : ℝ) / A.card -
        ((A.filter fun x => M.parityVec x = fun r => !w r).card : ℝ) / A.card|
  have hcsM : ((Fintype.card (PartialMatching n m) : ℝ)⁻¹ * ∑ M, β M) ^ 2 ≤
      (Fintype.card (PartialMatching n m) : ℝ)⁻¹ * ∑ M, β M ^ 2 := by
    rw [mul_pow, inv_pow, ← div_eq_inv_mul, ← div_eq_inv_mul,
      div_le_div_iff₀ (sq_pos_of_pos hcardM_pos) hcardM_pos]
    have hsq := sq_sum_le_card_mul_sum_sq
      (s := (Finset.univ : Finset (PartialMatching n m))) (f := β)
    simp only [card_univ] at hsq
    nlinarith
  have havg :
      (Fintype.card (PartialMatching n m) : ℝ)⁻¹ * ∑ M, β M ^ 2 ≤
      (4 * α ^ 2)⁻¹ * ∑ k ∈ Icc 1 m,
        ((Nat.choose m k : ℝ) / (Nat.choose (2 * n) (2 * k) : ℝ)) *
          BitString.levelWeight (2 * k) ((A : Set (BitString (2 * n))).indicator 1) := by
    have hsum_le :
        (Fintype.card (PartialMatching n m) : ℝ)⁻¹ * ∑ M, β M ^ 2 ≤
        (4 * α ^ 2)⁻¹ * ((Fintype.card (PartialMatching n m) : ℝ)⁻¹ *
          ∑ M : PartialMatching n m, ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) => 1 ≤ #T),
            BitString.fourierCoeff ((A : Set (BitString (2 * n))).indicator 1)
              (M.edgeVertices T) ^ 2) := by
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Finset.mul_sum]
      refine sum_le_sum fun M _ => ?_
      refine (bhm_single_matching_l1_sq_le A hA M).trans ?_
      refine mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg
          (f := fun T : Finset (Fin m) =>
            BitString.fourierCoeff ((A : Set (BitString (2 * n))).indicator 1)
              (M.edgeVertices T) ^ 2)
          (fun T hT => ?_) (fun _ _ _ => sq_nonneg _)) (by positivity)
      simp only [mem_filter, mem_univ, true_and] at hT ⊢
      obtain ⟨j, hj⟩ := hT
      omega
    refine hsum_le.trans_eq ?_
    congr 1
    have hM_decomp (M : PartialMatching n m) :
        (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) => 1 ≤ #T),
          BitString.fourierCoeff ((A : Set (BitString (2 * n))).indicator 1)
            (M.edgeVertices T) ^ 2) =
        ∑ k ∈ Icc 1 m, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (2 * n)) => #S = 2 * k),
          if (∃ T, M.edgeVertices T = S) then
            BitString.fourierCoeff ((A : Set (BitString (2 * n))).indicator 1) S ^ 2
          else 0 := by
      have hpart : (Finset.univ.filter fun T : Finset (Fin m) => 1 ≤ #T) =
          (Icc 1 m).biUnion (fun k => Finset.univ.filter fun T : Finset (Fin m) => #T = k) := by
        ext T
        simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_Icc]
        constructor
        · intro h1
          exact ⟨#T, ⟨h1, (card_le_univ T).trans_eq (Fintype.card_fin m)⟩, rfl⟩
        · rintro ⟨k, ⟨h1, _⟩, rfl⟩
          exact h1
      have hdisj : Set.PairwiseDisjoint (Icc 1 m : Set ℕ)
          (fun k => Finset.univ.filter fun T : Finset (Fin m) => #T = k) := by
        intro k₁ _ k₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro T h1 h2
        exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      rw [hpart, sum_biUnion hdisj]
      refine sum_congr rfl fun k _ => ?_
      rw [← sum_filter]
      have hfilt :
          ((Finset.univ.filter fun S : Finset (Fin (2 * n)) => #S = 2 * k).filter
            fun S => ∃ T, M.edgeVertices T = S) =
          (Finset.univ.filter fun T : Finset (Fin m) => #T = k).image M.edgeVertices := by
        ext S
        simp only [mem_filter, mem_univ, true_and, mem_image]
        constructor
        · rintro ⟨hS2k, T, rfl⟩
          have hTk : #T = k := by
            have := M.card_edgeVertices T
            omega
          exact ⟨T, hTk, rfl⟩
        · rintro ⟨T, hTk, rfl⟩
          exact ⟨by rw [M.card_edgeVertices, hTk], T, rfl⟩
      rw [hfilt, sum_image (fun _ _ _ _ h => edgeVertices_injective M h)]
    simp_rw [hM_decomp]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hkm : k ≤ m := (mem_Icc.mp hk).2
    rw [Finset.sum_comm, Finset.mul_sum]
    change ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (2 * n)) => #S = 2 * k), _ =
      ((Nat.choose m k : ℝ) / (Nat.choose (2 * n) (2 * k) : ℝ)) *
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (2 * n)) => #S = 2 * k),
          BitString.fourierCoeff ((A : Set (BitString (2 * n))).indicator 1) S ^ 2
    rw [Finset.mul_sum]
    refine sum_congr rfl fun S hS => ?_
    have hS2k : #S = 2 * k := (mem_filter.mp hS).2
    rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_assoc, ← div_eq_inv_mul,
      prob_exists_edgeVertices_eq hkm hmn' S hS2k]
  have hW_low : ∀ k ∈ Icc 1 m, (k : ℝ) ≤ L →
      BitString.levelWeight (2 * k) ((A : Set (BitString (2 * n))).indicator 1) ≤
        (2 * Real.exp 1 / (2 * k : ℕ) * L) ^ (2 * k) * α ^ 2 := by
    intro k hk hkL
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    have h2k_pos : 0 < 2 * k := by omega
    have h2kL : ((2 * k : ℕ) : ℝ) ≤ 2 * L := by push_cast; linarith
    have hW := BitString.sum_filter_card_le_fourierCoeff_indicator_sq_le_log_pow
      h2k_pos (A : Set (BitString (2 * n))) h2kL
    have hsub : BitString.levelWeight (2 * k) ((A : Set (BitString (2 * n))).indicator 1) ≤
        ∑ S with #S ≤ 2 * k,
          BitString.fourierCoeff ((A : Set (BitString (2 * n))).indicator 1) S ^ 2 := by
      rw [BitString.levelWeight]
      refine sum_le_sum_of_subset_of_nonneg (fun S hS => ?_) (fun _ _ _ => sq_nonneg _)
      simp only [mem_filter, mem_univ, true_and] at hS ⊢
      omega
    exact hsub.trans hW
  have hW_high :
      ∑ k ∈ (Icc 1 m).filter (fun k : ℕ => ¬(k : ℝ) ≤ L),
        BitString.levelWeight (2 * k) ((A : Set (BitString (2 * n))).indicator 1) ≤ α := by
    have hdisj : Set.PairwiseDisjoint
        (((Icc 1 m).filter (fun k : ℕ => ¬(k : ℝ) ≤ L)) : Set ℕ)
        (fun k => Finset.univ.filter fun S : Finset (Fin (2 * n)) => #S = 2 * k) := by
      intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro S h1 h2
      have e1 := (mem_filter.mp h1).2
      have e2 := (mem_filter.mp h2).2
      omega
    dsimp only [α]
    rw [← sum_fourierCoeff_sq_indicator (A : Set (BitString (2 * n)))]
    have heq :
        ∑ k ∈ (Icc 1 m).filter (fun k : ℕ => ¬(k : ℝ) ≤ L),
          BitString.levelWeight (2 * k) ((A : Set (BitString (2 * n))).indicator 1) =
        ∑ S ∈ ((Icc 1 m).filter (fun k : ℕ => ¬(k : ℝ) ≤ L)).biUnion
            (fun k => Finset.univ.filter fun S : Finset (Fin (2 * n)) => #S = 2 * k),
          BitString.fourierCoeff ((A : Set (BitString (2 * n))).indicator 1) S ^ 2 :=
      (sum_biUnion hdisj).symm
    rw [heq]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  exact hcsM.trans (havg.trans (bhm_levelWeight_sum_le hm hmn hα_pos rfl hL_nonneg hL
    (fun k => BitString.levelWeight (2 * k) ((A : Set (BitString (2 * n))).indicator 1))
    (fun k => BitString.levelWeight_nonneg _ _) hW_low hW_high))

end FourierBounds

end Cslib.Communication
