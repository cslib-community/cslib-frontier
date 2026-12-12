/-
Copyright (c) 2026 Johannes Bausch, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.HiddenMatching.Defs
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matching-inclusion combinatorics helpers

Provides the orientation bijection `embeddingEquivPartialMatching`, the fixed-subset matching
counting identity `card_partialMatching_edgeVertices_mul_choose_two_pow`, injectivity of
`PartialMatching.edgeVertices`, and the exact product expansion `choose_div_choose_two_mul_eq_prod`
supporting the matching-inclusion bounds in `MatchingFourier`
[GavinskyKempeKerenidisRazDeWolf2007].

## Main results

* `Cslib.Communication.embeddingEquivPartialMatching`: bijection between raw embeddings
  `Fin m × Bool ↪ Fin (2 * n)` and `PartialMatching n m × (Fin m → Bool)`.
* `Cslib.Communication.card_partialMatching_edgeVertices_mul_choose_two_pow`: exact count of
  matchings mapping a fixed `k`-edge subset `T` onto a fixed `2k`-vertex subset `S`.
* `Cslib.Communication.edgeVertices_injective`: `M.edgeVertices` is injective on edge subsets.
* `Cslib.Communication.choose_div_choose_two_mul_eq_prod`: exact product expansion of
  `choose m k / choose (2 * n) (2 * k)`.

## References

* [D. Gavinsky, J. Kempe, I. Kerenidis, R. Raz, R. de Wolf, *Exponential Separations for One-Way
  Quantum Communication Complexity, with Applications to Cryptography*]
  [GavinskyKempeKerenidisRazDeWolf2007]
-/

public section

namespace Cslib.Communication

open Finset
open scoped BigOperators

/-! ### 1. Cardinality of `PartialMatching n m` and edge-orientation bijection -/

section MatchingCount

private theorem embedding_flip_injective {n m : ℕ} (e : Fin m × Bool ↪ Fin (2 * n))
    (flip : Fin m → Bool) :
    Function.Injective (fun p : Fin m × Bool => e (p.fst, p.snd ^^ flip p.fst)) := by
  intro p₁ p₂ h
  rcases Prod.mk.inj (e.injective h) with ⟨hf, hs⟩
  rw [hf] at hs
  have hb : p₁.snd = p₂.snd := by
    cases hb1 : p₁.snd <;> cases hb2 : p₂.snd <;> cases hfl : flip p₂.fst <;> simp_all
  exact Prod.ext hf hb

private theorem embeddingEquivPartialMatching_ordered {n m : ℕ}
    (e : Fin m × Bool ↪ Fin (2 * n)) (r : Fin m) :
    e (r, false ^^ decide (e (r, true) < e (r, false))) <
      e (r, true ^^ decide (e (r, true) < e (r, false))) := by
  by_cases hlt : e (r, true) < e (r, false)
  · simp only [hlt, decide_true, Bool.false_xor, Bool.true_xor, Bool.not_true]
  · simp only [hlt, decide_false, Bool.false_xor, Bool.true_xor, Bool.not_false]
    have hne : e (r, false) ≠ e (r, true) := fun h =>
      Bool.false_ne_true (congrArg Prod.snd (e.injective h))
    exact lt_of_le_of_ne (not_lt.mp hlt) hne

private abbrev embeddingFlip {n m : ℕ} (e : Fin m × Bool ↪ Fin (2 * n))
    (flip : Fin m → Bool) : Fin m × Bool ↪ Fin (2 * n) :=
  ⟨fun p => e (p.fst, p.snd ^^ flip p.fst), embedding_flip_injective e flip⟩

private theorem embeddingEquivPartialMatching_left_inv {n m : ℕ}
    (e : Fin m × Bool ↪ Fin (2 * n)) :
    let flip : Fin m → Bool := fun r => decide (e (r, true) < e (r, false))
    embeddingFlip (embeddingFlip e flip) flip = e := by
  refine Function.Embedding.ext fun ⟨r, b⟩ => ?_
  change e (r, (b ^^ decide (e (r, true) < e (r, false))) ^^
    decide (e (r, true) < e (r, false))) = e (r, b)
  rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

private theorem embeddingEquivPartialMatching_right_inv {n m : ℕ}
    (p : PartialMatching n m × (Fin m → Bool)) :
    let e := embeddingFlip p.fst.embed p.snd
    let flip : Fin m → Bool := fun r => decide (e (r, true) < e (r, false))
    (⟨embeddingFlip e flip, embeddingEquivPartialMatching_ordered e⟩, flip) = p := by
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

/-- Every embedding `Fin m × Bool ↪ Fin (2 * n)` uniquely decomposes into a canonically oriented
`PartialMatching n m` and a per-edge orientation flip vector `Fin m → Bool`. -/
def embeddingEquivPartialMatching (n m : ℕ) :
    (Fin m × Bool ↪ Fin (2 * n)) ≃ PartialMatching n m × (Fin m → Bool) where
  toFun e :=
    let flip : Fin m → Bool := fun r => decide (e (r, true) < e (r, false))
    let M : PartialMatching n m :=
      { embed := embeddingFlip e flip
        ordered := embeddingEquivPartialMatching_ordered e }
    (M, flip)
  invFun p := embeddingFlip p.fst.embed p.snd
  left_inv := embeddingEquivPartialMatching_left_inv
  right_inv := embeddingEquivPartialMatching_right_inv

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
private theorem card_filter_embEdgeVertices_eq {n m k : ℕ}
    (T : Finset (Fin m)) (hT : #T = k) (S : Finset (Fin (2 * n))) (hS : #S = 2 * k) :
    #(Finset.univ.filter fun e : Fin m × Bool ↪ Fin (2 * n) => embEdgeVertices e T = S) =
      (2 * k).factorial * (2 * n - 2 * k).descFactorial (2 * m - 2 * k) := by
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
`|S| = 2k`, expressed in raw descending-factorial form. -/
theorem card_partialMatching_edgeVertices_mul_choose_two_pow {n m k : ℕ} (hmn : m ≤ n)
    (T : Finset (Fin m)) (hT : #T = k) (S : Finset (Fin (2 * n))) (hS : #S = 2 * k) :
    #(Finset.univ.filter fun M : PartialMatching n m => M.edgeVertices T = S) *
      Nat.choose (2 * n) (2 * k) * 2 ^ m = (2 * n).descFactorial (2 * m) := by
  have hkm : k ≤ m := by
    have : #T ≤ Fintype.card (Fin m) := card_le_univ T
    rw [hT, Fintype.card_fin] at this
    exact this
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
  calc #(Finset.univ.filter fun M : PartialMatching n m => M.edgeVertices T = S) *
        Nat.choose (2 * n) (2 * k) * 2 ^ m
      = Nat.choose (2 * n) (2 * k) *
        (#(Finset.univ.filter fun M : PartialMatching n m => M.edgeVertices T = S) * 2 ^ m) := by
          ring
    _ = Nat.choose (2 * n) (2 * k) *
        #(Finset.univ.filter fun e : Fin m × Bool ↪ Fin (2 * n) => embEdgeVertices e T = S) := by
          rw [hcount]
    _ = (2 * n).descFactorial (2 * m) := by
          rw [card_filter_embEdgeVertices_eq T hT S hS]
          exact choose_mul_fact_mul_descFactorial hkm hmn

/-- `M.edgeVertices` is injective on edge subsets `T : Finset (Fin m)`. -/
theorem edgeVertices_injective {n m : ℕ} (M : PartialMatching n m) :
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

end MatchingCount

/-! ### 2. Exact product formula for `choose m k / choose (2n) (2k)` -/

section RatioBound

/-- Exact product formula for `choose m k / choose (2 * n) (2 * k)`. -/
theorem choose_div_choose_two_mul_eq_prod {n m k : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) :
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

end RatioBound

end Cslib.Communication
