/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.ParallelRepetition.CoordinateModel
public import CslibFrontier.Probability.CorrelatedSampling.Embeddability

/-!
# The factorization in Holenstein's embedding lemma

The proof of Holenstein's Lemma 6.4 [Holenstein, Lemma 6.4][Holenstein2009] embeds the questions
`(X, Y)` of a game in the questions `(X̃ⁿ, Ỹⁿ)` of its `n`-fold repetition conditioned on the event
`W_C` that strategies `ha` and `hb` win every coordinate in `C`, with `(X̃_j, Ỹ_j) = (X, Y)` at a
free coordinate `j ∉ C`. It does so in two stages, in the coordinate model of
`CslibFrontier/Computability/PCP/ParallelRepetition/CoordinateModel.lean`, where `S` is the variable
`shared j` and every law is an image of `condLaw`.

1. Corollary 5.3 embeds `(X, Y)` in `((X̃_j, S̃), (Ỹ_j, S̃))`, with an error bounded through
   (6.5)–(6.16).
2. Lemma 5.4 embeds `((X̃_j, S̃), (Ỹ_j, S̃))` exactly in `((X̃_j, S̃, X̃ⁿ), (Ỹ_j, S̃, Ỹⁿ))`, and
   Alice and Bob then forget `S̃` [Holenstein, proof of Lemma 6.4, (6.17)–(6.19)][Holenstein2009].

This file proves the second stage and composes it with the first.

Lemma 5.4 needs the conditioned law in the product form (5.5): given `(x_j, s)` and `(y_j, s)`,
Alice's questions `xⁿ` and Bob's questions `yⁿ` are drawn independently, each from a law that
depends on one side only. Holenstein obtains this from the Markov chains (6.18) and (6.19): his
Claim 6.2 gives the chain (6.17) before conditioning, and his Claim 6.3 carries the chains derived
from it to the conditioned law. Here the product form is proved directly from the masses of the
conditioned law (`exists_map_condLaw_apply_eq_mul`): the mass of
`(((x_j, s), (y_j, s)), (xⁿ, yⁿ))` is `c ((x_j, s), (y_j, s)) · f ((x_j, s), xⁿ) ·
g ((y_j, s), yⁿ)`. The mass of the question pairs splits between Alice and Bob for three reasons.

* At each free coordinate `i ≠ j`, `S` reveals one half of the pair, which fixes that half; the
  mass of the pair is then a function of `S` and the other half, which one party holds.
* On `C`, `S` holds the question pairs.
* `W_C` depends only on the questions and answers on `C`, and `S` holds both.

Lemma 5.4 in this product form is `isEmbeddable_map_fst_of_apply_eq_mul`, which gives the exact
embedding (`isEmbeddable_map_condLaw_tuples`). Composing it with an embedding of the first stage,
and forgetting `S`, gives `isEmbeddable_filter_questions_of_shared`. Its premise is an embedding in
the law of `((x_j, y_j), (S, S))` under `W_C`, which Corollary 5.3 (`isEmbeddable_diag_of_dist_le`)
provides. Its conclusion is the premise of strategy extraction,
`TwoProverGame.winProbOn_insert_le`.

## Main results

* `Cslib.PCP.ParallelRepetition.aliceWeight`, `Cslib.PCP.ParallelRepetition.bobWeight`,
  `Cslib.PCP.ParallelRepetition.ite_prod_aliceWeight_ne_top`,
  `Cslib.PCP.ParallelRepetition.ite_prod_bobWeight_ne_top`,
  `Cslib.PCP.ParallelRepetition.sum_ite_reveal_mul_prod`,
  `Cslib.PCP.ParallelRepetition.map_condLaw_with_tuples_apply`,
  `Cslib.PCP.ParallelRepetition.map_condLaw_halves_apply`: shared free-coordinate
  factorization weights, finiteness, bit-sum reduction, and generic product-form factorization used
  here and in `CslibFrontier/Computability/PCP/ParallelRepetition/Projection.lean`.
* `Cslib.PCP.ParallelRepetition.exists_map_condLaw_apply_eq_mul`: the product form (5.5) of the
  conditioned law.
* `Cslib.PCP.ParallelRepetition.isEmbeddable_map_condLaw_tuples`: the exact embedding of the second
  stage.
* `Cslib.PCP.ParallelRepetition.isEmbeddable_filter_questions_of_apply_eq_mul`,
  `Cslib.PCP.ParallelRepetition.isEmbeddable_filter_questions_of_shared`: an embedding of the first
  stage gives an embedding of the questions of `G` in the conditioned repetition, with the same
  error, for an arbitrary factorizing shared observable and for `shared`.

## References

* [T. Holenstein, *Parallel repetition: simplifications and the no-signaling case*][Holenstein2009]
-/

public section

namespace Cslib.PCP.ParallelRepetition

open Finset
open Cslib.Probability.CorrelatedSampling (IsEmbeddable isEmbeddable_map_fst_of_apply_eq_mul)
open scoped ENNReal

variable {X Y A B : Type*}

/-! ### One free coordinate other than `j` -/

section Weights

variable (G : TwoProverGame X Y A B)

open Classical in
/-- Alice's factor at a free coordinate `i ≠ j` whose revealed half is `h`, as a function of her
question there. If `h` is her question `x'`, her question must be `x'`; if `h` is Bob's question
`y'`, the factor is the mass of the pair `(x, y')`. -/
noncomputable def aliceWeight : X ⊕ Y → X → ℝ≥0∞
  | .inl x', x => if x = x' then 1 else 0
  | .inr y', x => G.questions (x, y')

open Classical in
/-- Bob's factor at a free coordinate `i ≠ j` whose revealed half is `h`, as a function of his
question there. -/
noncomputable def bobWeight : X ⊕ Y → Y → ℝ≥0∞
  | .inl x', y => G.questions (x', y)
  | .inr y', y => if y = y' then 1 else 0

@[simp] theorem aliceWeight_inl [DecidableEq X] (x' x : X) :
    aliceWeight G (.inl x') x = if x = x' then 1 else 0 := by
  simp only [aliceWeight]
  split_ifs <;> rfl

@[simp] theorem aliceWeight_inr (y' : Y) (x : X) :
    aliceWeight G (.inr y') x = G.questions (x, y') := by
  rw [aliceWeight]

@[simp] theorem bobWeight_inl (x' : X) (y : Y) :
    bobWeight G (.inl x') y = G.questions (x', y) := by
  rw [bobWeight]

@[simp] theorem bobWeight_inr [DecidableEq Y] (y' y : Y) :
    bobWeight G (.inr y') y = if y = y' then 1 else 0 := by
  simp only [bobWeight]
  split_ifs <;> rfl

theorem aliceWeight_ne_top (h : X ⊕ Y) (x : X) : aliceWeight G h x ≠ ∞ := by
  cases h with
  | inl x' =>
    simp only [aliceWeight]
    split_ifs <;> simp
  | inr y' => exact PMF.apply_ne_top _ _

theorem bobWeight_ne_top (h : X ⊕ Y) (y : Y) : bobWeight G h y ≠ ∞ := by
  cases h with
  | inl x' => exact PMF.apply_ne_top _ _
  | inr y' =>
    simp only [bobWeight]
    split_ifs <;> simp

/-- A masked product of Alice's free-coordinate weights is finite. -/
theorem ite_prod_aliceWeight_ne_top {n : ℕ} {C : Finset (Fin n)} {j : {i // i ∉ C}}
    {p : Prop} [Decidable p] (sh : {i : {i // i ∉ C} // i ≠ j} → X ⊕ Y) (xs : Fin n → X) :
    (if p then ∏ i : {i : {i // i ∉ C} // i ≠ j}, aliceWeight G (sh i) (xs i) else 0) ≠ ∞ := by
  split_ifs
  · exact ENNReal.prod_ne_top fun _ _ => aliceWeight_ne_top G _ _
  · exact ENNReal.zero_ne_top

/-- A masked product of Bob's free-coordinate weights is finite. -/
theorem ite_prod_bobWeight_ne_top {n : ℕ} {C : Finset (Fin n)} {j : {i // i ∉ C}}
    {p : Prop} [Decidable p] (sh : {i : {i // i ∉ C} // i ≠ j} → X ⊕ Y) (ys : Fin n → Y) :
    (if p then ∏ i : {i : {i // i ∉ C} // i ≠ j}, bobWeight G (sh i) (ys i) else 0) ≠ ∞ := by
  split_ifs
  · exact ENNReal.prod_ne_top fun _ _ => bobWeight_ne_top G _ _
  · exact ENNReal.zero_ne_top

open Classical in
/-- At a free coordinate `i ≠ j`, the mass of the pair `p` times the number of bits that reveal the
half `h` of `p` splits into Alice's and Bob's factors. -/
private theorem mul_sum_reveal (h : X ⊕ Y) (p : X × Y) :
    G.questions p * (∑ b : Bool, if h = reveal b p then (1 : ℝ≥0∞) else 0) =
      aliceWeight G h p.1 * bobWeight G h p.2 := by
  obtain ⟨x, y⟩ := p
  rw [mul_comm, Fintype.sum_bool, reveal_true, reveal_false]
  cases h with
  | inl x' =>
    simp only [aliceWeight, bobWeight, Sum.inl.injEq, reduceCtorEq, ite_false, add_zero]
    by_cases hx : x' = x
    · subst hx
      simp
    · simp [hx, Ne.symm hx]
  | inr y' =>
    simp only [aliceWeight, bobWeight, Sum.inr.injEq, reduceCtorEq, ite_false, zero_add]
    by_cases hy : y' = y
    · subst hy
      simp
    · simp [hy, Ne.symm hy]

/-- Summing a question-pair product over free-coordinate bits matching the revealed halves `sh`
outside `C ∪ {j}` factors into the common factor on `C ∪ {j}` and the Alice and Bob weight
products on the remaining free coordinates. -/
theorem sum_ite_reveal_mul_prod {n : ℕ} {C : Finset (Fin n)}
    (j : {i // i ∉ C}) (sh : {i : {i // i ∉ C} // i ≠ j} → X ⊕ Y) (q : Fin n → X × Y)
    (norm : ℝ≥0∞) {p : ({i // i ∉ C} → Bool) → Prop} [DecidablePred p]
    (hp : ∀ d, p d ↔ ∀ i, sh i = reveal (d i) (q i)) :
    (∑ d : {i // i ∉ C} → Bool,
      if p d then (2 ^ #Cᶜ)⁻¹ * (∏ i, G.questions (q i)) * norm else 0) =
      2 * (2 ^ #Cᶜ)⁻¹ * norm * G.questions (q j) * (∏ i : C, G.questions (q i)) *
        (∏ i, aliceWeight G (sh i) (q i).1) * (∏ i, bobWeight G (sh i) (q i).2) := by
  classical
  have hbits (φ : {i : {i // i ∉ C} // i ≠ j} → Bool → ℝ≥0∞) :
      ∑ d : {i // i ∉ C} → Bool, ∏ i, φ i (d i) = 2 * ∏ i, ∑ b, φ i b := by
    rw [Fintype.sum_equiv (Equiv.piSplitAt j fun _ => Bool) (fun d => ∏ i, φ i (d i))
      (fun e => ∏ i, φ i (e.2 i)) fun _ => rfl, Fintype.sum_prod_type]
    dsimp only
    rw [Fintype.prod_sum, Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul,
      Nat.cast_ofNat]
  have hsum (c : ℝ≥0∞) : ∑ d : {i // i ∉ C} → Bool, (if p d then c else 0) =
      2 * (∏ i, ∑ b : Bool, if sh i = reveal b (q i) then 1 else 0) * c := by
    have hcongr : ∑ d : {i // i ∉ C} → Bool, (if p d then c else 0) =
        ∑ d : {i // i ∉ C} → Bool, (if ∀ i, sh i = reveal (d i) (q i) then c else 0) :=
      Finset.sum_congr rfl fun d _ => by simp only [hp d]
    rw [hcongr]
    simp only [← boole_mul _ c, ← Finset.sum_mul, ← Fintype.prod_boole]
    exact congrArg (· * c) (hbits fun i b => if sh i = reveal b (q i) then 1 else 0)
  rw [hsum]
  have hprod : (∏ i, G.questions (q i)) *
      ∏ i : {i : {i // i ∉ C} // i ≠ j}, (∑ b : Bool, if sh i = reveal b (q i) then 1 else 0) =
        (∏ i : C, G.questions (q i)) * G.questions (q j) *
          ((∏ i, aliceWeight G (sh i) (q i).1) * ∏ i, bobWeight G (sh i) (q i).2) := by
    rw [← Finset.prod_mul_prod_compl C, ← Finset.prod_coe_sort C,
      Finset.prod_subtype Cᶜ (fun _ => Finset.mem_compl) fun i => G.questions (q i),
      Fintype.prod_eq_mul_prod_subtype_ne (fun i : {i // i ∉ C} => G.questions (q i)) j,
      ← Finset.prod_mul_distrib, mul_assoc, mul_assoc, ← Finset.prod_mul_distrib, mul_assoc]
    simp only [mul_sum_reveal]
  calc 2 * (∏ i : {i : {i // i ∉ C} // i ≠ j},
          ∑ b : Bool, if sh i = reveal b (q i) then 1 else 0) *
          ((2 ^ #Cᶜ)⁻¹ * (∏ i, G.questions (q i)) * norm)
      = 2 * (2 ^ #Cᶜ)⁻¹ * norm * ((∏ i, G.questions (q i)) *
          ∏ i : {i : {i // i ∉ C} // i ≠ j},
            ∑ b : Bool, if sh i = reveal b (q i) then 1 else 0) := by ring
    _ = _ := by rw [hprod]; ring

end Weights

/-! ### The product form of the conditioned law -/

section Factors

variable {n : ℕ} {C : Finset (Fin n)} {G : TwoProverGame X Y A B}
  {ha : (Fin n → X) → Fin n → A} {hb : (Fin n → Y) → Fin n → B} (j : {i // i ∉ C})
  [Fintype X] [Fintype Y]

/-- Pointwise mass of `condLaw` paired with the separated question tuples `(xs, ys)` and an
arbitrary observable `f`: only the single pair tuple `q` with `(Prod.fst ∘ q, Prod.snd ∘ q) =
(xs, ys)` contributes, leaving a sum over the free-coordinate bits `d`. -/
theorem map_condLaw_with_tuples_apply {Z : Type*} [DecidableEq Z]
    (hC : ∃ q ∈ G.winsOn ha hb C, q ∈ (G.pow n).questions.support)
    (f : Sample X Y C → Z) (z : Z) (q : Fin n → X × Y) :
    ((condLaw G C ha hb hC).map fun ω => (f ω, (Prod.fst ∘ ω.2, Prod.snd ∘ ω.2)))
        (z, (Prod.fst ∘ q, Prod.snd ∘ q)) =
      ∑ d : {i // i ∉ C} → Bool,
        if z = f (d, q) then
          (winsOnPairs G C ha hb).indicator (fun q => (2 ^ #Cᶜ)⁻¹ * ∏ i, G.questions (q i)) q *
            (∑' ω, (winsOnSample G C ha hb).indicator (sampleLaw G C) ω)⁻¹
        else 0 := by
  classical
  have hcond : ∀ d, condLaw G C ha hb hC (d, q) =
      (winsOnPairs G C ha hb).indicator (fun q => (2 ^ #Cᶜ)⁻¹ * ∏ i, G.questions (q i)) q *
        (∑' ω, (winsOnSample G C ha hb).indicator (sampleLaw G C) ω)⁻¹ := fun d => by
    rw [condLaw_apply, Set.indicator_apply, Set.indicator_apply, mem_winsOnSample, sampleLaw_apply]
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Prod.mk.injEq]
  refine (Finset.sum_eq_single_of_mem q (Finset.mem_univ _) fun q' _ hq' => ?_).trans ?_
  · refine Finset.sum_eq_zero fun d _ => ite_eq_right ?_
    rintro ⟨-, hxs, hys⟩
    exact hq' (funext fun i => Prod.ext (congrFun hxs i).symm (congrFun hys i).symm)
  simp only [hcond, and_true]

/-- Generic product-form factorization of `condLaw` for any shared observable `S` carrying the
question pairs on `C` and revealed halves outside `C ∪ {j}`. -/
theorem map_condLaw_halves_apply {σ : Type*} [DecidableEq σ]
    (hC : ∃ q ∈ G.winsOn ha hb C, q ∈ (G.pow n).questions.support)
    (S : Sample X Y C → σ) (qs : σ → C → X × Y)
    (halves : σ → {i : {i // i ∉ C} // i ≠ j} → X ⊕ Y)
    (pC : σ → Prop) (pA : X → σ → (Fin n → X) → Prop) (pB : Y → σ → (Fin n → Y) → Prop)
    [DecidablePred pC] [∀ x s, DecidablePred (pA x s)] [∀ y t, DecidablePred (pB y t)]
    (hiff : ∀ (d : {i // i ∉ C} → Bool) (q : Fin n → X × Y) (x : X) (s : σ) (y : Y),
      (x = (q j).1 ∧ y = (q j).2 ∧ s = S (d, q) ∧ q ∈ winsOnPairs G C ha hb) ↔
        pC s ∧ pA x s (Prod.fst ∘ q) ∧ pB y s (Prod.snd ∘ q) ∧
          ∀ i, halves s i = reveal (d i) (q i))
    (hqs : ∀ (q : Fin n → X × Y) (x : X) (s : σ) (y : Y),
      pC s → pA x s (Prod.fst ∘ q) → pB y s (Prod.snd ∘ q) →
        x = (q j).1 ∧ y = (q j).2 ∧ qs s = fun i : C => q i)
    (x : X) (s : σ) (y : Y) (t : σ) (xs : Fin n → X) (ys : Fin n → Y) :
    ((condLaw G C ha hb hC).map fun ω =>
      ((((ω.2 j).1, S ω), ((ω.2 j).2, S ω)), (Prod.fst ∘ ω.2, Prod.snd ∘ ω.2)))
        (((x, s), (y, t)), (xs, ys)) =
      (if s = t ∧ pC s then
        2 * (2 ^ #Cᶜ)⁻¹ * (∑' ω, (winsOnSample G C ha hb).indicator (sampleLaw G C) ω)⁻¹ *
          G.questions (x, y) * ∏ i : C, G.questions (qs s i) else 0) *
      (if pA x s xs then
        ∏ i : {i : {i // i ∉ C} // i ≠ j}, aliceWeight G (halves s i) (xs i) else 0) *
      (if pB y t ys then
        ∏ i : {i : {i // i ∉ C} // i ≠ j}, bobWeight G (halves t i) (ys i) else 0) := by
  classical
  obtain ⟨q, rfl, rfl⟩ : ∃ q : Fin n → X × Y, Prod.fst ∘ q = xs ∧ Prod.snd ∘ q = ys :=
    ⟨fun i => (xs i, ys i), rfl, rfl⟩
  rw [map_condLaw_with_tuples_apply hC]
  simp only [Prod.mk.injEq, Function.comp_apply]
  by_cases hst : s = t
  swap
  · rw [ite_eq_right (show ¬(s = t ∧ pC s) from fun h => hst h.1), zero_mul, zero_mul]
    refine Finset.sum_eq_zero fun d _ => ite_eq_right ?_
    rintro ⟨⟨-, hs⟩, -, ht⟩
    exact hst (hs.trans ht.symm)
  subst hst
  by_cases hcond : pC s ∧ pA x s (Prod.fst ∘ q) ∧ pB y s (Prod.snd ∘ q)
  swap
  · have hrhs : (if s = s ∧ pC s then
        2 * (2 ^ #Cᶜ)⁻¹ * (∑' ω, (winsOnSample G C ha hb).indicator (sampleLaw G C) ω)⁻¹ *
          G.questions (x, y) * ∏ i : C, G.questions (qs s i) else 0) *
        (if pA x s (Prod.fst ∘ q) then
          ∏ i : {i : {i // i ∉ C} // i ≠ j}, aliceWeight G (halves s i) (q i).1 else 0) *
        (if pB y s (Prod.snd ∘ q) then
          ∏ i : {i : {i // i ∉ C} // i ≠ j}, bobWeight G (halves s i) (q i).2 else 0) = 0 := by
      by_cases h1 : pC s <;> by_cases h2 : pA x s (Prod.fst ∘ q) <;>
        by_cases h3 : pB y s (Prod.snd ∘ q)
      · exact False.elim (hcond ⟨h1, h2, h3⟩)
      all_goals simp [h1, h2, h3]
    rw [hrhs]
    refine Finset.sum_eq_zero fun d _ => ?_
    split_ifs with hmatch
    · by_cases hW : q ∈ winsOnPairs G C ha hb
      · obtain ⟨h1, h2, h3, -⟩ := (hiff d q x s y).mp ⟨hmatch.1.1, hmatch.2.1, hmatch.1.2, hW⟩
        exact False.elim (hcond ⟨h1, h2, h3⟩)
      · rw [Set.indicator_of_notMem hW, zero_mul]
    · rfl
  obtain ⟨hC', hA', hB'⟩ := hcond
  obtain ⟨hx, hy, hqseq⟩ := hqs q x s y hC' hA' hB'
  simp only [hC', hA', hB', hqseq, true_and, ↓reduceIte]
  have hsum : (∑ d : {i // i ∉ C} → Bool,
      if (x = (q j).1 ∧ s = S (d, q)) ∧ y = (q j).2 ∧ s = S (d, q) then
        (winsOnPairs G C ha hb).indicator (fun q => (2 ^ #Cᶜ)⁻¹ * ∏ i, G.questions (q i)) q *
          (∑' ω, (winsOnSample G C ha hb).indicator (sampleLaw G C) ω)⁻¹
      else 0) =
      ∑ d : {i // i ∉ C} → Bool,
        if s = S (d, q) ∧ q ∈ winsOnPairs G C ha hb then
          (2 ^ #Cᶜ)⁻¹ * (∏ i, G.questions (q i)) *
            (∑' ω, (winsOnSample G C ha hb).indicator (sampleLaw G C) ω)⁻¹
        else 0 := by
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hs : s = S (d, q) <;> by_cases hW' : q ∈ winsOnPairs G C ha hb <;>
      simp [hx, hy, hs, hW', Set.indicator_of_mem, Set.indicator_of_notMem]
  rw [hsum, hx, hy, Prod.mk.eta]
  exact sum_ite_reveal_mul_prod G j (halves s) q _ fun d => by
    have h := hiff d q (q j).1 s (q j).2
    simp only [true_and, hx ▸ hA', hy ▸ hB', hC'] at h
    exact h

/-- **The product form (5.5) of the conditioned law** [Holenstein, proof of Lemma 6.4,
(6.17)–(6.19), and (5.5)][Holenstein2009]. Under `W_C`, the mass of
`(((x_j, S), (y_j, S)), (x, y))` factors as
`c ((x_j, S), (y_j, S)) · f ((x_j, S), x) · g ((y_j, S), y)`, where `S = shared j` and `(x, y)`
are the question tuples. So given Alice's view `(x_j, S)` and Bob's view `(y_j, S)`, the tuples `x`
and `y` are independent, and each depends on its own view only: this is Holenstein's pair of Markov
chains (6.18)–(6.19), in the form (5.5) that Lemma 5.4 uses. -/
theorem exists_map_condLaw_apply_eq_mul
    (hC : ∃ q ∈ G.winsOn ha hb C, q ∈ (G.pow n).questions.support) :
    ∃ (c : X × Shared X Y A B C j → Y × Shared X Y A B C j → ℝ≥0∞)
      (f : X × Shared X Y A B C j → (Fin n → X) → ℝ≥0∞)
      (g : Y × Shared X Y A B C j → (Fin n → Y) → ℝ≥0∞),
      (∀ a x, f a x ≠ ∞) ∧ (∀ b y, g b y ≠ ∞) ∧ ∀ a b x y,
        ((condLaw G C ha hb hC).map fun ω =>
          ((((ω.2 j).1, shared ha hb j ω), ((ω.2 j).2, shared ha hb j ω)),
            (Prod.fst ∘ ω.2, Prod.snd ∘ ω.2))) ((a, b), (x, y)) =
          c a b * f a x * g b y := by
  classical
  let pC (s : Shared X Y A B C j) : Prop :=
    ∀ i : C, G.accepts (s.questions i).1 (s.questions i).2 (s.answers i).1 (s.answers i).2
  let pA (x : X) (s : Shared X Y A B C j) (xs : Fin n → X) : Prop :=
    xs j = x ∧ ∀ i : C, (s.questions i).1 = xs i ∧ (s.answers i).1 = ha xs i
  let pB (y : Y) (t : Shared X Y A B C j) (ys : Fin n → Y) : Prop :=
    ys j = y ∧ ∀ i : C, (t.questions i).2 = ys i ∧ (t.answers i).2 = hb ys i
  refine ⟨fun (x, s) (y, t) =>
      if s = t ∧ pC s then
        2 * (2 ^ #Cᶜ)⁻¹ * (∑' ω, (winsOnSample G C ha hb).indicator (sampleLaw G C) ω)⁻¹ *
          G.questions (x, y) * ∏ i : C, G.questions (s.questions i) else 0,
    fun (x, s) xs => if pA x s xs then ∏ i, aliceWeight G (s.halves i) (xs i) else 0,
    fun (y, t) ys => if pB y t ys then ∏ i, bobWeight G (t.halves i) (ys i) else 0,
    fun (_, s) xs => ite_prod_aliceWeight_ne_top G s.halves xs,
    fun (_, t) ys => ite_prod_bobWeight_ne_top G t.halves ys, ?_⟩
  rintro ⟨x, s⟩ ⟨y, t⟩ xs ys
  refine map_condLaw_halves_apply j hC (shared ha hb j) Shared.questions Shared.halves pC pA pB
    (fun d q x' s' y' => ?_) (fun q x' s' y' _ hA' hB' => ?_) x s y t xs ys
  · rcases s' with ⟨sq, sh, sa⟩
    constructor
    · rintro ⟨rfl, rfl, hs, hW⟩
      simp only [shared, revealed, Shared.ofRevealed, Shared.mk.injEq] at hs
      obtain ⟨rfl, rfl, rfl⟩ := hs
      exact ⟨fun i => (mem_winsOnPairs G C ha hb q).mp hW i i.property,
        ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩, ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩, fun _ => rfl⟩
    · rintro ⟨hC', ⟨hx, hAC⟩, ⟨hy, hBC⟩, hsh⟩
      have hsq : sq = fun i : C => q i := funext fun i => Prod.ext (hAC i).1 (hBC i).1
      have hsa : sa = answers C ha hb q := funext fun i => Prod.ext (hAC i).2 (hBC i).2
      subst hsq hsa
      refine ⟨hx.symm, hy.symm, ?_, (mem_winsOnPairs G C ha hb q).mpr fun i hi => hC' ⟨i, hi⟩⟩
      simp only [shared, revealed, Shared.ofRevealed, Shared.mk.injEq, true_and, and_true]
      exact funext hsh
  · exact ⟨hA'.1.symm, hB'.1.symm, funext fun i => Prod.ext (hA'.2 i).1 (hB'.2 i).1⟩

/-- **The second stage of Holenstein's embedding** [Holenstein, proof of Lemma 6.4, (6.17)–(6.19)
and Lemma 5.4][Holenstein2009]. Under `W_C`, the law of `((x_j, S), (y_j, S))` embeds exactly in
the law of `(((x_j, S), (y_j, S)), (x, y))`, where `S = shared j` and `(x, y)` are the question
tuples: from Alice's view `(x_j, S)` and Bob's view `(y_j, S)`, the parties sample `x` and `y`
locally. The input law is the law of `((x_j, y_j), (S, S))`, the output of the first stage,
regrouped as `IsEmbeddable.trans` requires; after `rw [PMF.map_comp]`, it is the second premise of
`IsEmbeddable.trans` for that output. -/
theorem isEmbeddable_map_condLaw_tuples [Fintype A] [Fintype B]
    (hC : ∃ q ∈ G.winsOn ha hb C, q ∈ (G.pow n).questions.support) :
    IsEmbeddable
      ((condLaw G C ha hb hC).map fun ω =>
        (((ω.2 j).1, shared ha hb j ω), ((ω.2 j).2, shared ha hb j ω)))
      ((condLaw G C ha hb hC).map fun ω =>
        ((((ω.2 j).1, shared ha hb j ω), ((ω.2 j).2, shared ha hb j ω)),
          (Prod.fst ∘ ω.2, Prod.snd ∘ ω.2)))
      0 := by
  obtain ⟨c, f, g, hf, hg, hJ⟩ := exists_map_condLaw_apply_eq_mul j hC
  have h := isEmbeddable_map_fst_of_apply_eq_mul _ c f g hf hg hJ
  rw [PMF.map_comp] at h
  exact h

/-- **Second stage and composition for an arbitrary shared observable**
[Holenstein, proof of Lemma 6.4, (6.17)–(6.19) and Lemma 5.4][Holenstein2009]:
if under `W_C` the joint law of `(((x_j, S), (y_j, S)), (x, y))` factors in the product form (5.5),
then any embedding of `P₀` in `((x_j, y_j), (S, S))` composes with Lemma 5.4 and forgetting `S` to
yield an embedding of `P₀` in the conditioned repetition questions `((x_j, y_j), (x, y))` with the
same error `ε`. -/
theorem isEmbeddable_filter_questions_of_apply_eq_mul {σ : Type*} [Fintype σ]
    (hC : ∃ q ∈ G.winsOn ha hb C, q ∈ (G.pow n).questions.support)
    (S : Sample X Y C → σ) (c : X × σ → Y × σ → ℝ≥0∞)
    (f : X × σ → (Fin n → X) → ℝ≥0∞) (g : Y × σ → (Fin n → Y) → ℝ≥0∞)
    (hf : ∀ a x, f a x ≠ ∞) (hg : ∀ b y, g b y ≠ ∞)
    (hJ : ∀ a b x y,
      ((condLaw G C ha hb hC).map fun ω =>
        ((((ω.2 j).1, S ω), ((ω.2 j).2, S ω)), (Prod.fst ∘ ω.2, Prod.snd ∘ ω.2)))
        ((a, b), (x, y)) = c a b * f a x * g b y)
    {P₀ : PMF (X × Y)} {ε : ℝ}
    (h : IsEmbeddable P₀ ((condLaw G C ha hb hC).map fun ω => (ω.2 j, (S ω, S ω))) ε) :
    IsEmbeddable P₀
      (((G.pow n).questions.filter (G.winsOn ha hb C) hC).map fun (x, y) => ((x j, y j), (x, y)))
      ε := by
  have h₂ : IsEmbeddable (((condLaw G C ha hb hC).map fun ω =>
      (ω.2 j, (S ω, S ω))).map fun ((x, y), (s, t)) => ((x, s), (y, t)))
      ((condLaw G C ha hb hC).map fun ω =>
        ((((ω.2 j).1, S ω), ((ω.2 j).2, S ω)), (Prod.fst ∘ ω.2, Prod.snd ∘ ω.2))) 0 := by
    have hraw := isEmbeddable_map_fst_of_apply_eq_mul _ c f g hf hg hJ
    rw [PMF.map_comp] at hraw ⊢
    exact hraw
  have h₃ := (h.trans h₂).map (fun (_ : X) (su : σ × (Fin n → X)) => su.2)
    (fun (_ : Y) (tv : σ × (Fin n → Y)) => tv.2)
  rw [add_zero] at h₃
  convert h₃ using 2
  rw [← map_condLaw_questions hC]
  simp only [PMF.map_comp]
  rfl

/-- **The two stages of Holenstein's embedding, composed** [Holenstein, proof of
Lemma 6.4][Holenstein2009]. Let `S = shared j`. If a law `P₀` embeds with error `ε` in the law of
`((x_j, y_j), (S, S))` under `W_C`, as Corollary 5.3 (`isEmbeddable_diag_of_dist_le`) provides, then
`P₀` embeds with error `ε` in the questions `(x, y)` of the repetition conditioned on `W_C`, with
`(x_j, y_j)` as the input coordinate. This is the premise of strategy extraction
(`TwoProverGame.winProbOn_insert_le`). -/
theorem isEmbeddable_filter_questions_of_shared [Fintype A] [Fintype B]
    (hC : ∃ q ∈ G.winsOn ha hb C, q ∈ (G.pow n).questions.support) {P₀ : PMF (X × Y)} {ε : ℝ}
    (h : IsEmbeddable P₀
      ((condLaw G C ha hb hC).map fun ω => (ω.2 j, (shared ha hb j ω, shared ha hb j ω))) ε) :
    IsEmbeddable P₀
      (((G.pow n).questions.filter (G.winsOn ha hb C) hC).map fun (x, y) => ((x j, y j), (x, y)))
      ε := by
  obtain ⟨c, f, g, hf, hg, hJ⟩ := exists_map_condLaw_apply_eq_mul j hC
  exact isEmbeddable_filter_questions_of_apply_eq_mul j hC (shared ha hb j) c f g hf hg hJ h

end Factors

end Cslib.PCP.ParallelRepetition
