/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Probability.UniversalHash
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Unique-Neighbor Bipartite Expanders, Collision Avoidance, and Online Layered Bipartite Matchers

This module formalizes logarithmic-seed bipartite vertex-expansion, hash-family collision avoidance,
and online layered bipartite matching tools used to prove Muchnik's conditional Kolmogorov
compression theorem [Muchnik][Muchnik2002] (in the combinatorial online-matching formulation of
[Musatov, Romashchenko, and Shen][MusatovRomashchenkoShen2011]):

1. **Collision-avoidance hash families and unique-neighbor bipartite expanders:** Given a hash
   family `h : Seed → U → W`, a seed `s` isolates `x` within a target set `T` (`IsIsolatedIn`) when
   no other element of `T` shares `h s x`. Small-set lossless vertex expansion in the seed-tagged
   bipartite graph (`IsUniqueNeighborExpander`) implies collision avoidance (`IsCollisionAvoiding`)
   by double counting (`two_mul_card_hashNeighborhood_le`), guaranteeing an isolated element in
   every nonempty `T` with `|T| ≤ K` (unlike statistical-distance `(K, ε)`-extractors such as
   `Cslib.Probability.IsExtractor` or
   [Musatov, Romashchenko, and Shen][MusatovRomashchenkoShen2011],
   which instead bound output distance to uniform for sets of size at least `K`). We prove by the
   probabilistic method that unique-neighbor bipartite expanders on `BitString n` with `2 * (n + 4)`
   seeds and output space `Fin (8 * 2 ^ k)` exist for all `n, k` (`exists_isUniqueNeighborExpander`,
   `exists_isCollisionAvoiding`), and bridge two-universal hash families to per-element target-set
   isolation (`IsTwoUniversal.exists_isolatedIn`).
2. **Halving bipartite expanders and online layered bipartite matchers:** A `(K, L)`-halving
   expander (`IsHalvingExpander`) ensures that at most `L` left vertices can have all `D` of their
   neighbors trapped in any right-side set of size at most `K`. Indexing `n`-bit inputs by
   `Fin (2 ^ n)` for computable finite-table manipulation, we establish by elementary finite
   counting that `(2 ^ j, 2 ^ (j - 1))`-halving expanders of left degree `n + 5` and right size
   `4 * 2 ^ j` exist for all `n` and `j ≥ 1` (`exists_isHalvingExpander_fin`), sharpening the
   polynomial-degree layers of [Musatov, Romashchenko, and Shen][MusatovRomashchenkoShen2011] to
   degree `n + 5` and constant blowup `4`. Stacking `k` layers yields a `LayeredMatcher n k` whose
   deterministic greedy online algorithm `onlineLayeredMatch` assigns every element of any
   duplicate-free online stream of length at most `2 ^ k` a unique `(k + 3)`-bit label
   (`encodeMatchedLabel`) and an `O(log n)`-bit edge hint, with online prefix monotonicity
   (`onlineLayeredMatch_mem_of_prefix`, `onlineLayeredMatch_spec`).

## Main definitions

* `Cslib.Kolmogorov.IsIsolatedIn`, `Cslib.Kolmogorov.HasUniqueWitness`,
  `Cslib.Kolmogorov.IsCollisionAvoiding`: target-set isolation and collision avoidance.
* `Cslib.Kolmogorov.hashNeighborhood`, `Cslib.Kolmogorov.IsUniqueNeighborExpander`: seed-tagged
  small-set unique-neighbor bipartite vertex expansion.
* `Cslib.Kolmogorov.IsHalvingExpander`, `Cslib.Kolmogorov.LayeredMatcher`: halving bipartite
  expanders and layered online bipartite matchers.
* `Cslib.Kolmogorov.greedyLayerMatch`, `Cslib.Kolmogorov.MatchedLabel`,
  `Cslib.Kolmogorov.MatchedLabel.castSucc`, `Cslib.Kolmogorov.encodeMatchedLabel`,
  `Cslib.Kolmogorov.onlineLayeredMatch`: deterministic online layered bipartite matching and its
  injective `(k + 3)`-bit label encoding.

## Main results

* `Cslib.Kolmogorov.two_mul_card_hashNeighborhood_le`,
  `Cslib.Kolmogorov.IsUniqueNeighborExpander.isCollisionAvoiding`: lossless expansion implies every
  small target set has a uniquely hashed witness.
* `Cslib.Kolmogorov.exists_isUniqueNeighborExpander`,
  `Cslib.Kolmogorov.exists_isCollisionAvoiding`: probabilistic existence of logarithmic-seed
  unique-neighbor bipartite expanders and collision-avoidance hash families.
* `Cslib.Kolmogorov.IsTwoUniversal.exists_isolatedIn`: target-set isolation for two-universal hash
  families.
* `Cslib.Kolmogorov.exists_isHalvingExpander_fin`, `Cslib.Kolmogorov.exists_layeredMatcher`:
  existence of halving bipartite expanders and layered online bipartite matchers.
* `Cslib.Kolmogorov.greedyLayerMatch_prefix`,
  `Cslib.Kolmogorov.greedyLayerMatch_overflow_length_le`,
  `Cslib.Kolmogorov.encodeMatchedLabel_lt`, `Cslib.Kolmogorov.encodeMatchedLabel_injective`,
  `Cslib.Kolmogorov.MatchedLabel.castSucc_injective`,
  `Cslib.Kolmogorov.onlineLayeredMatch_mem_of_prefix`, `Cslib.Kolmogorov.onlineLayeredMatch_spec`:
  soundness, completeness, label injectivity, and online prefix consistency.

## References

* [A. A. Muchnik, *Conditional complexity and codes*][Muchnik2002]
* [D. Musatov, A. Romashchenko, and A. Shen, *Variations on Muchnik's Conditional Complexity
  Theorem*][MusatovRomashchenkoShen2011]
-/

@[expose] public section

namespace Cslib.Kolmogorov

/-! ### Collision-avoidance hash families and unique-neighbor bipartite expanders -/

/-- Seed `s` uniquely hashes (isolates) `x` within target set `T`: no other element of `T` shares
the hash value `h s x`. -/
def IsIsolatedIn {Seed U W : Type*} (h : Seed → U → W) (T : Finset U) (x : U) (s : Seed) :
    Prop :=
  ∀ z ∈ T, h s z = h s x → z = x

/-- Target set `T` contains at least one element `x` that is uniquely hashed by some seed `s`. -/
def HasUniqueWitness {Seed U W : Type*} (h : Seed → U → W) (T : Finset U) : Prop :=
  ∃ x ∈ T, ∃ s : Seed, IsIsolatedIn h T x s

/-- A hash family `h : Seed → U → W` is **collision-avoiding** for sets of size at most `K` when
every nonempty target set `T` with `|T| ≤ K` has a uniquely hashed witness. -/
def IsCollisionAvoiding {Seed U W : Type*} (h : Seed → U → W) (K : ℕ) : Prop :=
  ∀ T : Finset U, T.Nonempty → T.card ≤ K → HasUniqueWitness h T

/-- The seed-tagged bipartite neighborhood `{(s, h s x) | x ∈ T, s : Seed}` of a target set `T`
under a hash family `h : Seed → U → W`. -/
def hashNeighborhood {Seed U W : Type*} [Fintype Seed] [DecidableEq Seed] [DecidableEq W]
    (h : Seed → U → W) (T : Finset U) : Finset (Seed × W) :=
  (T ×ˢ (Finset.univ : Finset Seed)).image fun p => (p.2, h p.2 p.1)

/-- A hash family `h : Seed → U → W` is a **unique-neighbor bipartite expander** up to size `K`
when every nonempty target set `T` of size at most `K` expands strictly beyond half of its
incident edges in the seed-tagged bipartite graph: `|Seed| * |T| < 2 * |N(T)|`. -/
def IsUniqueNeighborExpander {Seed U W : Type*} [Fintype Seed] [DecidableEq Seed] [DecidableEq W]
    (h : Seed → U → W) (K : ℕ) : Prop :=
  ∀ T : Finset U, T.Nonempty → T.card ≤ K →
    Fintype.card Seed * T.card < 2 * (hashNeighborhood h T).card

open scoped Classical in
/-- **Double-counting bound for unique neighbors:** in the seed-tagged bipartite graph of `h` on
`T`, twice the neighborhood size is at most the total number of incident edges `|Seed| * |T|` plus
the number of isolated `(x, s)` pairs. -/
theorem two_mul_card_hashNeighborhood_le {Seed U W : Type*} [Fintype Seed] [DecidableEq Seed]
    [DecidableEq W] (h : Seed → U → W) (T : Finset U) :
    2 * (hashNeighborhood h T).card ≤
      Fintype.card Seed * T.card +
        ((T ×ˢ (Finset.univ : Finset Seed)).filter
          fun p : U × Seed => IsIsolatedIn h T p.1 p.2).card := by
  classical
  let E : Finset (U × Seed) := T ×ˢ (Finset.univ : Finset Seed)
  let f : U × Seed → Seed × W := fun p => (p.2, h p.2 p.1)
  let N : Finset (Seed × W) := E.image f
  let fiber : Seed × W → Finset (U × Seed) := fun v => E.filter fun p => f p = v
  let S₁ : Finset (Seed × W) := N.filter fun v => (fiber v).card = 1
  let uniq : Finset (U × Seed) := E.filter fun p => IsIsolatedIn h T p.1 p.2
  have hsum_deg : ∑ v ∈ N, (fiber v).card = E.card := by
    simpa [N, fiber] using (Finset.card_eq_sum_card_fiberwise (f := f) (s := E) (t := N)
      fun p hp => Finset.mem_image_of_mem f hp).symm
  have hpoint : ∀ v ∈ N, 2 ≤ (fiber v).card + if v ∈ S₁ then 1 else 0 := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
    have hpos : 1 ≤ (fiber (f p)).card :=
      Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
    by_cases h1 : (fiber (f p)).card = 1
    · have hmem : f p ∈ S₁ := Finset.mem_filter.mpr ⟨hv, h1⟩
      simp [h1, hmem]
    · have hge2 : 2 ≤ (fiber (f p)).card := by omega
      omega
  have h2N : 2 * N.card ≤ E.card + S₁.card := by
    calc 2 * N.card = ∑ _v ∈ N, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ N, ((fiber v).card + if v ∈ S₁ then 1 else 0) := Finset.sum_le_sum hpoint
      _ = (∑ v ∈ N, (fiber v).card) + ∑ v ∈ N, if v ∈ S₁ then 1 else 0 := Finset.sum_add_distrib
      _ = E.card + S₁.card := by
        rw [hsum_deg]
        congr 1
        rw [Finset.sum_ite_mem, Finset.sum_const, smul_eq_mul, mul_one,
          Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
  have hS₁_sub : S₁ ⊆ uniq.image f := by
    intro v hv
    obtain ⟨_, hcard1⟩ := Finset.mem_filter.mp hv
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard1
    have hp_mem : p ∈ fiber v := by rw [hp]; exact Finset.mem_singleton_self p
    obtain ⟨hpE, hfp⟩ := Finset.mem_filter.mp hp_mem
    have hiso : IsIsolatedIn h T p.1 p.2 := by
      intro z hz hhz
      have hz_mem : (z, p.2) ∈ fiber v := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz, Finset.mem_univ _⟩, ?_⟩
        simpa [f, hhz] using hfp
      rw [hp, Finset.mem_singleton] at hz_mem
      exact congrArg Prod.fst hz_mem
    exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpE, hiso⟩, hfp⟩
  have hS₁_le : S₁.card ≤ uniq.card :=
    (Finset.card_le_card hS₁_sub).trans Finset.card_image_le
  have hEcard : E.card = Fintype.card Seed * T.card := by
    simp [E, Finset.card_product, mul_comm]
  have hNeq : N = hashNeighborhood h T := rfl
  have huniq : uniq =
      (T ×ˢ (Finset.univ : Finset Seed)).filter
        fun p : U × Seed => IsIsolatedIn h T p.1 p.2 := by
    congr 1
  rw [← hNeq, ← huniq, ← hEcard]
  omega

/-- Every unique-neighbor bipartite expander is a collision-avoiding hash family: every nonempty
target set of size at most `K` has a uniquely hashed witness. -/
theorem IsUniqueNeighborExpander.isCollisionAvoiding {Seed U W : Type*} [Fintype Seed]
    [DecidableEq Seed] [DecidableEq W] {h : Seed → U → W} {K : ℕ}
    (hexp : IsUniqueNeighborExpander h K) : IsCollisionAvoiding h K := by
  classical
  intro T hTne hTcard
  have h1 := hexp T hTne hTcard
  have h2 := two_mul_card_hashNeighborhood_le h T
  have hpos : 0 < ((T ×ˢ (Finset.univ : Finset Seed)).filter
      fun p : U × Seed => IsIsolatedIn h T p.1 p.2).card := by omega
  obtain ⟨⟨x, s⟩, hxs⟩ := Finset.card_pos.mp hpos
  obtain ⟨hmem, hiso⟩ := Finset.mem_filter.mp hxs
  exact ⟨x, (Finset.mem_product.mp hmem).1, s, hiso⟩

/-- **Two-universal hashing isolates every member of a small target set:** for any two-universal
hash family with `|T| ≤ |Output|`, every element `x ∈ T` admits a seed isolating it inside `T`. -/
theorem IsTwoUniversal.exists_isolatedIn {Seed Input Output : Type*} [Finite Seed]
    [Fintype Output] {seed : PMF Seed} {hash : Seed → Input → Output}
    (hhash : Cslib.Probability.IsTwoUniversal seed hash) {T : Finset Input} {x : Input}
    (hx : x ∈ T) (hcard : T.card ≤ Fintype.card Output) :
    ∃ s : Seed, IsIsolatedIn hash T x s := by
  classical
  have := Fintype.ofFinite Seed
  by_contra hno
  unfold IsIsolatedIn at hno
  push Not at hno
  have hall : ∀ s : Seed, ∃ z ∈ T, z ≠ x ∧ hash s z = hash s x := by
    intro s
    obtain ⟨z, hz, heq, hne⟩ := hno s
    exact ⟨z, hz, hne, heq⟩
  have hsum : (∑ s : Seed,
      if ∃ z ∈ T, z ≠ x ∧ hash s z = hash s x then (seed s).toReal else 0) = 1 := by
    simp only [hall, ↓reduceIte]
    exact Cslib.Probability.PMF.sum_toReal seed
  have hbound := hhash.collision_with_set_le T x
  rw [hsum] at hbound
  have herase : (T.erase x).card < Fintype.card Output := by
    have hpos : 0 < T.card := Finset.card_pos.mpr ⟨x, hx⟩
    rw [Finset.card_erase_of_mem hx]
    omega
  have hout_pos : (0 : ℝ) < Fintype.card Output := by cast_linarith
  have hlt : ((T.erase x).card : ℝ) / Fintype.card Output < 1 :=
    (div_lt_one hout_pos).mpr (by cast_linarith)
  linarith

/-! ### Probabilistic existence of logarithmic-seed unique-neighbor bipartite expanders -/

private theorem sum_inv_two_pow_Icc_lt_one (m : ℕ) :
    ∑ a ∈ Finset.Icc 1 m, ((1 : ℝ) / 2) ^ a < 1 := by
  have hsum_eq : ∀ k : ℕ, ∑ a ∈ Finset.Icc 1 k, ((1 : ℝ) / 2) ^ a = 1 - ((1 : ℝ) / 2) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [Finset.sum_Icc_succ_top (by omega), ihk]
      ring
  rw [hsum_eq m]
  have hpos : (0 : ℝ) < ((1 : ℝ) / 2) ^ m := by positivity
  linarith

private theorem card_filter_maps_into_box {U : Type*} [Fintype U] [DecidableEq U]
    {D M : ℕ} (T : Finset U) (B : Finset (Fin D × Fin M)) :
    (Finset.univ.filter fun h : Fin D → U → Fin M =>
      ∀ x ∈ T, ∀ s : Fin D, (s, h s x) ∈ B).card =
      (∏ s : Fin D, (Finset.univ.filter fun w : Fin M => (s, w) ∈ B).card) ^ T.card *
        M ^ (D * (Fintype.card U - T.card)) := by
  classical
  let Bslice : Fin D → Finset (Fin M) := fun s => Finset.univ.filter fun w : Fin M => (s, w) ∈ B
  let LHS := {h : Fin D → U → Fin M // ∀ x ∈ T, ∀ s : Fin D, (s, h s x) ∈ B}
  let RHS := ((s : Fin D) → (x : {u : U // u ∈ T}) → {w : Fin M // w ∈ Bslice s}) ×
    ((s : Fin D) → (x : {u : U // u ∉ T}) → Fin M)
  let e : LHS ≃ RHS :=
    { toFun := fun ⟨h, hh⟩ =>
        (fun s x => ⟨h s x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh x.val x.property s⟩⟩,
          fun s x => h s x.val)
      invFun := fun ⟨f₁, f₂⟩ =>
        ⟨fun s u => if hu : u ∈ T then (f₁ s ⟨u, hu⟩).val else f₂ s ⟨u, hu⟩,
          fun x hx s => by
            simp only [hx, ↓reduceDIte]
            exact (Finset.mem_filter.mp (f₁ s ⟨x, hx⟩).property).2⟩
      left_inv := fun ⟨h, _⟩ => by
        apply Subtype.ext
        funext s u
        by_cases hu : u ∈ T <;> simp [hu]
      right_inv := fun ⟨f₁, f₂⟩ => by
        ext s x
        · simp [x.property]
        · simp [x.property] }
  have hcard_lhs : (Finset.univ.filter fun h : Fin D → U → Fin M =>
      ∀ x ∈ T, ∀ s : Fin D, (s, h s x) ∈ B).card = Fintype.card LHS := by
    rw [Fintype.card_subtype]
  rw [hcard_lhs, Fintype.card_congr e]
  simp only [RHS, Fintype.card_prod, Fintype.card_pi, Fintype.card_coe, Fintype.card_fin]
  congr 1
  · simp only [Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← Finset.prod_pow, Bslice]
  · simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← pow_mul]
    congr 1
    have hcomp : Fintype.card {u : U // u ∉ T} = Fintype.card U - T.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    rw [hcomp, mul_comm]

private theorem sum_card_slice_eq {D M : ℕ} (B : Finset (Fin D × Fin M)) :
    ∑ s : Fin D, (Finset.univ.filter fun w : Fin M => (s, w) ∈ B).card = B.card := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := B)
    (t := (Finset.univ : Finset (Fin D))) (fun _ _ => Finset.mem_univ _)
  rw [h]
  refine Finset.sum_congr rfl fun s _ => ?_
  refine Finset.card_bij (fun w _ => (s, w)) ?_ ?_ ?_
  · intro w hw
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).2, rfl⟩
  · intro w₁ _ w₂ _ heq
    exact (Prod.mk.inj heq).2
  · intro p hp
    rcases p with ⟨s', w⟩
    obtain ⟨hpB, hp1⟩ := Finset.mem_filter.mp hp
    simp only at hp1
    subst hp1
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpB⟩, rfl⟩

private theorem prod_nat_le_div_pow {D : ℕ} (hD : 0 < D) (b : Fin D → ℕ) {S : ℕ}
    (hsum : ∑ s : Fin D, b s = S) :
    (∏ s : Fin D, (b s : ℝ)) ≤ ((S : ℝ) / D) ^ D := by
  have hDreal : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hw_sum : ∑ _s : Fin D, (D : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, hDreal.ne']
  have ham := Real.geom_mean_le_arith_mean_weighted (s := Finset.univ)
    (w := fun _ : Fin D => (D : ℝ)⁻¹) (z := fun s : Fin D => (b s : ℝ))
    (fun _ _ => by positivity) hw_sum (fun _ _ => Nat.cast_nonneg _)
  have hlhs : ∏ s : Fin D, (b s : ℝ) ^ (D : ℝ)⁻¹ =
      (∏ s : Fin D, (b s : ℝ)) ^ (D : ℝ)⁻¹ :=
    (Real.finsetProd_rpow Finset.univ (fun s => (b s : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (D : ℝ)⁻¹)
  have hrhs : ∑ s : Fin D, (D : ℝ)⁻¹ * (b s : ℝ) = (S : ℝ) / D := by
    rw [← Finset.mul_sum, ← Nat.cast_sum, hsum, div_eq_inv_mul]
  rw [hlhs, hrhs] at ham
  have hpow := pow_le_pow_left₀ (by positivity) ham D
  have hcancel : ((∏ s : Fin D, (b s : ℝ)) ^ (D : ℝ)⁻¹) ^ D = ∏ s : Fin D, (b s : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _),
      inv_mul_cancel₀ hDreal.ne', Real.rpow_one]
  rwa [hcancel] at hpow

/-- Real upper bound on the number of hash families `Fin (2 * d) → BitString n → Fin M` sending
every `(s, h s x)` for `x ∈ T` (with `|T| = a ≤ 2 ^ n`) into a prescribed box `B` of size `d * a`,
via slice counting and AM–GM. -/
private theorem card_filter_maps_into_box_le_real {n d M a : ℕ} (hd : 0 < d) (hM : 0 < M)
    (han : a ≤ 2 ^ n) {T : Finset (BitString n)} (hT : T.card = a)
    {B : Finset (Fin (2 * d) × Fin M)} (hB : B.card = d * a) :
    ((Finset.univ.filter fun h : Fin (2 * d) → BitString n → Fin M =>
      ∀ x ∈ T, ∀ s : Fin (2 * d), (s, h s x) ∈ B).card : ℝ) ≤
      (Fintype.card (Fin (2 * d) → BitString n → Fin M) : ℝ) *
        ((a : ℝ) / (2 * M)) ^ (2 * d * a) := by
  classical
  let D := 2 * d
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  rw [card_filter_maps_into_box T B, hT]
  have hprod_le : (∏ s : Fin D,
      ((Finset.univ.filter fun w : Fin M => (s, w) ∈ B).card : ℝ)) ≤ ((a : ℝ) / 2) ^ D := by
    have h1 := prod_nat_le_div_pow (by omega : 0 < D)
      (fun s => (Finset.univ.filter fun w : Fin M => (s, w) ∈ B).card)
      ((sum_card_slice_eq B).trans hB)
    have hdiv : ((d * a : ℕ) : ℝ) / (D : ℝ) = (a : ℝ) / 2 := by
      push_cast [D]
      have hdpos : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
      field_simp [hdpos]
    rwa [hdiv] at h1
  have hcard_bs : Fintype.card (BitString n) = 2 ^ n := by simp
  have hsplit : (Fintype.card (Fin D → BitString n → Fin M) : ℝ) =
      (M : ℝ) ^ (D * a) * (M : ℝ) ^ (D * (2 ^ n - a)) := by
    have hH : Fintype.card (Fin D → BitString n → Fin M) = M ^ (D * 2 ^ n) := by
      simp only [Fintype.card_fun, Fintype.card_fin, hcard_bs, ← pow_mul, mul_comm]
    rw [show (Fintype.card (Fin D → BitString n → Fin M) : ℝ) = (M : ℝ) ^ (D * 2 ^ n) from by
      exact_mod_cast hH, ← pow_add, ← mul_add, Nat.add_sub_of_le han]
  rw [hcard_bs, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_prod, hsplit]
  have h1 : (∏ s : Fin D, ((Finset.univ.filter fun w : Fin M => (s, w) ∈ B).card : ℝ)) ^ a ≤
      (((a : ℝ) / 2) ^ D) ^ a :=
    pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) hprod_le a
  have h2 : (((a : ℝ) / 2) ^ D) ^ a = (M : ℝ) ^ (D * a) * ((a : ℝ) / (2 * M)) ^ (D * a) := by
    rw [← pow_mul, ← mul_pow]; congr 1; field_simp [hMpos.ne']
  calc (∏ s : Fin D, ((Finset.univ.filter fun w : Fin M => (s, w) ∈ B).card : ℝ)) ^ a *
        (M : ℝ) ^ (D * (2 ^ n - a))
      ≤ (((a : ℝ) / 2) ^ D) ^ a * (M : ℝ) ^ (D * (2 ^ n - a)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (M : ℝ) ^ (D * a) * (M : ℝ) ^ (D * (2 ^ n - a)) * ((a : ℝ) / (2 * M)) ^ (D * a) := by
        rw [h2]; ring

/-- Binomial coefficient times collision-probability factor at target size `a ≤ 2 ^ k` is at most
`(1 / 2) ^ a` for `d = n + 4`, `D = 2 * d`, and `M = 8 * 2 ^ k`. -/
private theorem choose_mul_prob_le_half_pow {n k a : ℕ} (hak : a ≤ 2 ^ k) :
    let d := n + 4
    let D := 2 * d
    let M := 8 * 2 ^ k
    ((2 ^ n).choose a : ℝ) * ((D * M).choose (d * a) : ℝ) * ((a : ℝ) / (2 * M)) ^ (D * a) ≤
      ((1 : ℝ) / 2) ^ a := by
  intro d D M
  let r : ℕ := d * a
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hch1 : ((2 ^ n).choose a : ℝ) ≤ ((2 : ℝ) ^ n) ^ a := by
    exact_mod_cast Nat.choose_le_pow (k := a) (n := 2 ^ n)
  have hch2 : ((D * M).choose r : ℝ) ≤ (D * M : ℝ) ^ r / (r.factorial : ℝ) := by
    simpa only [Nat.cast_mul] using (Nat.choose_le_pow_div r (D * M) : ((D * M).choose r : ℝ) ≤ _)
  have hbase : (2 : ℝ) ^ n * (3 * (a : ℝ) / (2 * M)) ^ d ≤ (1 : ℝ) / 2 := by
    have hfrac : 3 * (a : ℝ) / (2 * M) ≤ (1 : ℝ) / 4 := by
      rw [div_le_iff₀ (by positivity)]
      dsimp only [M]
      cast_linarith
    have hcalc : (2 : ℝ) ^ n * ((1 : ℝ) / 4) ^ d ≤ (1 : ℝ) / 2 := by
      have h4 : ((1 : ℝ) / 4) ^ d = ((2 : ℝ) ^ (2 * d))⁻¹ := by
        rw [one_div, inv_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
      rw [h4, show 2 * d = n + (n + 8) by omega, pow_add, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (by positivity : ((2 : ℝ) ^ n) ≠ 0), one_mul, one_div]
      exact inv_anti₀ (by positivity)
        (by simpa using (pow_le_pow_right₀ (by norm_num) (by omega) : (2 : ℝ) ^ 1 ≤ 2 ^ (n + 8)))
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hfrac d)
      (by positivity)).trans hcalc
  have hmid : ((D * M : ℝ) ^ r / (r.factorial : ℝ)) * ((a : ℝ) / (2 * M)) ^ (2 * r) =
      ((r : ℝ) ^ r / (r.factorial : ℝ)) * ((a : ℝ) / (2 * M)) ^ r := by
    have hDM : (D * M : ℝ) * ((a : ℝ) / (2 * M)) = (r : ℝ) := by
      dsimp only [D, r]; push_cast; field_simp [hMpos.ne']
    rw [show 2 * r = r + r by ring, pow_add, div_mul_eq_mul_div, ← mul_assoc, ← mul_pow, hDM,
      div_mul_eq_mul_div]
  rw [show D * a = 2 * r by dsimp only [D, r]; ring]
  calc ((2 ^ n).choose a : ℝ) * ((D * M).choose r : ℝ) * ((a : ℝ) / (2 * M)) ^ (2 * r)
      ≤ ((2 : ℝ) ^ n) ^ a * ((D * M : ℝ) ^ r / (r.factorial : ℝ)) *
          ((a : ℝ) / (2 * M)) ^ (2 * r) := by gcongr
    _ = ((2 : ℝ) ^ n) ^ a *
          (((r : ℝ) ^ r / (r.factorial : ℝ)) * ((a : ℝ) / (2 * M)) ^ r) := by rw [← hmid]; ring
    _ ≤ ((2 : ℝ) ^ n) ^ a * ((3 : ℝ) ^ r * ((a : ℝ) / (2 * M)) ^ r) := by
        gcongr
        refine (Real.pow_div_factorial_le_exp (r : ℝ) (Nat.cast_nonneg r) r).trans ?_
        rw [← Real.exp_one_pow]
        exact pow_le_pow_left₀ (Real.exp_nonneg 1) (by linarith [Real.exp_one_lt_d9]) r
    _ = ((2 : ℝ) ^ n * (3 * (a : ℝ) / (2 * M)) ^ d) ^ a := by
        rw [← mul_pow, mul_div_assoc', show r = d * a from rfl, pow_mul, ← mul_pow]
    _ ≤ ((1 : ℝ) / 2) ^ a := pow_le_pow_left₀ (by positivity) hbase a

/-- **Existence of logarithmic-seed unique-neighbor bipartite expanders:** for every `n` and `k`,
there exists a hash family `h : Fin (2 * (n + 4)) → BitString n → Fin (8 * 2 ^ k)` (seed count
`2 * (n + 4)` of length `O(log n)`, output length `k + 3`) satisfying
`IsUniqueNeighborExpander h (2 ^ k)`, and hence `IsCollisionAvoiding h (2 ^ k)`. Proved by a
first-moment counting and AM–GM bound over all `D`-regular bipartite families with `D = 2 * (n + 4)`
and `M = 8 * 2 ^ k` (this establishes small-set unique-neighbor vertex expansion for `|T| ≤ 2 ^ k`,
not a statistical-distance `(K, ε)`-extractor as in
[Musatov, Romashchenko, and Shen][MusatovRomashchenkoShen2011]). -/
theorem exists_isUniqueNeighborExpander (n k : ℕ) :
    ∃ h : Fin (2 * (n + 4)) → BitString n → Fin (8 * 2 ^ k),
      IsUniqueNeighborExpander h (2 ^ k) := by
  classical
  let d : ℕ := n + 4
  let D : ℕ := 2 * d
  let M : ℕ := 8 * 2 ^ k
  let H := Fin D → BitString n → Fin M
  let Bad : Finset H := Finset.univ.filter fun h => ¬ IsUniqueNeighborExpander h (2 ^ k)
  let BadAt : ℕ → Finset H := fun a =>
    ((Finset.univ : Finset (BitString n)).powersetCard a).biUnion fun T =>
      ((Finset.univ : Finset (Fin D × Fin M)).powersetCard (d * a)).biUnion fun B =>
        Finset.univ.filter fun h : H => ∀ x ∈ T, ∀ s : Fin D, (s, h s x) ∈ B
  have hBad_sub : Bad ⊆ (Finset.Icc 1 (min (2 ^ k) (2 ^ n))).biUnion BadAt := fun h hh => by
    have hnot : ¬ IsUniqueNeighborExpander h (2 ^ k) := (Finset.mem_filter.mp hh).2
    unfold IsUniqueNeighborExpander at hnot; push Not at hnot
    obtain ⟨T, hTne, hTle, hexp⟩ := hnot
    have hN_le : (hashNeighborhood h T).card ≤ d * T.card := by
      have : 2 * (hashNeighborhood h T).card ≤ 2 * (d * T.card) := by
        simpa [D, mul_assoc] using hexp
      omega
    have hda_le : d * T.card ≤ (Finset.univ : Finset (Fin D × Fin M)).card := by
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      exact Nat.mul_le_mul (by omega : d ≤ D) (hTle.trans (by omega))
    obtain ⟨B, hsubB, hBcard⟩ := Finset.exists_superset_card_eq hN_le hda_le
    refine Finset.mem_biUnion.mpr ⟨T.card,
      Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr hTne, le_min hTle (by simpa using T.card_le_univ)⟩,
      Finset.mem_biUnion.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
        Finset.mem_biUnion.mpr ⟨B, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hBcard⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx s => hsubB
            (Finset.mem_image.mpr ⟨(x, s), Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩,
              rfl⟩)⟩⟩⟩⟩
  have hBadAt_le : ∀ a ∈ Finset.Icc 1 (min (2 ^ k) (2 ^ n)),
      ((BadAt a).card : ℝ) ≤ (Fintype.card H : ℝ) * ((1 : ℝ) / 2) ^ a := fun a ha => by
    obtain ⟨_, hamax⟩ := Finset.mem_Icc.mp ha
    have hak : a ≤ 2 ^ k := hamax.trans (min_le_left _ _)
    have han : a ≤ 2 ^ n := hamax.trans (min_le_right _ _)
    have hstep1 : ((BadAt a).card : ℝ) ≤
        ∑ T ∈ (Finset.univ : Finset (BitString n)).powersetCard a,
          ∑ B ∈ (Finset.univ : Finset (Fin D × Fin M)).powersetCard (d * a),
            ((Finset.univ.filter fun h : H =>
              ∀ x ∈ T, ∀ s : Fin D, (s, h s x) ∈ B).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
    have hstep2 := hstep1.trans <| Finset.sum_le_sum fun T hT => Finset.sum_le_sum fun B hB =>
      card_filter_maps_into_box_le_real (by omega : 0 < d) (by positivity : 0 < M) han
        (Finset.mem_powersetCard.mp hT).2 (Finset.mem_powersetCard.mp hB).2
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin] at hstep2
    have hcard_bs : Fintype.card (BitString n) = 2 ^ n := by simp
    rw [hcard_bs] at hstep2
    calc ((BadAt a).card : ℝ)
        ≤ (Fintype.card H : ℝ) * (((2 ^ n).choose a : ℝ) * ((D * M).choose (d * a) : ℝ) *
            ((a : ℝ) / (2 * M)) ^ (D * a)) := hstep2.trans_eq (by dsimp only [H, D]; ring)
      _ ≤ (Fintype.card H : ℝ) * ((1 : ℝ) / 2) ^ a :=
          mul_le_mul_of_nonneg_left (choose_mul_prob_le_half_pow hak) (Nat.cast_nonneg _)
  have hHpos : (0 : ℝ) < (Fintype.card H : ℝ) := by
    have : Nonempty H := ⟨fun _ _ => ⟨0, by positivity⟩⟩
    exact_mod_cast Fintype.card_pos (α := H)
  have hBad_lt : (Bad.card : ℝ) < (Fintype.card H : ℝ) :=
    calc (Bad.card : ℝ)
        ≤ ∑ a ∈ Finset.Icc 1 (min (2 ^ k) (2 ^ n)), ((BadAt a).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hBad_sub).trans Finset.card_biUnion_le
      _ ≤ (Fintype.card H : ℝ) *
            ∑ a ∈ Finset.Icc 1 (min (2 ^ k) (2 ^ n)), ((1 : ℝ) / 2) ^ a := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hBadAt_le
      _ < (Fintype.card H : ℝ) * 1 :=
          mul_lt_mul_of_pos_left (sum_inv_two_pow_Icc_lt_one _) hHpos
      _ = (Fintype.card H : ℝ) := mul_one _
  have hBad_lt_nat : Bad.card < (Finset.univ : Finset H).card := by
    rw [Finset.card_univ]; exact_mod_cast hBad_lt
  obtain ⟨h, _, hhnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hBad_lt_nat
  exact ⟨h, of_not_not fun hfail => hhnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfail⟩)⟩

/-- For every `n` and `k`, there exists a collision-avoiding hash family with `2 * (n + 4)` seeds
and `8 * 2 ^ k` outputs: every nonempty target set of size at most `2 ^ k` has a uniquely hashed
witness. -/
theorem exists_isCollisionAvoiding (n k : ℕ) :
    ∃ h : Fin (2 * (n + 4)) → BitString n → Fin (8 * 2 ^ k),
      IsCollisionAvoiding h (2 ^ k) :=
  let ⟨h, hh⟩ := exists_isUniqueNeighborExpander n k
  ⟨h, hh.isCollisionAvoiding⟩

/-! ### Halving bipartite expanders and online layered bipartite matchers -/

open scoped Classical in
/-- A `D`-regular bipartite graph `h : Fin D → U → W` is a **`(K, L)`-halving expander** if
whenever at most `K` right vertices are occupied (`B.card ≤ K`), at most `L` left vertices have
all `D` of their neighbors trapped inside `B`. -/
def IsHalvingExpander {U W : Type*} [Fintype U] {D : ℕ}
    (h : Fin D → U → W) (K L : ℕ) : Prop :=
  ∀ B : Finset W, B.card ≤ K →
    (Finset.univ.filter fun x : U => ∀ s : Fin D, h s x ∈ B).card ≤ L

/-- Exact count of `D`-regular maps `Fin D → Fin N → Fin M` trapping a subset `A` of size `a`
inside a subset `B` of size `K`. -/
private theorem card_filter_maps_trapped_eq {D N M a K : ℕ}
    {A : Finset (Fin N)} (hA : A.card = a) {B : Finset (Fin M)} (hB : B.card = K) :
    (Finset.univ.filter fun h : Fin D → Fin N → Fin M => ∀ x ∈ A, ∀ s : Fin D, h s x ∈ B).card =
      K ^ (D * a) * M ^ (D * (N - a)) := by
  classical
  let Bbox : Finset (Fin D × Fin M) := (Finset.univ : Finset (Fin D)) ×ˢ B
  have hbox := card_filter_maps_into_box A Bbox
  rw [hA, Fintype.card_fin] at hbox
  have heq : (Finset.univ.filter fun h : Fin D → Fin N → Fin M =>
      ∀ x ∈ A, ∀ s : Fin D, h s x ∈ B).card =
      (∏ s : Fin D, (Finset.univ.filter fun w : Fin M => (s, w) ∈ Bbox).card) ^ a *
        M ^ (D * (N - a)) := by
    rw [← hbox]; congr 1; ext h; simp [Bbox]
  have hslice : ∀ s : Fin D, (Finset.univ.filter fun w : Fin M => (s, w) ∈ Bbox).card = K :=
    fun s => by rw [show (Finset.univ.filter fun w : Fin M => (s, w) ∈ Bbox) = B from by
      ext w; simp [Bbox], hB]
  rw [heq]; simp [hslice, Finset.prod_const, ← pow_mul]

/-- **Elementary counting existence of halving bipartite expanders:** for all `n` and `j ≥ 1`, there
exists a `(2 ^ j, 2 ^ (j - 1))`-halving expander from `Fin (2 ^ n)` to `Fin (4 * 2 ^ j)` of left
degree `n + 5` (sharpening the single-layer online-matching graph of [Muchnik][Muchnik2002] and
[Musatov, Romashchenko, and Shen][MusatovRomashchenkoShen2011] to logarithmic-seed degree `n + 5`
and constant blowup `4` per layer). -/
theorem exists_isHalvingExpander_fin (n j : ℕ) (hj : 1 ≤ j) :
    ∃ h : Fin (n + 5) → Fin (2 ^ n) → Fin (4 * 2 ^ j),
      IsHalvingExpander h (2 ^ j) (2 ^ (j - 1)) := by
  classical
  let D : ℕ := n + 5
  let K : ℕ := 2 ^ j
  let L : ℕ := 2 ^ (j - 1)
  let M : ℕ := 4 * K
  let N : ℕ := 2 ^ n
  by_cases hLN : N ≤ L
  · exact ⟨fun _ _ => ⟨0, by positivity⟩, fun _ _ =>
      (Finset.card_le_univ _).trans (by rw [Fintype.card_fin]; exact hLN)⟩
  · have hL1_le_N : L + 1 ≤ N := by omega
    let H := Fin D → Fin N → Fin M
    let Bad : Finset H := Finset.univ.filter fun h => ¬ IsHalvingExpander h K L
    let BadSet : Finset H :=
      ((Finset.univ : Finset (Fin N)).powersetCard (L + 1)).biUnion fun A =>
        ((Finset.univ : Finset (Fin M)).powersetCard K).biUnion fun B =>
          Finset.univ.filter fun h : H => ∀ x ∈ A, ∀ s : Fin D, h s x ∈ B
    have hBad_sub : Bad ⊆ BadSet := fun h hh => by
      have hnot : ¬ IsHalvingExpander h K L := (Finset.mem_filter.mp hh).2
      unfold IsHalvingExpander at hnot; push Not at hnot
      obtain ⟨B₀, hB₀card, hAgt⟩ := hnot
      obtain ⟨B, hB₀sub, hBcard⟩ := Finset.exists_superset_card_eq hB₀card
        (by rw [Fintype.card_fin]; dsimp [M]; omega)
      obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hAgt)
      refine Finset.mem_biUnion.mpr ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hAcard⟩,
        Finset.mem_biUnion.mpr ⟨B, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hBcard⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx s => ?_⟩⟩⟩
      have hx' : ∀ s : Fin D, h s x ∈ B₀ := by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hAsub hx
      exact hB₀sub (hx' s)
    have hBad_card : Bad.card ≤
        N.choose (L + 1) * M.choose K * (K ^ (D * (L + 1)) * M ^ (D * (N - (L + 1)))) :=
      calc Bad.card
          ≤ ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard (L + 1),
              ∑ B ∈ (Finset.univ : Finset (Fin M)).powersetCard K,
                (Finset.univ.filter fun h : H => ∀ x ∈ A, ∀ s : Fin D, h s x ∈ B).card :=
            (Finset.card_le_card hBad_sub).trans
              (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))
        _ = N.choose (L + 1) * M.choose K * (K ^ (D * (L + 1)) * M ^ (D * (N - (L + 1)))) := by
            rw [Finset.sum_congr rfl fun A hA => Finset.sum_congr rfl fun B hB =>
              card_filter_maps_trapped_eq (Finset.mem_powersetCard.mp hA).2
                (Finset.mem_powersetCard.mp hB).2]
            simp [Finset.sum_const, Finset.card_powersetCard, mul_assoc]
    have hch1 : N.choose (L + 1) ≤ 2 ^ (n * (L + 1)) := by
      have h := Nat.descFactorial_le_pow N (L + 1)
      rw [Nat.descFactorial_eq_factorial_mul_choose] at h
      simpa [N, pow_mul] using (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)).trans h
    have hch2 : M.choose K ≤ 2 ^ (8 * L) := by
      have hM_eq : M = 8 * L := by
        cases j with
        | zero => omega
        | succ j' => dsimp [M, K, L]; rw [pow_succ]; omega
      rw [← hM_eq, ← Nat.sum_range_choose M]
      exact Finset.single_le_sum (f := fun i => M.choose i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by dsimp [M, K]; omega))
    have hcoeff_lt : N.choose (L + 1) * M.choose K < 2 ^ (2 * D * (L + 1)) :=
      ((Nat.mul_le_mul hch1 hch2).trans_eq (pow_add 2 _ _).symm).trans_lt <|
        Nat.pow_lt_pow_right (by omega)
          (by have : 1 ≤ L := Nat.one_le_pow _ _ (by omega); dsimp [D]; nlinarith)
    have hHcard : Fintype.card H =
        2 ^ (2 * D * (L + 1)) * (K ^ (D * (L + 1)) * M ^ (D * (N - (L + 1)))) := by
      have h1 : Fintype.card H = M ^ (D * N) := by simp [H, ← pow_mul, mul_comm]
      rw [h1, show D * N = D * (L + 1) + D * (N - (L + 1)) by
        rw [← mul_add, Nat.add_sub_of_le hL1_le_N], pow_add]
      dsimp [M]; rw [mul_pow, show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul,
        show 2 * (D * (L + 1)) = 2 * D * (L + 1) by ring, mul_assoc]
    have hBad_lt : Bad.card < (Finset.univ : Finset H).card := by
      rw [Finset.card_univ, hHcard]
      exact hBad_card.trans_lt (Nat.mul_lt_mul_of_pos_right hcoeff_lt (by positivity))
    obtain ⟨h, _, hhnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hBad_lt
    exact ⟨h, of_not_not fun hfail => hhnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfail⟩)⟩

/-- Single-step accumulator update for `greedyLayerMatch`: match `x` to its first unoccupied
neighbor `g s x` in `Fin D`, or append `x` to the overflow list if all `D` neighbors are occupied.
-/
def greedyLayerMatchStep {U W : Type*} [DecidableEq W] {D : ℕ}
    (g : Fin D → U → W) (state : List (U × Fin D × W) × List U × List W) (x : U) :
    List (U × Fin D × W) × List U × List W :=
  let (matched, ovf, used) := state
  match (List.finRange D).find? (fun s => decide (g s x ∉ used)) with
  | some s => (matched ++ [(x, s, g s x)], ovf, used ++ [g s x])
  | none => (matched, ovf ++ [x], used)

/-- **Greedy online single-layer matching:** processes an online stream `xs` from left to right,
returning `(matched, overflow)`. -/
def greedyLayerMatch {U W : Type*} [DecidableEq W] {D : ℕ}
    (g : Fin D → U → W) (xs : List U) : List (U × Fin D × W) × List U :=
  let (matched, ovf, _) := xs.foldl (greedyLayerMatchStep g) ([], [], [])
  (matched, ovf)

private theorem greedyLayerMatchStep_prefix {U W : Type*} [DecidableEq W] {D : ℕ}
    (g : Fin D → U → W) (st : List (U × Fin D × W) × List U × List W) (x : U) :
    st.1 <+: (greedyLayerMatchStep g st x).1 ∧
      st.2.1 <+: (greedyLayerMatchStep g st x).2.1 ∧
      st.2.2 <+: (greedyLayerMatchStep g st x).2.2 := by
  unfold greedyLayerMatchStep; dsimp only
  cases (List.finRange D).find? (fun s => decide (g s x ∉ st.2.2)) with
  | none => exact ⟨List.prefix_refl _, List.prefix_append _ _, List.prefix_refl _⟩
  | some s => exact ⟨List.prefix_append _ _, List.prefix_refl _, List.prefix_append _ _⟩

private theorem foldl_greedyLayerMatchStep_prefix {U W : Type*} [DecidableEq W] {D : ℕ}
    (g : Fin D → U → W) (st : List (U × Fin D × W) × List U × List W) (ys : List U) :
    st.1 <+: (ys.foldl (greedyLayerMatchStep g) st).1 ∧
      st.2.1 <+: (ys.foldl (greedyLayerMatchStep g) st).2.1 ∧
      st.2.2 <+: (ys.foldl (greedyLayerMatchStep g) st).2.2 := by
  induction ys generalizing st with
  | nil => exact ⟨List.prefix_refl _, List.prefix_refl _, List.prefix_refl _⟩
  | cons y ys ih =>
    simp only [List.foldl_cons]
    have h1 := greedyLayerMatchStep_prefix g st y
    have h2 := ih (greedyLayerMatchStep g st y)
    exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩

/-- **Online prefix consistency of `greedyLayerMatch`:** extending the input stream extends both
the matched list and the overflow stream by appending at the right. -/
theorem greedyLayerMatch_prefix {U W : Type*} [DecidableEq W] {D : ℕ}
    (g : Fin D → U → W) {xs ys : List U} (hpre : xs <+: ys) :
    (greedyLayerMatch g xs).1 <+: (greedyLayerMatch g ys).1 ∧
      (greedyLayerMatch g xs).2 <+: (greedyLayerMatch g ys).2 := by
  obtain ⟨zs, rfl⟩ := hpre
  simp only [greedyLayerMatch, List.foldl_append]
  have h := foldl_greedyLayerMatchStep_prefix g (xs.foldl (greedyLayerMatchStep g) ([], [], [])) zs
  exact ⟨h.1, h.2.1⟩

private structure GreedyStateInv {U W : Type*} {D : ℕ} (g : Fin D → U → W) (xs : List U)
    (st : List (U × Fin D × W) × List U × List W) : Prop where
  used_eq : st.2.2 = st.1.map fun t => t.2.2
  nodup_right : (st.1.map fun t => t.2.2).Nodup
  edges : ∀ t ∈ st.1, g t.2.1 t.1 = t.2.2
  cover : ∀ x ∈ xs, (∃ s w, (x, s, w) ∈ st.1) ∨ x ∈ st.2.1
  sound_left : ∀ t ∈ st.1, t.1 ∈ xs
  sound_ovf : ∀ x ∈ st.2.1, x ∈ xs
  trapped : ∀ x ∈ st.2.1, ∀ s : Fin D, g s x ∈ st.2.2
  len_sum : st.1.length + st.2.1.length = xs.length
  nodup_ovf : xs.Nodup → st.2.1.Nodup

private theorem greedyLayerMatchStep_inv_some {U W : Type*} {D : ℕ}
    {g : Fin D → U → W} {xs : List U} {st : List (U × Fin D × W) × List U × List W}
    (ih : GreedyStateInv g xs st) {x : U} {s : Fin D} (hnotmem : g s x ∉ st.2.2) :
    GreedyStateInv g (xs ++ [x]) (st.1 ++ [(x, s, g s x)], st.2.1, st.2.2 ++ [g s x]) := by
  refine ⟨by simp [ih.used_eq], ?_, ?_, ?_, ?_,
    fun u hu => List.mem_append_left _ (ih.sound_ovf u hu),
    fun u hu s' => List.mem_append_left _ (ih.trapped u hu s'),
    by simp only [List.length_append, List.length_singleton, Nat.add_right_comm]
       exact congrArg (· + 1) ih.len_sum,
    fun hnd => ih.nodup_ovf (List.nodup_append.mp hnd).1⟩
  · simp only [List.map_append, List.map_cons, List.map_nil, List.nodup_append]
    refine ⟨ih.nodup_right, List.nodup_singleton _, fun w hw _ hw' heq => ?_⟩
    exact hnotmem (ih.used_eq ▸ (List.mem_singleton.mp hw' ▸ heq) ▸ hw)
  · simp only [List.mem_append, List.mem_singleton]
    rintro t (ht | rfl)
    · exact ih.edges t ht
    · rfl
  · simp only [List.mem_append, List.mem_singleton]
    rintro u (hu | rfl)
    · exact (ih.cover u hu).imp (fun ⟨s', w', h⟩ => ⟨s', w', .inl h⟩) id
    · exact .inl ⟨s, g s u, .inr rfl⟩
  · simp only [List.mem_append, List.mem_singleton]
    rintro t (ht | rfl)
    · exact .inl (ih.sound_left t ht)
    · exact .inr rfl

private theorem greedyLayerMatchStep_inv_none {U W : Type*} {D : ℕ}
    {g : Fin D → U → W} {xs : List U} {st : List (U × Fin D × W) × List U × List W}
    (ih : GreedyStateInv g xs st) {x : U} (hall : ∀ s : Fin D, g s x ∈ st.2.2) :
    GreedyStateInv g (xs ++ [x]) (st.1, st.2.1 ++ [x], st.2.2) := by
  refine ⟨ih.used_eq, ih.nodup_right, ih.edges, ?_,
    fun t ht => List.mem_append_left _ (ih.sound_left t ht), ?_, ?_,
    by simp only [List.length_append, List.length_singleton, ← Nat.add_assoc]
       exact congrArg (· + 1) ih.len_sum, ?_⟩
  · simp only [List.mem_append, List.mem_singleton]
    rintro u (hu | rfl)
    · exact (ih.cover u hu).imp id Or.inl
    · exact .inr (.inr rfl)
  · simp only [List.mem_append, List.mem_singleton]
    rintro u (hu | rfl)
    · exact .inl (ih.sound_ovf u hu)
    · exact .inr rfl
  · simp only [List.mem_append, List.mem_singleton]
    rintro u (hu | rfl) s'
    · exact ih.trapped u hu s'
    · exact hall s'
  · intro hnd
    obtain ⟨hnd_xs, _, hdisj⟩ := List.nodup_append.mp hnd
    exact List.nodup_append.mpr ⟨ih.nodup_ovf hnd_xs, List.nodup_singleton _,
      fun u hu v hv h => hdisj u (ih.sound_ovf u hu) v hv h⟩

private theorem greedyLayerMatch_inv {U W : Type*} [DecidableEq W] {D : ℕ}
    (g : Fin D → U → W) (xs : List U) :
    GreedyStateInv g xs (xs.foldl (greedyLayerMatchStep g) ([], [], [])) := by
  induction xs using List.reverseRecOn with
  | nil =>
    exact ⟨rfl, List.nodup_nil, fun _ h => by simp at h, fun _ h => by simp at h,
      fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h, rfl,
      fun _ => List.nodup_nil⟩
  | append_singleton xs x ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := xs.foldl (greedyLayerMatchStep g) ([], [], [])
    unfold greedyLayerMatchStep; dsimp only
    cases hfind : (List.finRange D).find? (fun s => decide (g s x ∉ st.2.2)) with
    | some s => exact greedyLayerMatchStep_inv_some ih (by simpa using List.find?_some hfind)
    | none =>
      exact greedyLayerMatchStep_inv_none ih fun s =>
        by simpa using List.find?_eq_none.mp hfind s (List.mem_finRange s)

/-- **Halving bound on greedy online matching overflow:** if `g` is a `(K, L)`-halving expander
and `xs` is a duplicate-free stream of length at most `K`, then the overflow of `greedyLayerMatch`
is duplicate-free and has length at most `L`. -/
theorem greedyLayerMatch_overflow_length_le {U W : Type*} [Fintype U] [DecidableEq W]
    {D K L : ℕ} {g : Fin D → U → W}
    (hexp : IsHalvingExpander g K L) {xs : List U} (hnd : xs.Nodup) (hlen : xs.length ≤ K) :
    (greedyLayerMatch g xs).2.Nodup ∧ (greedyLayerMatch g xs).2.length ≤ L := by
  classical
  have hinv := greedyLayerMatch_inv g xs
  set st := xs.foldl (greedyLayerMatchStep g) ([], [], [])
  have hovf_nd : st.2.1.Nodup := hinv.nodup_ovf hnd
  refine ⟨hovf_nd, ?_⟩
  let B : Finset W := st.2.2.toFinset
  have hBcard : B.card ≤ K := by
    calc B.card ≤ st.2.2.length := List.toFinset_card_le _
      _ = st.1.length := by rw [hinv.used_eq, List.length_map]
      _ ≤ xs.length := by have := hinv.len_sum; omega
      _ ≤ K := hlen
  have hsub : st.2.1.toFinset ⊆ Finset.univ.filter fun u : U => ∀ s : Fin D, g s u ∈ B := by
    intro u hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s => ?_⟩
    exact List.mem_toFinset.mpr (hinv.trapped u (List.mem_toFinset.mp hu) s)
  calc st.2.1.length = st.2.1.toFinset.card := (List.toFinset_card_of_nodup hovf_nd).symm
    _ ≤ (Finset.univ.filter fun u : U => ∀ s : Fin D, g s u ∈ B).card := Finset.card_le_card hsub
    _ ≤ L := by convert hexp B hBcard

/-- A matched label in a `k`-layer online bipartite matcher: either the single final overflow slot
(`overflow`), or a right vertex `v : Fin (4 * 2 ^ (j.val + 1))` at layer `j : Fin k`. -/
inductive MatchedLabel (k : ℕ) where
  | overflow : MatchedLabel k
  | atLayer (j : Fin k) (v : Fin (4 * 2 ^ (j.val + 1))) : MatchedLabel k
  deriving DecidableEq

/-- Explicit injective encoding of `MatchedLabel k` into `[0, 2 ^ (k + 3))`:
`overflow ↦ 0` and `atLayer j v ↦ 8 * 2 ^ j - 7 + v`. -/
def encodeMatchedLabel {k : ℕ} : MatchedLabel k → ℕ
  | .overflow => 0
  | .atLayer j v => 8 * 2 ^ j.val - 7 + v.val

/-- Every encoded `MatchedLabel k` is strictly less than `2 ^ (k + 3)`, hence fits in `k + 3`
bits. -/
theorem encodeMatchedLabel_lt {k : ℕ} (lbl : MatchedLabel k) :
    encodeMatchedLabel lbl < 2 ^ (k + 3) := by
  cases lbl with
  | overflow =>
    simp [encodeMatchedLabel]
  | atLayer j v =>
    simp only [encodeMatchedLabel]
    have hpow1 : 1 ≤ 2 ^ j.val := Nat.one_le_pow _ _ (by omega)
    have hpow2 : 2 ^ (j.val + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) j.isLt
    have hv : v.val < 4 * 2 ^ (j.val + 1) := v.isLt
    have h2 : 2 ^ (j.val + 1) = 2 * 2 ^ j.val := by rw [pow_succ, mul_comm]
    have hk3 : 2 ^ (k + 3) = 8 * 2 ^ k := by rw [pow_add]; ring
    omega

/-- `encodeMatchedLabel` is injective on `MatchedLabel k`. -/
theorem encodeMatchedLabel_injective {k : ℕ} :
    Function.Injective (encodeMatchedLabel (k := k)) := by
  intro a b hab
  cases a with
  | overflow =>
    cases b with
    | overflow => rfl
    | atLayer j v =>
      simp only [encodeMatchedLabel] at hab
      have h1 : 1 ≤ 2 ^ j.val := Nat.one_le_pow _ _ (by omega)
      omega
  | atLayer j₁ v₁ =>
    cases b with
    | overflow =>
      simp only [encodeMatchedLabel] at hab
      have h1 : 1 ≤ 2 ^ j₁.val := Nat.one_le_pow _ _ (by omega)
      omega
    | atLayer j₂ v₂ =>
      simp only [encodeMatchedLabel] at hab
      have hlt_contra : ∀ (ja jb : Fin k) (va : Fin (4 * 2 ^ (ja.val + 1)))
          (vb : Fin (4 * 2 ^ (jb.val + 1))),
          ja.val < jb.val → 8 * 2 ^ ja.val - 7 + va.val < 8 * 2 ^ jb.val - 7 + vb.val := by
        intro ja jb va vb hlt
        have h1 : 1 ≤ 2 ^ ja.val := Nat.one_le_pow _ _ (by omega)
        have h2 : 2 ^ (ja.val + 1) ≤ 2 ^ jb.val := Nat.pow_le_pow_right (by omega) hlt
        have h3 : 2 ^ (ja.val + 1) = 2 * 2 ^ ja.val := by rw [pow_succ, mul_comm]
        have hva : va.val < 4 * 2 ^ (ja.val + 1) := va.isLt
        omega
      rcases lt_trichotomy j₁.val j₂.val with hlt | heq | hgt
      · exact absurd hab (ne_of_lt (hlt_contra j₁ j₂ v₁ v₂ hlt))
      · have hj : j₁ = j₂ := Fin.ext heq
        subst hj
        have hv : v₁ = v₂ := Fin.ext (by omega)
        subst hv
        rfl
      · exact absurd hab.symm (ne_of_lt (hlt_contra j₂ j₁ v₂ v₁ hgt))

/-- A `k`-layer online bipartite matcher on `Fin (2 ^ n)` with degree `n + 5` per layer, handling
any duplicate-free online stream of up to `2 ^ k` elements. -/
structure LayeredMatcher (n k : ℕ) where
  /-- Layer `j : Fin k` handles streams of size up to `2 ^ (j + 1)` with right space
  `Fin (4 * 2 ^ (j + 1))`. -/
  layer : (j : Fin k) → Fin (n + 5) → Fin (2 ^ n) → Fin (4 * 2 ^ (j.val + 1))
  /-- Each layer `j` satisfies the `(2 ^ (j + 1), 2 ^ j)`-halving expansion property. -/
  isHalving : ∀ j : Fin k, IsHalvingExpander (layer j) (2 ^ (j.val + 1)) (2 ^ j.val)

/-- Existence of a `k`-layer online bipartite matcher on `Fin (2 ^ n)` for all `n, k`. -/
theorem exists_layeredMatcher (n k : ℕ) : Nonempty (LayeredMatcher n k) := by
  classical
  have hex : ∀ j : Fin k,
      ∃ g : Fin (n + 5) → Fin (2 ^ n) → Fin (4 * 2 ^ (j.val + 1)),
        IsHalvingExpander g (2 ^ (j.val + 1)) (2 ^ j.val) :=
    fun j => exists_isHalvingExpander_fin n (j.val + 1) (Nat.succ_pos _)
  choose layer hlayer using hex
  exact ⟨⟨layer, hlayer⟩⟩

/-- Drop the top layer of a `(k + 1)`-layer matcher to obtain a `k`-layer matcher. -/
def LayeredMatcher.tail {n k : ℕ} (G : LayeredMatcher n (k + 1)) : LayeredMatcher n k where
  layer j := G.layer j.castSucc
  isHalving j := G.isHalving j.castSucc

/-- Embed a `MatchedLabel k` into `MatchedLabel (k + 1)` via `Fin.castSucc`. -/
def MatchedLabel.castSucc {k : ℕ} : MatchedLabel k → MatchedLabel (k + 1)
  | .overflow => .overflow
  | .atLayer j v => .atLayer j.castSucc v

/-- Embedding `MatchedLabel k` into `MatchedLabel (k + 1)` via `MatchedLabel.castSucc` is
injective. -/
theorem MatchedLabel.castSucc_injective {k : ℕ} :
    Function.Injective (MatchedLabel.castSucc (k := k)) := by
  intro a b hab
  cases a with
  | overflow =>
    cases b with
    | overflow => rfl
    | atLayer _ _ => simp [MatchedLabel.castSucc] at hab
  | atLayer j₁ v₁ =>
    cases b with
    | overflow => simp [MatchedLabel.castSucc] at hab
    | atLayer j₂ v₂ =>
      simp only [MatchedLabel.castSucc, MatchedLabel.atLayer.injEq] at hab
      cases Fin.castSucc_inj.mp hab.1
      exact congrArg (MatchedLabel.atLayer j₁) (eq_of_heq hab.2)

/-- **Deterministic online greedy layered matching:** given a `LayeredMatcher n k` and an online
stream `xs : List (Fin (2 ^ n))`, returns triples `(x, hint, lbl)` assigning each `x` a matched
label and its `O(log n)`-bit edge hint `(layer, seed)`. -/
def onlineLayeredMatch {n : ℕ} :
    {k : ℕ} → LayeredMatcher n k → List (Fin (2 ^ n)) →
      List (Fin (2 ^ n) × Option (Fin k × Fin (n + 5)) × MatchedLabel k)
  | 0, _, xs =>
    match xs with
    | [] => []
    | x :: _ => [(x, none, .overflow)]
  | k + 1, G, xs =>
    let res := greedyLayerMatch (G.layer (Fin.last k)) xs
    let top := res.1.map fun (x, s, w) =>
      (x, some (Fin.last k, s), MatchedLabel.atLayer (Fin.last k) w)
    let lower := (onlineLayeredMatch G.tail res.2).map fun (x, hint, lbl) =>
      (x, hint.map fun (j, s) => (j.castSucc, s), lbl.castSucc)
    top ++ lower

/-- **Online monotonicity of `onlineLayeredMatch`:** every assignment made on a prefix `xs`
persists unchanged on any extension `ys`. -/
theorem onlineLayeredMatch_mem_of_prefix {n : ℕ} :
    ∀ {k : ℕ} (G : LayeredMatcher n k) {xs ys : List (Fin (2 ^ n))},
      xs <+: ys →
        ∀ entry ∈ onlineLayeredMatch G xs, entry ∈ onlineLayeredMatch G ys
  | 0, _, xs, _, hpre, _, hentry => by
    cases xs with
    | nil => simp [onlineLayeredMatch] at hentry
    | cons x xs' =>
      obtain ⟨zs, rfl⟩ := hpre
      simpa [onlineLayeredMatch] using hentry
  | k + 1, G, xs, ys, hpre, entry, hentry => by
    simp only [onlineLayeredMatch, List.mem_append, List.mem_map] at hentry ⊢
    have hgp := greedyLayerMatch_prefix (G.layer (Fin.last k)) hpre
    rcases hentry with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · exact .inl ⟨t, hgp.1.subset ht, rfl⟩
    · exact .inr ⟨t, onlineLayeredMatch_mem_of_prefix G.tail hgp.2 t ht, rfl⟩

/-- **Complete specification of `onlineLayeredMatch`:** on any duplicate-free online stream `xs`
of length at most `2 ^ k`:
1. Every `x ∈ xs` receives an assignment `(x, hint, lbl)`.
2. Every output triple `(x, hint, lbl)` satisfies `x ∈ xs` and has `lbl` realized by `hint` on `x`
   (either `overflow` with `hint = none`, or `atLayer j (G.layer j s x)` with `hint = some (j, s)`).
3. All assigned labels are pairwise distinct (`Nodup`), hence have distinct `(k + 3)`-bit
   encodings under `encodeMatchedLabel`. -/
theorem onlineLayeredMatch_spec {n : ℕ} :
    ∀ {k : ℕ} (G : LayeredMatcher n k) {xs : List (Fin (2 ^ n))},
      xs.Nodup → xs.length ≤ 2 ^ k →
        (∀ x ∈ xs, ∃ hint lbl, (x, hint, lbl) ∈ onlineLayeredMatch G xs) ∧
        (∀ x hint lbl, (x, hint, lbl) ∈ onlineLayeredMatch G xs →
          x ∈ xs ∧ ((hint = none ∧ lbl = .overflow) ∨
            ∃ j s, hint = some (j, s) ∧ lbl = .atLayer j (G.layer j s x))) ∧
        ((onlineLayeredMatch G xs).map fun (_, _, lbl) => lbl).Nodup
  | 0, G, xs, _, hlen => by
    cases xs with
    | nil =>
      exact ⟨fun _ h => by simp at h, fun _ _ _ h => by simp [onlineLayeredMatch] at h,
        List.nodup_nil⟩
    | cons x xs' =>
      have hnil : xs' = [] := List.eq_nil_of_length_eq_zero (by
        simp only [List.length_cons, pow_zero] at hlen; omega)
      subst hnil
      refine ⟨fun u hu => ?_, fun u hint lbl h => ?_, by simp [onlineLayeredMatch]⟩
      · cases List.mem_singleton.mp hu
        exact ⟨none, .overflow, by simp [onlineLayeredMatch]⟩
      · simp only [onlineLayeredMatch, List.mem_singleton, Prod.mk.injEq] at h
        exact ⟨List.mem_singleton.mpr h.1, .inl ⟨h.2.1, h.2.2⟩⟩
  | k + 1, G, xs, hnd, hlen => by
    have hinv := greedyLayerMatch_inv (G.layer (Fin.last k)) xs
    have hovf := greedyLayerMatch_overflow_length_le (G.isHalving (Fin.last k)) hnd hlen
    have ih := onlineLayeredMatch_spec G.tail hovf.1 hovf.2
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases hinv.cover x hx with ⟨s, w, hsw⟩ | hxovf
      · exact ⟨some (Fin.last k, s), .atLayer (Fin.last k) w, by
          simp only [onlineLayeredMatch, List.mem_append, List.mem_map]
          exact .inl ⟨(x, s, w), hsw, rfl⟩⟩
      · obtain ⟨hint, lbl, hmem⟩ := ih.1 x hxovf
        exact ⟨hint.map fun (j, s) => (j.castSucc, s), lbl.castSucc, by
          simp only [onlineLayeredMatch, List.mem_append, List.mem_map]
          exact .inr ⟨(x, hint, lbl), hmem, rfl⟩⟩
    · intro x hint lbl hmem
      simp only [onlineLayeredMatch, List.mem_append, List.mem_map] at hmem
      rcases hmem with ⟨t, ht, heq⟩ | ⟨t, ht, heq⟩
      · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨hinv.sound_left t ht, .inr ⟨Fin.last k, t.2.1, rfl, by rw [hinv.edges t ht]⟩⟩
      · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj heq
        obtain ⟨htovf, hreal⟩ := ih.2.1 t.1 t.2.1 t.2.2 ht
        refine ⟨hinv.sound_ovf t.1 htovf, ?_⟩
        rcases hreal with ⟨h1, h2⟩ | ⟨j, s, h1, h2⟩
        · exact .inl ⟨by simp [h1], by simp [h2, MatchedLabel.castSucc]⟩
        · exact .inr ⟨j.castSucc, s, by simp [h1],
            by simp [h2, MatchedLabel.castSucc, LayeredMatcher.tail]⟩
    · simp only [onlineLayeredMatch, List.map_append, List.map_map]
      refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
      · simpa only [greedyLayerMatch, List.map_map, Function.comp_def] using hinv.nodup_right.map
          (f := MatchedLabel.atLayer (Fin.last k)) fun v₁ v₂ h => by
            simpa only [MatchedLabel.atLayer.injEq, true_and, heq_eq_eq] using h
      · have hlow : ((onlineLayeredMatch G.tail
            (greedyLayerMatch (G.layer (Fin.last k)) xs).2).map
            fun t => t.2.2.castSucc).Nodup := by
          rw [show (fun t : Fin (2 ^ n) × Option (Fin k × Fin (n + 5)) × MatchedLabel k =>
              t.2.2.castSucc) = MatchedLabel.castSucc ∘ (fun t => t.2.2) from rfl, ← List.map_map]
          exact ih.2.2.map MatchedLabel.castSucc_injective
        exact hlow
      · intro l₁ hl₁ l₂ hl₂
        simp only [List.mem_map, Function.comp_apply] at hl₁ hl₂
        obtain ⟨_, _, rfl⟩ := hl₁
        obtain ⟨t₂, _, rfl⟩ := hl₂
        cases t₂.2.2 with
        | overflow => simp [MatchedLabel.castSucc]
        | atLayer j _ =>
          simp only [MatchedLabel.castSucc, ne_eq, MatchedLabel.atLayer.injEq, not_and]
          intro hjeq
          exact absurd (congrArg Fin.val hjeq) (by have := j.isLt; simp; omega)

end Cslib.Kolmogorov
