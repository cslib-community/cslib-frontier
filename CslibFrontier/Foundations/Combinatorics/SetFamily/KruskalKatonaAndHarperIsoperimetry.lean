/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.Colex
public import Mathlib.Combinatorics.SetFamily.Shadow
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Antichain
public import Mathlib.Order.UpperLower.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SetFamily.KruskalKatona
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Ring

/-!
# LYM–Sperner Equality, Kruskal–Katona Simplicial Shadows, and Harper Cube Isoperimetry

Strictly zero-`Real`, zero-`Complex`, zero-`ℚ`, and completely computable (`0 noncomputable` public
declarations) development of extremal set-family shadow and discrete hypercube isoperimetric
theorems over `Fin n`:

1. **Lubell–Yamamoto–Meshalkin (1954/1963/1966) and Sperner (1928) exact equality `iff`:**
   division-free factorial LYM inequality `∑ A ∈ 𝒜, A.card! * (n - A.card)! ≤ n!` for every
   `IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))`, exact full-layer equality characterization
   (`lym_factorial_sum_eq_iff`), and Sperner's exact even/odd middle-layer equality characterization
   (`sperner_antichain_card_eq_iff`), supplying the equality cases complementing Mathlib's
   rational-valued `Mathlib.Combinatorics.SetFamily.LYM` (`IsAntichain.sperner`).
2. **Kruskal (1963) and Katona (1968) cascades, exact shadows, Lovász bound, and `f`-vectors:**
   building directly on Mathlib's `Finset.shadow`, `toColex`, `Finset.kruskal_katona`,
   `Finset.iterated_kk`, and `IsLowerSet`, defines computable colex initial segments `colexInitSeg`,
   unique `k`-binomial cascades `binomCascade` / `IsBinomCascade`, shadow operators `cascadeShadow`
   and `cascadeIterShadow`, proves exact shadow identities (`shadow_colexInitSeg_eq`), exact
   numerical Kruskal–Katona bounds (`kruskal_katona_shadow`, `kruskal_katona_shadow_iterate`),
   Lovász's (1979) unrestricted integer-binomial shadow bound (`lovasz_choose_le_shadow_iterate`),
   and both fixed-`n` and unbounded-ground-set Kruskal–Katona–Schützenberger `f`-vector
   characterizations (`kruskal_katona_fVector_fin_iff`, `kruskal_katona_fVector_exists_iff`) for
   finite abstract simplicial complexes (`IsLowerSet (Δ : Set (Finset (Fin n)))`).
3. **Harper (1964) – Lindsey (1964) – Bernstein (1967) – Hart (1976) hypercube edge isoperimetry:**
   exact handshake identity and binary initial segment popcount formula
   (`cubeEdge_handshake_and_binaryCubeSeg`), edge-boundary optimality
   (`harper_cube_edge_isoperimetry`), and sharp `k`-subcube boundary bounds with strict gap
   (`harper_subcube_edgeBoundary_bound`).
4. **Harper (1966) discrete hypercube vertex isoperimetry:**
   Harper simplicial order `HarperLT` (weight first, then colexicographic order on `false`-support),
   exact initial-segment ball preservation and cascade formula
   (`harperVertexSeg_card_and_ball1_formula`), radius-`1` vertex isoperimetry
   (`harper_cube_vertex_isoperimetry`), and radius-`d` vertex isoperimetry with exact Hamming-ball
   attainment (`harper_cubeClosedBall_and_hammingBall`).

Scope note: `Mathlib.InformationTheory.Hamming`,
`CslibFrontier/Foundations/Data/BitString/Weight.lean`, and
`CslibFrontier/Foundations/Data/BitString/Flip.lean` transitively import `Real` or `ℚ`, so this
module defines elementary pure-`ℕ` cube primitives (`flipCubeBit`, `cubeWeight`, `cubeHammingDist`,
`natPopcount`) while reusing zero-`Real`/zero-`ℚ` `IsAntichain`, `IsLowerSet`, `Finset.shadow`,
`toColex`, and `Finset.kruskal_katona` directly from Mathlib.

## References

* E. Sperner, *Ein Satz über Untermengen einer endlichen Menge*, Math. Z. 27 (1928)
  (locator not verified).
* K. Yamamoto, *Logarithmic order of free distributive lattice*, J. Math. Soc. Japan 6 (1954)
  (locator not verified).
* M. P. Schützenberger, *A characteristic property of certain polynomials of E. F. Moore and
  C. E. Shannon*, RLE Quarterly Progress Report 55 (1959) (locator not verified).
* L. D. Meshalkin, *Generalization of Sperner's theorem on the number of subsets of a finite set*,
  Theory Probab. Appl. 8 (1963) (locator not verified).
* J. B. Kruskal, *The number of simplices in a complex*, in *Mathematical Optimization Techniques*
  (1963) (locator not verified).
* L. H. Harper, *Optimal assignments of numbers to vertices*, J. Soc. Indust. Appl. Math. 12 (1964)
  (locator not verified).
* J. H. Lindsey II, *Assignment of numbers to vertices*, Amer. Math. Monthly 71 (1964)
  (locator not verified).
* D. Lubell, *A short proof of Sperner's lemma*, J. Combin. Theory 1 (1966) (locator not verified).
* L. H. Harper, *Optimal numberings and isoperimetric problems on graphs*, J. Combin. Theory 1
  (1966) (locator not verified).
* A. J. Bernstein, *Maximally connected arrays on the `n`-cube*, SIAM J. Appl. Math. 15 (1967)
  (locator not verified).
* G. O. H. Katona, *A theorem of finite sets*, in *Theory of Graphs* (1968) (locator not verified).
* S. Hart, *A note on the edges of the `n`-cube*, Discrete Math. 14 (1976) (locator not verified).
* L. Lovász, *Combinatorial Problems and Exercises* (1979) (locator not verified).
* B. Bollobás, *Combinatorics* (1986) (locator not verified).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.KruskalKatonaAndHarper

open scoped BigOperators FinsetFamily symmDiff

/-! ### 0. Shared strict-order rank-counting helper -/

private theorem card_filter_rank_lt {α : Type*} (L : Finset α)
    (r : α → α → Prop) [DecidableRel r]
    (hirr : ∀ a, ¬ r a a) (htrans : ∀ a b c, r a b → r b c → r a c)
    (htot : ∀ a b, a ≠ b → r a b ∨ r b a) (m : ℕ) :
    (L.filter fun a => (L.filter fun b => r b a).card < m).card = min m L.card := by
  let rk : α → ℕ := fun a => (L.filter fun b => r b a).card
  have hrk_lt : ∀ a ∈ L, rk a < L.card := fun a ha =>
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ L, fun h => by
      have ha' : a ∈ L.filter (fun b => r b a) := by rw [h]; exact ha
      exact hirr a (Finset.mem_filter.mp ha').right⟩)
  have hrk_mono : ∀ a ∈ L, ∀ b ∈ L, r a b → rk a < rk b := by
    intro a ha b _ hab
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro c hc
      rw [Finset.mem_filter] at hc ⊢
      exact ⟨hc.left, htrans c a b hc.right hab⟩
    · intro heq
      have ha_in : a ∈ L.filter fun c => r c b := Finset.mem_filter.mpr ⟨ha, hab⟩
      rw [← heq, Finset.mem_filter] at ha_in
      exact hirr a ha_in.right
  have hrk_inj : Set.InjOn rk L := by
    intro a ha b hb hEq
    by_contra hne
    rcases htot a b hne with hab | hba
    · exact (hrk_mono a ha b hb hab).ne hEq
    · exact (hrk_mono b hb a ha hba).ne hEq.symm
  have himg_eq : L.image rk = Finset.range L.card := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro k hk
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr (hrk_lt a ha)
    · rw [Finset.card_range, Finset.card_image_of_injOn hrk_inj]
  have hfilt_img : (L.filter fun a => rk a < m).image rk = Finset.range (min m L.card) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, lt_min_iff]
    constructor
    · rintro ⟨a, ⟨ha, hlt⟩, rfl⟩
      exact ⟨hlt, hrk_lt a ha⟩
    · rintro ⟨hkm, hkL⟩
      have hk_in : k ∈ L.image rk := himg_eq ▸ Finset.mem_range.mpr hkL
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk_in
      exact ⟨a, ⟨ha, hkm⟩, rfl⟩
  rw [← Finset.card_image_of_injOn (hrk_inj.mono (Finset.filter_subset _ L)), hfilt_img,
    Finset.card_range]

/-! ### 1. LYM Inequality, LYM Full-Layer Equality, and Sperner's Theorem -/

private def permPrefix {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter fun i : Fin n => i.val < k).image σ

private theorem card_permPrefix {n : ℕ} (σ : Equiv.Perm (Fin n)) {k : ℕ} (hk : k ≤ n) :
    (permPrefix σ k).card = k := by
  rw [permPrefix, Finset.card_image_of_injective _ σ.injective]
  have hbij : (Finset.univ.filter fun i : Fin n => i.val < k).card = (Finset.range k).card := by
    refine Finset.card_bij (fun i _ => i.val) (fun i hi => Finset.mem_range.mpr
      (Finset.mem_filter.mp hi).right) (fun _ _ _ _ h => Fin.ext h)
      (fun j hj => ⟨⟨j, lt_of_lt_of_le (Finset.mem_range.mp hj) hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩)
  rw [hbij, Finset.card_range]

private theorem permPrefix_mono {n : ℕ} (σ : Equiv.Perm (Fin n)) {j k : ℕ} (hjk : j ≤ k) :
    permPrefix σ j ⊆ permPrefix σ k := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    lt_of_lt_of_le (Finset.mem_filter.mp hi).right hjk⟩, rfl⟩

private def hitPerms {n : ℕ} (A : Finset (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun σ => permPrefix σ A.card = A

private theorem card_hitPerms {n : ℕ} (A : Finset (Fin n)) :
    (hitPerms A).card = A.card.factorial * (n - A.card).factorial := by
  let k := A.card
  have hk : k ≤ n := by
    simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ A
  let I : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val < k
  have hIcard : I.card = k := by
    simpa only [permPrefix, Equiv.Perm.coe_one, Finset.image_id] using
      card_permPrefix (1 : Equiv.Perm (Fin n)) hk
  have hIccard : Iᶜ.card = n - k := by
    rw [Finset.card_compl, Fintype.card_fin, hIcard]
  have hAccard : Aᶜ.card = n - k := by
    rw [Finset.card_compl, Fintype.card_fin]
  let e : {σ : Equiv.Perm (Fin n) // σ ∈ hitPerms A} ≃
      (↥I ≃ ↥A) × (↥(Iᶜ) ≃ ↥(Aᶜ)) :=
    { toFun := fun ⟨σ, hσ⟩ =>
        have himg : I.image σ = A := (Finset.mem_filter.mp hσ).right
        have hmemI : ∀ i : Fin n, i ∈ I ↔ σ i ∈ A := fun i => by
          rw [← himg, Finset.mem_image]
          exact ⟨fun hi => ⟨i, hi, rfl⟩, fun ⟨j, hj, hji⟩ => σ.injective hji ▸ hj⟩
        have hmemIc : ∀ i : Fin n, i ∈ Iᶜ ↔ σ i ∈ Aᶜ := fun i => by
          simp only [Finset.mem_compl, hmemI]
        (⟨fun i => ⟨σ i.val, (hmemI i.val).mp i.property⟩,
          fun a => ⟨σ.symm a.val, (hmemI (σ.symm a.val)).mpr
            (by rw [σ.apply_symm_apply]; exact a.property)⟩,
          fun i => Subtype.ext (σ.symm_apply_apply i.val),
          fun a => Subtype.ext (σ.apply_symm_apply a.val)⟩,
         ⟨fun i => ⟨σ i.val, (hmemIc i.val).mp i.property⟩,
          fun a => ⟨σ.symm a.val, (hmemIc (σ.symm a.val)).mpr
            (by rw [σ.apply_symm_apply]; exact a.property)⟩,
          fun i => Subtype.ext (σ.symm_apply_apply i.val),
          fun a => Subtype.ext (σ.apply_symm_apply a.val)⟩)
      invFun := fun ⟨e₁, e₂⟩ =>
        let f : Fin n → Fin n := fun i =>
          if hi : i ∈ I then (e₁ ⟨i, hi⟩).val else (e₂ ⟨i, Finset.mem_compl.mpr hi⟩).val
        let g : Fin n → Fin n := fun a =>
          if ha : a ∈ A then (e₁.symm ⟨a, ha⟩).val else (e₂.symm ⟨a, Finset.mem_compl.mpr ha⟩).val
        let σ : Equiv.Perm (Fin n) :=
          { toFun := f
            invFun := g
            left_inv := fun i => by
              dsimp only [f, g]
              by_cases hi : i ∈ I
              · have h1 : (e₁ ⟨i, hi⟩).val ∈ A := (e₁ ⟨i, hi⟩).property
                simp only [hi, ↓reduceDIte, h1, Subtype.coe_eta, Equiv.symm_apply_apply]
              · have h2 : (e₂ ⟨i, Finset.mem_compl.mpr hi⟩).val ∉ A :=
                  Finset.mem_compl.mp (e₂ ⟨i, Finset.mem_compl.mpr hi⟩).property
                simp only [hi, ↓reduceDIte, h2, Subtype.coe_eta, Equiv.symm_apply_apply]
            right_inv := fun a => by
              dsimp only [f, g]
              by_cases ha : a ∈ A
              · have h1 : (e₁.symm ⟨a, ha⟩).val ∈ I := (e₁.symm ⟨a, ha⟩).property
                simp only [ha, ↓reduceDIte, h1, Subtype.coe_eta, Equiv.apply_symm_apply]
              · have h2 : (e₂.symm ⟨a, Finset.mem_compl.mpr ha⟩).val ∉ I :=
                  Finset.mem_compl.mp (e₂.symm ⟨a, Finset.mem_compl.mpr ha⟩).property
                simp only [ha, ↓reduceDIte, h2, Subtype.coe_eta, Equiv.apply_symm_apply] }
        ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          ext a
          simp only [permPrefix, Finset.mem_image]
          constructor
          · rintro ⟨i, hi, rfl⟩
            have hiI : i ∈ I := hi
            simp only [σ, Equiv.coe_fn_mk, f, hiI, ↓reduceDIte]
            exact (e₁ ⟨i, hiI⟩).property
          · intro ha
            refine ⟨(e₁.symm ⟨a, ha⟩).val, (e₁.symm ⟨a, ha⟩).property, ?_⟩
            have hiI : (e₁.symm ⟨a, ha⟩).val ∈ I := (e₁.symm ⟨a, ha⟩).property
            simp only [σ, Equiv.coe_fn_mk, f, hiI, ↓reduceDIte, Subtype.coe_eta,
              Equiv.apply_symm_apply]⟩⟩
      left_inv := fun ⟨σ, _⟩ => by
        apply Subtype.ext
        ext i
        dsimp only
        by_cases hi : i ∈ I
        · simp only [Equiv.coe_fn_mk, hi, ↓reduceDIte]
        · simp only [Equiv.coe_fn_mk, hi, ↓reduceDIte]
      right_inv := fun ⟨e₁, e₂⟩ => by
        apply Prod.ext
        · ext ⟨i, hi⟩
          simp only [Equiv.coe_fn_mk, hi, ↓reduceDIte]
        · ext ⟨i, hi⟩
          have hnot : i ∉ I := Finset.mem_compl.mp hi
          simp only [Equiv.coe_fn_mk, hnot, ↓reduceDIte] }
  have hcard_eq : (hitPerms A).card = Fintype.card ((↥I ≃ ↥A) × (↥(Iᶜ) ≃ ↥(Aᶜ))) := by
    rw [← Fintype.card_coe (hitPerms A)]
    exact Fintype.card_congr e
  have he1 : ↥I ≃ ↥A := Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hIcard, k])
  have he2 : ↥(Iᶜ) ≃ ↥(Aᶜ) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hIccard, hAccard])
  rw [hcard_eq, Fintype.card_prod, Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) he1.symm),
    Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) he2.symm), Fintype.card_perm,
    Fintype.card_perm, Fintype.card_coe, Fintype.card_coe, hIcard, hIccard]

private theorem pairwiseDisjoint_hitPerms {n : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) :
    (𝒜 : Set (Finset (Fin n))).PairwiseDisjoint hitPerms := by
  intro A hA B hB hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro σ hσA hσB
  have h1 : permPrefix σ A.card = A := (Finset.mem_filter.mp hσA).right
  have h2 : permPrefix σ B.card = B := (Finset.mem_filter.mp hσB).right
  rcases le_total A.card B.card with hle | hle
  · exact h𝒜 hA hB hne (h1 ▸ h2 ▸ permPrefix_mono σ hle)
  · exact h𝒜 hB hA hne.symm (h2 ▸ h1 ▸ permPrefix_mono σ hle)

/-- **Lubell–Yamamoto–Meshalkin (LYM) inequality (factorial-cleared form):** for every `n : ℕ`
(including `n = 0`) and every inclusion antichain `𝒜` of subsets of `Fin n`,
`∑ A ∈ 𝒜, A.card! * (n - A.card)! ≤ n!`. -/
theorem lym_factorial_sum_le {n : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) :
    ∑ A ∈ 𝒜, A.card.factorial * (n - A.card).factorial ≤ n.factorial := by
  calc ∑ A ∈ 𝒜, A.card.factorial * (n - A.card).factorial
      = ∑ A ∈ 𝒜, (hitPerms A).card := Finset.sum_congr rfl fun A _ => (card_hitPerms A).symm
    _ = (𝒜.biUnion hitPerms).card := (Finset.card_biUnion (pairwiseDisjoint_hitPerms h𝒜)).symm
    _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin n))).card := Finset.card_le_univ _
    _ = n.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

private theorem exists_perm_swap_bridge {n k : ℕ} (hk0 : 0 < k) (hkn : k < n)
    {B : Finset (Fin n)} (hBcard : B.card = k) {x y : Fin n} (hx : x ∈ B) (hy : y ∉ B) :
    ∃ σ : Equiv.Perm (Fin n),
      σ ⟨k - 1, by omega⟩ = x ∧ σ ⟨k, hkn⟩ = y ∧
        permPrefix σ k = B := by
  let I : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val < k - 1
  let J : Finset (Fin n) := Finset.univ.filter fun i : Fin n => k + 1 ≤ i.val
  let Bx : Finset (Fin n) := B.erase x
  let Byc : Finset (Fin n) := (insert y B)ᶜ
  have hIcard : I.card = k - 1 := by
    simpa only [permPrefix, Equiv.Perm.coe_one, Finset.image_id] using
      card_permPrefix (1 : Equiv.Perm (Fin n)) (by omega : k - 1 ≤ n)
  have hBxcard : Bx.card = k - 1 := by rw [Finset.card_erase_of_mem hx, hBcard]
  have hJcard : J.card = n - (k + 1) := by
    have hcomp : J = (Finset.univ.filter fun i : Fin n => i.val < k + 1)ᶜ := by
      ext i; simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]; omega
    rw [hcomp, Finset.card_compl, Fintype.card_fin]
    have hlt : (Finset.univ.filter fun i : Fin n => i.val < k + 1).card = k + 1 := by
      simpa only [permPrefix, Equiv.Perm.coe_one, Finset.image_id] using
        card_permPrefix (1 : Equiv.Perm (Fin n)) (by omega : k + 1 ≤ n)
    rw [hlt]
  have hByccard : Byc.card = n - (k + 1) := by
    rw [Finset.card_compl, Finset.card_insert_of_notMem hy, hBcard, Fintype.card_fin]
  let eI : ↥I ≃ ↥Bx := Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hIcard, hBxcard])
  let eJ : ↥J ≃ ↥Byc := Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hJcard, hByccard])
  let f : Fin n → Fin n := fun i =>
    if h1 : i.val < k - 1 then (eI ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩).val
    else if h2 : i.val = k - 1 then x
    else if h3 : i.val = k then y
    else (eJ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩).val
  let g : Fin n → Fin n := fun a =>
    if h1 : a ∈ Bx then (eI.symm ⟨a, h1⟩).val
    else if h2 : a = x then ⟨k - 1, by omega⟩
    else if h3 : a = y then ⟨k, hkn⟩
    else (eJ.symm ⟨a, by
      rw [Finset.mem_compl, Finset.mem_insert]
      rintro (rfl | haB)
      · exact h3 rfl
      · exact h1 (Finset.mem_erase.mpr ⟨h2, haB⟩)⟩).val
  have hxy : x ≠ y := fun h => hy (h ▸ hx)
  have hxBx : x ∉ Bx := Finset.notMem_erase x B
  have hyBx : y ∉ Bx := fun h => hy (Finset.mem_of_mem_erase h)
  let σ : Equiv.Perm (Fin n) :=
    { toFun := f
      invFun := g
      left_inv := fun i => by
        dsimp only [f, g]
        by_cases h1 : i.val < k - 1
        · have hm : (eI ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩).val ∈ Bx :=
            (eI ⟨i, _⟩).property
          simp only [h1, ↓reduceDIte, hm, Subtype.coe_eta, Equiv.symm_apply_apply]
        · by_cases h2 : i.val = k - 1
          · rw [dite_eq_right h1, dite_eq_left h2, dite_eq_right hxBx, dite_eq_left rfl]
            exact Fin.ext h2.symm
          · by_cases h3 : i.val = k
            · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3, dite_eq_right hyBx,
                dite_eq_right hxy.symm, dite_eq_left rfl]
              exact Fin.ext h3.symm
            · have hm : (eJ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩).val ∈ Byc :=
                (eJ ⟨i, _⟩).property
              have hnotBx : (eJ ⟨i, _⟩).val ∉ Bx := fun h =>
                (Finset.mem_compl.mp hm) (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase h))
              have hnex : (eJ ⟨i, _⟩).val ≠ x := fun h =>
                (Finset.mem_compl.mp hm) (Finset.mem_insert_of_mem (h.symm ▸ hx))
              have hney : (eJ ⟨i, _⟩).val ≠ y := fun h =>
                (Finset.mem_compl.mp hm) (h.symm ▸ Finset.mem_insert_self y B)
              rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right hnotBx,
                dite_eq_right hnex, dite_eq_right hney]
              simp only [Subtype.coe_eta, Equiv.symm_apply_apply]
      right_inv := fun a => by
        dsimp only [f, g]
        by_cases h1 : a ∈ Bx
        · have hlt : (eI.symm ⟨a, h1⟩).val.val < k - 1 :=
            (Finset.mem_filter.mp (eI.symm ⟨a, h1⟩).property).right
          simp only [h1, ↓reduceDIte, hlt, Subtype.coe_eta, Equiv.apply_symm_apply]
        · by_cases h2 : a = x
          · subst h2
            have hnot1 : ¬ (k - 1 < k - 1) := lt_irrefl _
            simp only [h1, ↓reduceDIte, hnot1]
          · by_cases h3 : a = y
            · subst h3
              have hnot1 : ¬ (k < k - 1) := by omega
              have hnot2 : ¬ (k = k - 1) := by omega
              simp only [h1, h2, ↓reduceDIte, hnot1, hnot2]
            · have haByc : a ∈ Byc := by
                rw [Finset.mem_compl, Finset.mem_insert]
                rintro (rfl | haB)
                · exact h3 rfl
                · exact h1 (Finset.mem_erase.mpr ⟨h2, haB⟩)
              have hge : k + 1 ≤ (eJ.symm ⟨a, haByc⟩).val.val :=
                (Finset.mem_filter.mp (eJ.symm ⟨a, haByc⟩).property).right
              have hnot1 : ¬ ((eJ.symm ⟨a, haByc⟩).val.val < k - 1) := by omega
              have hnot2 : ¬ ((eJ.symm ⟨a, haByc⟩).val.val = k - 1) := by omega
              have hnot3 : ¬ ((eJ.symm ⟨a, haByc⟩).val.val = k) := by omega
              simp only [h1, h2, h3, ↓reduceDIte, hnot1, hnot2, hnot3, Subtype.coe_eta,
                Equiv.apply_symm_apply] }
  refine ⟨σ, ?_, ?_, ?_⟩
  · have hnot1 : ¬ (k - 1 < k - 1) := lt_irrefl _
    simp only [σ, Equiv.coe_fn_mk, f, hnot1, ↓reduceDIte]
  · have hnot1 : ¬ (k < k - 1) := by omega
    have hnot2 : ¬ (k = k - 1) := by omega
    simp only [σ, Equiv.coe_fn_mk, f, hnot1, hnot2, ↓reduceDIte]
  · ext a
    simp only [permPrefix, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      dsimp only [σ, Equiv.coe_fn_mk, f]
      by_cases h1 : i.val < k - 1
      · simp only [h1, ↓reduceDIte]
        exact Finset.mem_of_mem_erase (eI ⟨i, _⟩).property
      · have h2 : i.val = k - 1 := by omega
        rw [dite_eq_right h1, dite_eq_left h2]
        exact hx
    · intro ha
      by_cases hax : a = x
      · subst hax
        refine ⟨⟨k - 1, by omega⟩, by change k - 1 < k; omega, ?_⟩
        have hnot1 : ¬ (k - 1 < k - 1) := lt_irrefl _
        simp only [σ, Equiv.coe_fn_mk, f, hnot1, ↓reduceDIte]
      · have haBx : a ∈ Bx := Finset.mem_erase.mpr ⟨hax, ha⟩
        have hlt : (eI.symm ⟨a, haBx⟩).val.val < k - 1 :=
          (Finset.mem_filter.mp (eI.symm ⟨a, haBx⟩).property).right
        refine ⟨(eI.symm ⟨a, haBx⟩).val, by omega, ?_⟩
        simp only [σ, Equiv.coe_fn_mk, f, hlt, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]

private theorem lym_powersetCard_sum {n k : ℕ} (hk : k ≤ n) :
    ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      A.card.factorial * (n - A.card).factorial = n.factorial := by
  have hcongr : ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      A.card.factorial * (n - A.card).factorial =
      ∑ _A ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        k.factorial * (n - k).factorial :=
    Finset.sum_congr rfl fun A hA => by rw [(Finset.mem_powersetCard.mp hA).right]
  rw [hcongr, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, ← mul_assoc, Nat.choose_mul_factorial_mul_factorial hk]

/-- **LYM equality characterization:** equality holds in `lym_factorial_sum_le` if and only if
`𝒜` is an entire uniform layer `Finset.univ.powersetCard k` for some `k ≤ n`. -/
theorem lym_factorial_sum_eq_iff {n : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) :
    (∑ A ∈ 𝒜, A.card.factorial * (n - A.card).factorial = n.factorial) ↔
      ∃ k : ℕ, k ≤ n ∧ 𝒜 = (Finset.univ : Finset (Fin n)).powersetCard k := by
  constructor
  · intro heq
    have hbiUnion_card : (𝒜.biUnion hitPerms).card =
        (Finset.univ : Finset (Equiv.Perm (Fin n))).card := by
      rw [Finset.card_biUnion (pairwiseDisjoint_hitPerms h𝒜)]
      have hsum : ∑ A ∈ 𝒜, (hitPerms A).card = n.factorial := by
        rw [← heq]
        exact Finset.sum_congr rfl fun A _ => card_hitPerms A
      rw [hsum, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    have hcover : 𝒜.biUnion hitPerms = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hbiUnion_card.ge
    have h1mem : (1 : Equiv.Perm (Fin n)) ∈ 𝒜.biUnion hitPerms := hcover ▸ Finset.mem_univ _
    obtain ⟨A₀, hA₀, _⟩ := Finset.mem_biUnion.mp h1mem
    set k := A₀.card
    have hk : k ≤ n := by
      simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ A₀
    have hsub : (Finset.univ : Finset (Fin n)).powersetCard k ⊆ 𝒜 := by
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · intro C hC
        have hC0 : C = ∅ := Finset.card_eq_zero.mp (hk0 ▸ (Finset.mem_powersetCard.mp hC).right)
        have hA0 : A₀ = ∅ := Finset.card_eq_zero.mp hk0
        exact hC0 ▸ hA0 ▸ hA₀
      · rcases hk.eq_or_lt with hkn_eq | hkn
        · intro C hC
          have hCu : C = Finset.univ := Finset.eq_univ_of_card C
            (by rw [Fintype.card_fin, (Finset.mem_powersetCard.mp hC).right, hkn_eq])
          have hAu : A₀ = Finset.univ := Finset.eq_univ_of_card A₀
            (by rw [Fintype.card_fin]; exact hkn_eq)
          exact hCu ▸ hAu ▸ hA₀
        · have hadj : ∀ B ∈ 𝒜, B.card = k → ∀ x ∈ B, ∀ y ∉ B, insert y (B.erase x) ∈ 𝒜 := by
            intro B hB hBcard x hx y hy
            obtain ⟨σ, hσ1, hσ2, hσpre⟩ := exists_perm_swap_bridge hkpos hkn hBcard hx hy
            let i₁ : Fin n := ⟨k - 1, by omega⟩
            let i₂ : Fin n := ⟨k, hkn⟩
            let τ : Equiv.Perm (Fin n) := σ * Equiv.swap i₁ i₂
            have hτmem : τ ∈ 𝒜.biUnion hitPerms := hcover ▸ Finset.mem_univ _
            obtain ⟨C, hC, hτC⟩ := Finset.mem_biUnion.mp hτmem
            have hCeq : permPrefix τ C.card = C := (Finset.mem_filter.mp hτC).right
            have hτ_k : permPrefix τ k = insert y (B.erase x) := by
              ext z
              simp only [permPrefix, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
                true_and, Finset.mem_insert, Finset.mem_erase]
              constructor
              · rintro ⟨i, hi, rfl⟩
                by_cases hi1 : i = i₁
                · subst hi1
                  left
                  simp only [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
                  exact hσ2
                · right
                  have hi2 : i ≠ i₂ := fun h => by
                    have := congrArg Fin.val h; dsimp only [i₂] at this; omega
                  have hτi : τ i = σ i := by
                    simp only [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hi1 hi2]
                  rw [hτi]
                  refine ⟨fun hEq => hi1 (σ.injective (hEq.trans hσ1.symm)), ?_⟩
                  rw [← hσpre]
                  exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
              · rintro (rfl | ⟨hzx, hzB⟩)
                · refine ⟨i₁, by dsimp only [i₁]; omega, ?_⟩
                  simp only [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
                  exact hσ2
                · rw [← hσpre] at hzB
                  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hzB
                  have hi_lt : i.val < k := (Finset.mem_filter.mp hi).right
                  have hi1 : i ≠ i₁ := fun h => hzx (by rw [h, hσ1])
                  have hi2 : i ≠ i₂ := fun h => by
                    have := congrArg Fin.val h; dsimp only [i₂] at this; omega
                  refine ⟨i, hi_lt, ?_⟩
                  simp only [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hi1 hi2]
            have hC_card_eq : C.card = k := by
              rcases lt_trichotomy C.card k with hlt | heqC | hgt
              · have hsubB : C ⊆ B := by
                  rw [← hCeq, ← hσpre]
                  intro z hz
                  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
                  have hi_lt : i.val < C.card := (Finset.mem_filter.mp hi).right
                  have hi1 : i ≠ i₁ := fun h => by
                    have := congrArg Fin.val h; dsimp only [i₁] at this; omega
                  have hi2 : i ≠ i₂ := fun h => by
                    have := congrArg Fin.val h; dsimp only [i₂] at this; omega
                  have hτi : τ i = σ i := by
                    simp only [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hi1 hi2]
                  rw [hτi]
                  exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    lt_trans hi_lt hlt⟩, rfl⟩
                have hCB : C = B := by
                  by_contra hne
                  exact h𝒜 hC hB hne hsubB
                rw [hCB, hBcard] at hlt
                exact absurd hlt (lt_irrefl _)
              · exact heqC
              · have hBsubC : B ⊆ C := by
                  rw [← hσpre, ← hCeq]
                  intro z hz
                  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
                  have hi_lt : i.val < k := (Finset.mem_filter.mp hi).right
                  by_cases hi1 : i = i₁
                  · subst hi1
                    refine Finset.mem_image.mpr ⟨i₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      by dsimp only [i₂]; omega⟩, ?_⟩
                    simp only [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
                  · have hi2 : i ≠ i₂ := fun h => by
                      have := congrArg Fin.val h; dsimp only [i₂] at this; omega
                    refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      lt_trans hi_lt hgt⟩, ?_⟩
                    simp only [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hi1 hi2]
                have hBC : B = C := by
                  by_contra hne
                  exact h𝒜 hB hC hne hBsubC
                rw [← hBC, hBcard] at hgt
                exact absurd hgt (lt_irrefl _)
            rw [← hτ_k, ← hC_card_eq, hCeq]
            exact hC
          have hreach : ∀ d : ℕ, ∀ C : Finset (Fin n), C.card = k → (A₀ \ C).card = d → C ∈ 𝒜 := by
            intro d
            induction d with
            | zero =>
              intro C hCcard hsdiff
              have hsub1 : A₀ ⊆ C := Finset.sdiff_eq_empty_iff_subset.mp
                (Finset.card_eq_zero.mp hsdiff)
              exact Finset.eq_of_subset_of_card_le hsub1 (by omega) ▸ hA₀
            | succ d ih =>
              intro C hCcard hsdiff
              have h1ne : (A₀ \ C).Nonempty := Finset.card_pos.mp (by omega)
              obtain ⟨x, hx⟩ := h1ne
              have hxA : x ∈ A₀ := (Finset.mem_sdiff.mp hx).left
              have hxC : x ∉ C := (Finset.mem_sdiff.mp hx).right
              have h2ne : (C \ A₀).Nonempty := by
                have hcard_eq : (C \ A₀).card = (A₀ \ C).card := by
                  have h1 := Finset.card_sdiff_add_card_inter A₀ C
                  have h2 := Finset.card_sdiff_add_card_inter C A₀
                  rw [Finset.inter_comm] at h2
                  omega
                exact Finset.card_pos.mp (by omega)
              obtain ⟨y, hy⟩ := h2ne
              have hyC : y ∈ C := (Finset.mem_sdiff.mp hy).left
              have hyA : y ∉ A₀ := (Finset.mem_sdiff.mp hy).right
              let B := insert x (C.erase y)
              have hBcard : B.card = k := by
                have hxCe : x ∉ C.erase y := fun h => hxC (Finset.mem_of_mem_erase h)
                rw [Finset.card_insert_of_notMem hxCe, Finset.card_erase_of_mem hyC, hCcard]
                omega
              have hBsdiff : (A₀ \ B).card = d := by
                have hsd : A₀ \ B = (A₀ \ C).erase x := by
                  ext z
                  simp only [B, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or,
                    not_and]
                  constructor
                  · rintro ⟨hzA, hzx, hzy⟩
                    refine ⟨hzx, hzA, fun hzC => ?_⟩
                    have hne_y : z ≠ y := fun h => hyA (h ▸ hzA)
                    exact hzy hne_y hzC
                  · rintro ⟨hzx, hzA, hzC⟩
                    exact ⟨hzA, hzx, fun _ h => absurd h hzC⟩
                rw [hsd, Finset.card_erase_of_mem hx, hsdiff]
                omega
              have hBmem : B ∈ 𝒜 := ih B hBcard hBsdiff
              have hxy : x ≠ y := fun h => hyA (h ▸ hxA)
              have hyB : y ∉ B := by
                simp only [B, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
                exact ⟨hxy.symm, fun h _ => h rfl⟩
              have hC_eq : C = insert y (B.erase x) := by
                ext z
                simp only [B, Finset.mem_insert, Finset.mem_erase]
                constructor
                · intro hzC
                  by_cases hzy : z = y
                  · exact Or.inl hzy
                  · exact Or.inr ⟨fun h => hxC (h ▸ hzC), Or.inr ⟨hzy, hzC⟩⟩
                · rintro (rfl | ⟨hzx, rfl | ⟨_, hzC⟩⟩)
                  · exact hyC
                  · exact absurd rfl hzx
                  · exact hzC
              rw [hC_eq]
              exact hadj B hBmem hBcard x (Finset.mem_insert_self x _) y hyB
          intro C hC
          exact hreach (A₀ \ C).card C (Finset.mem_powersetCard.mp hC).right rfl
    refine ⟨k, hk, Finset.eq_of_subset_of_card_le ?_ ?_ |>.symm⟩
    · exact hsub
    · have hsum_sub : ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          A.card.factorial * (n - A.card).factorial = n.factorial :=
        lym_powersetCard_sum hk
      have hsdiff0 : ∑ A ∈ 𝒜 \ (Finset.univ : Finset (Fin n)).powersetCard k,
          A.card.factorial * (n - A.card).factorial = 0 := by
        have hadd := Finset.sum_sdiff hsub (f := fun A : Finset (Fin n) =>
          A.card.factorial * (n - A.card).factorial)
        rw [hsum_sub, heq] at hadd
        omega
      have hempty : 𝒜 \ (Finset.univ : Finset (Fin n)).powersetCard k = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro A hA
        have hpos : 0 < A.card.factorial * (n - A.card).factorial :=
          Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
        have hle := Finset.single_le_sum (f := fun B : Finset (Fin n) =>
          B.card.factorial * (n - B.card).factorial) (fun _ _ => Nat.zero_le _) hA
        omega
      have h𝒜sub : 𝒜 ⊆ (Finset.univ : Finset (Fin n)).powersetCard k :=
        Finset.sdiff_eq_empty_iff_subset.mp hempty
      exact Finset.card_le_card h𝒜sub
  · rintro ⟨k, hk, rfl⟩
    exact lym_powersetCard_sum hk

private theorem factorial_mul_middle_le {n j : ℕ} (hj : j ≤ n) :
    (n / 2).factorial * (n - n / 2).factorial ≤ j.factorial * (n - j).factorial := by
  have hmid : n / 2 ≤ n := Nat.div_le_self n 2
  have hpos : 0 < n.choose j := Nat.choose_pos hj
  have h1 : n.choose j * ((n / 2).factorial * (n - n / 2).factorial) ≤
      n.choose j * (j.factorial * (n - j).factorial) := by
    calc n.choose j * ((n / 2).factorial * (n - n / 2).factorial)
        ≤ n.choose (n / 2) * ((n / 2).factorial * (n - n / 2).factorial) :=
          Nat.mul_le_mul_right _ (Nat.choose_le_middle j n)
      _ = n.factorial := by rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hmid]
      _ = n.choose j * (j.factorial * (n - j).factorial) := by
          rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hj]
  exact Nat.le_of_mul_le_mul_left h1 hpos

private theorem choose_lt_choose_succ_of_lt_half {n j : ℕ} (hj : j < n / 2) :
    n.choose j < n.choose (j + 1) := by
  have h1 : n.choose j * (n - j) = n.choose (j + 1) * (j + 1) := by
    have := Nat.choose_succ_right_eq n j
    linarith
  have hpos : 0 < n.choose j := Nat.choose_pos (by omega)
  have hgt : j + 1 < n - j := by omega
  have h2 : n.choose j * (j + 1) < n.choose (j + 1) * (j + 1) := by
    rw [← h1]
    exact Nat.mul_lt_mul_of_pos_left hgt hpos
  exact Nat.lt_of_mul_lt_mul_right h2

private theorem choose_lt_middle_of_lt_half {n j : ℕ} (hj : j < n / 2) :
    n.choose j < n.choose (n / 2) := by
  have haux : ∀ d : ℕ, j + d + 1 ≤ n / 2 → n.choose j < n.choose (j + d + 1) := by
    intro d
    induction d with
    | zero =>
      intro hle
      exact choose_lt_choose_succ_of_lt_half (by omega)
    | succ d ih =>
      intro hle
      exact lt_trans (ih (by omega)) (choose_lt_choose_succ_of_lt_half (by omega))
  have h1 := haux (n / 2 - (j + 1)) (by omega)
  have heq : j + (n / 2 - (j + 1)) + 1 = n / 2 := by omega
  rwa [heq] at h1

/-- **Sperner's equality characterization:** `𝒜.card = n.choose (n / 2)` holds iff `𝒜` is the
middle layer `n / 2`, or `n` is odd and `𝒜` is the upper-middle layer `n / 2 + 1`. -/
theorem sperner_antichain_card_eq_iff {n : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))) :
    𝒜.card = n.choose (n / 2) ↔
      𝒜 = (Finset.univ : Finset (Fin n)).powersetCard (n / 2) ∨
        (n % 2 = 1 ∧ 𝒜 = (Finset.univ : Finset (Fin n)).powersetCard (n / 2 + 1)) := by
  have hmid : n / 2 ≤ n := Nat.div_le_self n 2
  constructor
  · intro hcard
    have hlym_eq : ∑ A ∈ 𝒜, A.card.factorial * (n - A.card).factorial = n.factorial := by
      refine le_antisymm (lym_factorial_sum_le h𝒜) ?_
      calc n.factorial
          = n.choose (n / 2) * ((n / 2).factorial * (n - n / 2).factorial) := by
            rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hmid]
        _ = ∑ _A ∈ 𝒜, (n / 2).factorial * (n - n / 2).factorial := by
            rw [Finset.sum_const, smul_eq_mul, hcard]
        _ ≤ ∑ A ∈ 𝒜, A.card.factorial * (n - A.card).factorial :=
            Finset.sum_le_sum fun A _ => factorial_mul_middle_le (by
              simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ A)
    obtain ⟨k, hk, h𝒜eq⟩ := (lym_factorial_sum_eq_iff h𝒜).mp hlym_eq
    have hchk : n.choose k = n.choose (n / 2) := by
      rw [← hcard, h𝒜eq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    by_cases hlt : k < n / 2
    · exact absurd hchk (choose_lt_middle_of_lt_half hlt).ne
    · by_cases heq1 : k = n / 2
      · exact Or.inl (heq1 ▸ h𝒜eq)
      · have hnk_lt : n - k < n / 2 ∨ (n % 2 = 1 ∧ k = n / 2 + 1) := by omega
        rcases hnk_lt with hlt' | ⟨hodd, hk'⟩
        · rw [← Nat.choose_symm hk] at hchk
          exact absurd hchk (choose_lt_middle_of_lt_half hlt').ne
        · exact Or.inr ⟨hodd, hk' ▸ h𝒜eq⟩
  · rintro (rfl | ⟨hodd, rfl⟩)
    · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      have hsym : n - (n / 2 + 1) = n / 2 := by omega
      rw [← Nat.choose_symm (by omega : n / 2 + 1 ≤ n), hsym]

/-! ### 2. Kruskal–Katona Theorem, Binomial Cascades, Lovász Bound, and `f`-Vectors -/

/-- Initial segment of the first `m` subsets in `Finset.univ.powersetCard k` under Mathlib's
colexicographic order `toColex`. -/
@[expose] def colexInitSeg (n k m : ℕ) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard k).filter fun A =>
    (((Finset.univ : Finset (Fin n)).powersetCard k).filter
      fun B => toColex B < toColex A).card < m

/-- Predicate asserting that `as = [a_k, …, a_t]` (`t ≥ 1`) is a valid strictly decreasing
`k`-binomial cascade representation `m = ∑ C(a_r, r)` with `a_r ≥ r`. -/
@[expose] def IsBinomCascade (k m : ℕ) (as : List ℕ) : Prop :=
  as.length ≤ k ∧
    (∀ i j : Fin as.length, i < j → as[j.val] < as[i.val]) ∧
    (∀ i : Fin as.length, k - i.val ≤ as[i.val]) ∧
    (∑ i : Fin as.length, (as[i.val]).choose (k - i.val)) = m

/-- Computable canonical `k`-binomial cascade of `m` (`[]` when `k = 0` or `m = 0`). -/
@[expose] def binomCascade : ℕ → ℕ → List ℕ
  | 0, _ => []
  | _, 0 => []
  | k + 1, m + 1 =>
    let a := ((Finset.range (m + k + 2)).filter fun x => x.choose (k + 1) ≤ m + 1).sup id
    a :: binomCascade k (m + 1 - a.choose (k + 1))

/-- Kruskal–Katona `1`-step cascade shadow operator `∂_k(m) = ∑ C(a_r, r - 1)`. -/
@[expose] def cascadeShadow (k m : ℕ) : ℕ :=
  let as := binomCascade k m
  ∑ i : Fin as.length, (as[i.val]).choose (k - 1 - i.val)

/-- Kruskal–Katona `s`-step iterated cascade shadow operator `∂_k^{(s)}(m)`. -/
@[expose] def cascadeIterShadow (k s m : ℕ) : ℕ :=
  let as := binomCascade k m
  ∑ i : Fin as.length, if s + i.val ≤ k then (as[i.val]).choose (k - i.val - s) else 0

/-- Strict colexicographic order on `Finset (Fin n)` agrees with strict inequality of binary codes
`∑ i ∈ A, 2 ^ i.val`, and `colexInitSeg n k m` has exact cardinality `min m (n.choose k)`. -/
theorem toColex_lt_iff_sum_two_pow_lt_and_card_colexInitSeg (n k m : ℕ) :
    (∀ A B : Finset (Fin n),
      toColex A < toColex B ↔ (∑ i ∈ A, 2 ^ i.val) < ∑ i ∈ B, 2 ^ i.val) ∧
      (colexInitSeg n k m).card = min m (n.choose k) := by
  constructor
  · intro A B
    rw [← Finset.Colex.toColex_image_lt_toColex_image Fin.val_strictMono,
      ← Finset.geomSum_lt_geomSum_iff_toColex_lt_toColex (n := 2) le_rfl,
      Finset.sum_image (fun _ _ _ _ h => Fin.ext h),
      Finset.sum_image (fun _ _ _ _ h => Fin.ext h)]
  · have h := card_filter_rank_lt ((Finset.univ : Finset (Fin n)).powersetCard k)
      (fun A B => toColex A < toColex B)
      (fun _ => lt_irrefl _) (fun _ _ _ => lt_trans)
      (fun A B hne => lt_or_gt_of_ne (fun h => hne (toColex_inj.mp h))) m
    simpa only [colexInitSeg, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] using h

private theorem isInitSeg_colexInitSeg (n k m : ℕ) :
    Finset.Colex.IsInitSeg (colexInitSeg n k m) k := by
  refine ⟨fun A hA => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).left).right,
    fun A B hA ⟨hBA, hBk⟩ => ?_⟩
  have hBm : B ∈ (Finset.univ : Finset (Fin n)).powersetCard k :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ B, hBk⟩
  refine Finset.mem_filter.mpr ⟨hBm, lt_of_le_of_lt ?_ (Finset.mem_filter.mp hA).right⟩
  refine Finset.card_le_card fun C hC => ?_
  rw [Finset.mem_filter] at hC ⊢
  exact ⟨hC.left, lt_trans hC.right hBA⟩

private theorem colexInitSeg_mono {n k m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    colexInitSeg n k m₁ ⊆ colexInitSeg n k m₂ := fun _ hA =>
  Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hA).left,
    lt_of_lt_of_le (Finset.mem_filter.mp hA).right h⟩

private theorem isBinomCascade_cons_iff {k m a : ℕ} {bs : List ℕ} :
    IsBinomCascade (k + 1) m (a :: bs) ↔
      k + 1 ≤ a ∧ (∀ j : Fin bs.length, bs[j.val] < a) ∧
        a.choose (k + 1) ≤ m ∧ IsBinomCascade k (m - a.choose (k + 1)) bs := by
  constructor
  · rintro ⟨hlen, hdec, hge, hsum⟩
    have ha_ge : k + 1 ≤ a := by
      have := hge ⟨0, by simp⟩
      simpa using this
    have hlt_a : ∀ j : Fin bs.length, bs[j.val] < a := fun j => by
      have := hdec ⟨0, by simp⟩ ⟨j.val + 1, by simp [j.isLt]⟩
        (Fin.mk_lt_mk.mpr (Nat.zero_lt_succ _))
      simpa using this
    have hsum_split :
        a.choose (k + 1) + ∑ j : Fin bs.length, (bs[j.val]).choose (k - j.val) = m := by
      have h1 := Fin.sum_univ_succ (f := fun i : Fin (a :: bs).length =>
        ((a :: bs)[i.val]).choose (k + 1 - i.val))
      simpa [Nat.succ_sub_succ] using h1.symm.trans hsum
    refine ⟨ha_ge, hlt_a, by omega, by simp at hlen; omega, ?_, ?_, by omega⟩
    · intro i j hij
      have := hdec ⟨i.val + 1, by simp [i.isLt]⟩ ⟨j.val + 1, by simp [j.isLt]⟩
        (Fin.mk_lt_mk.mpr (Nat.add_lt_add_right hij 1))
      simpa using this
    · intro i
      have := hge ⟨i.val + 1, by simp [i.isLt]⟩
      simpa [Nat.succ_sub_succ] using this
  · rintro ⟨ha_ge, hlt_a, hale, hlen, hdec, hge, hsum⟩
    refine ⟨by simp; omega, ?_, ?_, ?_⟩
    · intro i j hij
      rcases i with ⟨_ | i', hi⟩ <;> rcases j with ⟨_ | j', hj⟩
      · exact absurd hij (lt_irrefl _)
      · simpa using hlt_a ⟨j', by simp at hj; omega⟩
      · exact absurd hij (Nat.not_lt_zero _)
      · simpa using hdec ⟨i', by simp at hi; omega⟩ ⟨j', by simp at hj; omega⟩
          (Fin.mk_lt_mk.mpr (by simpa using hij))
    · intro i
      rcases i with ⟨_ | i', hi⟩
      · simpa using ha_ge
      · simpa [Nat.succ_sub_succ] using hge ⟨i', by simp at hi; omega⟩
    · have h1 := Fin.sum_univ_succ (n := bs.length) (f := fun i : Fin (bs.length + 1) =>
        ((a :: bs)[i.val]'(by simp [i.isLt])).choose (k + 1 - i.val))
      change ∑ i : Fin (bs.length + 1),
        ((a :: bs)[i.val]'(by simp [i.isLt])).choose (k + 1 - i.val) = m
      rw [h1]
      simp only [Fin.val_zero, List.getElem_cons_zero, Nat.sub_zero, Fin.val_succ,
        List.getElem_cons_succ, Nat.succ_sub_succ]
      change a.choose (k + 1) + ∑ j : Fin bs.length, (bs[j.val]).choose (k - j.val) = m
      omega

private theorem isBinomCascade_lt_choose {r m a : ℕ} {bs : List ℕ}
    (h : IsBinomCascade r m bs) (hlt : ∀ j : Fin bs.length, bs[j.val] < a) (hra : r ≤ a) :
    m < a.choose r := by
  induction bs generalizing r m a with
  | nil =>
    rcases h with ⟨_, _, _, hsum⟩
    have hm0 : m = 0 := by simpa using hsum.symm
    rw [hm0]
    exact Nat.choose_pos hra
  | cons b cs ih =>
    rcases r with _ | r'
    · rcases h with ⟨hlen, _, _, _⟩; simp at hlen
    · obtain ⟨hb_ge, hcs_lt, hble, hcs⟩ := isBinomCascade_cons_iff.mp h
      have hba : b < a := hlt ⟨0, by simp⟩
      have hsub_lt : m - b.choose (r' + 1) < b.choose r' :=
        ih hcs hcs_lt (by omega)
      calc m = b.choose (r' + 1) + (m - b.choose (r' + 1)) := (Nat.add_sub_of_le hble).symm
        _ < b.choose (r' + 1) + b.choose r' := Nat.add_lt_add_left hsub_lt _
        _ = (b + 1).choose (r' + 1) := by rw [Nat.choose_succ_succ, add_comm]
        _ ≤ a.choose (r' + 1) := Nat.choose_le_choose _ hba

private theorem greedy_binom_spec (k m : ℕ) :
    let a := ((Finset.range (m + k + 2)).filter fun x => x.choose (k + 1) ≤ m + 1).sup id
    k + 1 ≤ a ∧ a.choose (k + 1) ≤ m + 1 ∧ m + 1 < (a + 1).choose (k + 1) := by
  let S := (Finset.range (m + k + 2)).filter fun x => x.choose (k + 1) ≤ m + 1
  let a := S.sup id
  have hk_mem : k + 1 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), by rw [Nat.choose_self]; omega⟩
  have ha_ge : k + 1 ≤ a := Finset.le_sup (f := id) hk_mem
  have ha_mem : a ∈ S := by
    have hne : S.Nonempty := ⟨k + 1, hk_mem⟩
    have hle : ∀ x ∈ S, x ≤ a := fun x hx => Finset.le_sup (f := id) hx
    have hmax : S.max' hne = a := le_antisymm (hle _ (Finset.max'_mem S hne))
      (Finset.sup_le fun x hx => Finset.le_max' S x hx)
    exact hmax ▸ Finset.max'_mem S hne
  have ha_le : a.choose (k + 1) ≤ m + 1 := (Finset.mem_filter.mp ha_mem).right
  have ha_lt_range : a < m + k + 2 := Finset.mem_range.mp (Finset.mem_filter.mp ha_mem).left
  have htop_big : ∀ k' : ℕ, m + 2 ≤ (m + k' + 2).choose (k' + 1) := by
    intro k'
    induction k' with
    | zero => simp
    | succ k'' ih =>
      have hstep : (m + (k'' + 1) + 2).choose (k'' + 1 + 1) =
          (m + k'' + 2).choose (k'' + 1) + (m + k'' + 2).choose (k'' + 1 + 1) := by
        rw [show m + (k'' + 1) + 2 = (m + k'' + 2) + 1 by omega]
        exact Nat.choose_succ_succ (m + k'' + 2) (k'' + 1)
      omega
  have ha1_gt : m + 1 < (a + 1).choose (k + 1) := by
    rcases (Nat.succ_le_of_lt ha_lt_range).eq_or_lt with heq | hlt
    · have := htop_big k
      rw [show a + 1 = m + k + 2 from heq]; omega
    · by_contra hnot
      have hmem1 : a + 1 ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, by omega⟩
      have hle1 : a + 1 ≤ a := Finset.le_sup (f := id) hmem1
      omega
  exact ⟨ha_ge, ha_le, ha1_gt⟩

private theorem isBinomCascade_binomCascade (k m : ℕ) (hk : 1 ≤ k ∨ m = 0) :
    IsBinomCascade k m (binomCascade k m) := by
  induction k generalizing m with
  | zero =>
    have hm : m = 0 := by omega
    subst hm
    refine ⟨by simp [binomCascade], fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
    exact Finset.sum_empty
  | succ k ih =>
    cases m with
    | zero =>
      refine ⟨by simp [binomCascade], fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
      exact Finset.sum_empty
    | succ m' =>
      rw [binomCascade, isBinomCascade_cons_iff]
      set a := ((Finset.range (m' + k + 2)).filter fun x => x.choose (k + 1) ≤ m' + 1).sup id
      obtain ⟨ha_ge, ha_le, ha1_gt⟩ := greedy_binom_spec k m'
      have hrem_lt : m' + 1 - a.choose (k + 1) < a.choose k := by
        have hstep : (a + 1).choose (k + 1) = a.choose k + a.choose (k + 1) :=
          Nat.choose_succ_succ a k
        dsimp only [a] at hstep ⊢
        omega
      have hsub_ok : 1 ≤ k ∨ m' + 1 - a.choose (k + 1) = 0 := by
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · right
          have h1 : a.choose 0 = 1 := Nat.choose_zero_right a
          omega
        · exact Or.inl hkpos
      have hrec := ih (m' + 1 - a.choose (k + 1)) hsub_ok
      refine ⟨ha_ge, fun j => ?_, ha_le, hrec⟩
      have hlen_pos : 0 < (binomCascade k (m' + 1 - a.choose (k + 1))).length :=
        lt_of_le_of_lt (Nat.zero_le _) j.isLt
      by_contra hnot
      have hle_a : a ≤ (binomCascade k (m' + 1 - a.choose (k + 1)))[j.val] := by omega
      have hj0 : a ≤ (binomCascade k (m' + 1 - a.choose (k + 1)))[0]'hlen_pos := by
        rcases Nat.eq_zero_or_pos j.val with hjz | hjpos
        · simpa [hjz] using hle_a
        · exact le_trans hle_a (le_of_lt (hrec.right.left ⟨0, hlen_pos⟩ j
            (Fin.mk_lt_mk.mpr hjpos)))
      have hch_le : a.choose k ≤ m' + 1 - a.choose (k + 1) := by
        calc a.choose k
            ≤ ((binomCascade k (m' + 1 - a.choose (k + 1)))[0]'hlen_pos).choose k :=
              Nat.choose_le_choose k hj0
          _ ≤ ∑ i : Fin (binomCascade k (m' + 1 - a.choose (k + 1))).length,
              ((binomCascade k (m' + 1 - a.choose (k + 1)))[i.val]).choose (k - i.val) := by
              have hmem0 : (⟨0, hlen_pos⟩ : Fin (binomCascade k _).length) ∈ Finset.univ :=
                Finset.mem_univ _
              simpa using Finset.single_le_sum (f := fun i : Fin (binomCascade k _).length =>
                ((binomCascade k _)[i.val]).choose (k - i.val)) (fun _ _ => Nat.zero_le _) hmem0
          _ = m' + 1 - a.choose (k + 1) := hrec.right.right.right
      omega

/-- **Existence and uniqueness of `k`-binomial cascade representations.** -/
theorem existsUnique_isBinomCascade {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    IsBinomCascade k m (binomCascade k m) ∧
      ((binomCascade k m ≠ []) ↔ 1 ≤ m) ∧
      ∀ as : List ℕ, IsBinomCascade k m as → as = binomCascade k m := by
  have hex : IsBinomCascade k m (binomCascade k m) := isBinomCascade_binomCascade k m (Or.inl hk)
  have hne : (binomCascade k m ≠ []) ↔ 1 ≤ m := by
    cases k with
    | zero => omega
    | succ k' =>
      cases m with
      | zero => simp [binomCascade]
      | succ m' => simp [binomCascade]
  have huniq : ∀ k m (as : List ℕ), IsBinomCascade k m as → as = binomCascade k m := by
    intro k
    induction k with
    | zero =>
      intro m as has
      have hlen : as.length = 0 := Nat.eq_zero_of_le_zero has.left
      simp [List.eq_nil_of_length_eq_zero hlen, binomCascade]
    | succ k' ih =>
      intro m as has
      cases m with
      | zero =>
        cases as with
        | nil => simp [binomCascade]
        | cons a bs =>
          obtain ⟨ha_ge, _, hale, _⟩ := isBinomCascade_cons_iff.mp has
          have hpos : 0 < a.choose (k' + 1) := Nat.choose_pos ha_ge
          omega
      | succ m' =>
        cases as with
        | nil =>
          have hsum := has.right.right.right
          simp at hsum
        | cons a bs =>
          obtain ⟨ha_ge, hlt_a, hale, hbs⟩ := isBinomCascade_cons_iff.mp has
          set g := ((Finset.range (m' + k' + 2)).filter fun x => x.choose (k' + 1) ≤ m' + 1).sup id
          obtain ⟨hg_ge, hg_le, hg1_gt⟩ := greedy_binom_spec k' m'
          have ha1_gt : m' + 1 < (a + 1).choose (k' + 1) := by
            have hrem : m' + 1 - a.choose (k' + 1) < a.choose k' :=
              isBinomCascade_lt_choose hbs hlt_a (by omega)
            have hstep : (a + 1).choose (k' + 1) = a.choose k' + a.choose (k' + 1) :=
              Nat.choose_succ_succ a k'
            omega
          have hag : a = g := by
            by_contra hne_ag
            rcases lt_or_gt_of_ne hne_ag with hlt | hgt
            · have : (a + 1).choose (k' + 1) ≤ g.choose (k' + 1) := Nat.choose_le_choose _ hlt
              dsimp only [g] at this; omega
            · have : (g + 1).choose (k' + 1) ≤ a.choose (k' + 1) := Nat.choose_le_choose _ hgt
              dsimp only [g] at this; omega
          have hbs' : IsBinomCascade k' (m' + 1 - g.choose (k' + 1)) bs := by rwa [hag] at hbs
          rw [hag, binomCascade]
          exact congrArg (List.cons g) (ih _ _ hbs')
  exact ⟨hex, hne, huniq k m⟩

private theorem binomCascade_choose {k a : ℕ} (hk : 1 ≤ k) (hka : k ≤ a) :
    binomCascade k (a.choose k) = [a] := by
  symm
  refine (existsUnique_isBinomCascade hk (a.choose k)).right.right [a] ?_
  refine ⟨by simp [hk], fun i j hij => ?_, fun i => ?_, ?_⟩
  · have hi : i.val < 1 := i.isLt
    have hj : j.val < 1 := j.isLt
    omega
  · have hi : i.val = 0 := by have : i.val < 1 := i.isLt; omega
    simpa [hi] using hka
  · change ∑ i : Fin 1, ([a][i.val]'(by simp)).choose (k - i.val) = a.choose k
    rw [Fin.sum_univ_one]
    simp

private theorem cascadeShadow_of_eq {k m : ℕ} {as : List ℕ} (h : binomCascade k m = as) :
    cascadeShadow k m = ∑ i : Fin as.length, (as[i.val]).choose (k - 1 - i.val) := by
  cases h; rfl

private theorem cascadeIterShadow_of_eq {k s m : ℕ} {as : List ℕ} (h : binomCascade k m = as) :
    cascadeIterShadow k s m =
      ∑ i : Fin as.length, if s + i.val ≤ k then (as[i.val]).choose (k - i.val - s) else 0 := by
  cases h; rfl

private theorem cascadeShadow_zero (k : ℕ) : cascadeShadow k 0 = 0 := by
  cases k <;> rw [cascadeShadow_of_eq (as := []) (by simp [binomCascade])] <;> simp

private theorem cascadeIterShadow_zero (k s : ℕ) : cascadeIterShadow k s 0 = 0 := by
  cases k <;> rw [cascadeIterShadow_of_eq (as := []) (by simp [binomCascade])] <;> simp

private theorem cascadeIterShadow_one_eq_cascadeShadow {k m : ℕ} (hk : 1 ≤ k) :
    cascadeIterShadow k 1 m = cascadeShadow k m := by
  simp only [cascadeIterShadow, cascadeShadow]
  have hlen := (existsUnique_isBinomCascade hk m).left.left
  refine Finset.sum_congr rfl fun i _ => ?_
  have hle : 1 + i.val ≤ k := by have := i.isLt; omega
  rw [ite_eq_left hle]
  congr 1; omega

private theorem cascadeIterShadow_self_of_pos {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    cascadeIterShadow k k m = 1 := by
  have hne : binomCascade k m ≠ [] := ((existsUnique_isBinomCascade hk m).right.left).mpr hm
  have hlen_pos : 0 < (binomCascade k m).length := List.length_pos_of_ne_nil hne
  simp only [cascadeIterShadow]
  rw [Finset.sum_eq_single (⟨0, hlen_pos⟩ : Fin (binomCascade k m).length)]
  · simp
  · intro i _ hne0
    have hpos : 0 < i.val := Nat.pos_of_ne_zero fun h => hne0 (Fin.ext h)
    have hnot : ¬ (k + i.val ≤ k) := by omega
    simp only [hnot, ↓reduceIte]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

private theorem cascadeIterShadow_cons {k s m a : ℕ} {bs : List ℕ}
    (hs : s ≤ k) (h : binomCascade (k + 1) m = a :: bs) :
    cascadeIterShadow (k + 1) s m = a.choose (k + 1 - s) +
      ∑ j : Fin bs.length, if s + j.val ≤ k then (bs[j.val]).choose (k - j.val - s) else 0 := by
  rw [cascadeIterShadow_of_eq h]
  change (∑ i : Fin (bs.length + 1),
    if s + i.val ≤ k + 1 then ((a :: bs)[i.val]'(by simp [i.isLt])).choose (k + 1 - i.val - s)
    else 0) = _
  rw [Fin.sum_univ_succ]
  have h0 : s ≤ k + 1 := by omega
  simp only [Fin.val_zero, add_zero, h0, ↓reduceIte, List.getElem_cons_zero, Nat.sub_zero,
    Fin.val_succ, List.getElem_cons_succ, Nat.succ_sub_succ]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : s + j.val ≤ k
  · have hj' : s + (j.val + 1) ≤ k + 1 := by omega
    simp only [hj, hj', ↓reduceIte]
  · have hj' : ¬ (s + (j.val + 1) ≤ k + 1) := by omega
    simp only [hj, hj', ↓reduceIte]

private theorem sum_range_two_pow_lt (n : ℕ) : ∑ j ∈ Finset.range n, 2 ^ j < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private theorem colexInitSeg_eq_powersetCard {n k m : ℕ} (hm : n.choose k ≤ m) :
    colexInitSeg n k m = (Finset.univ : Finset (Fin n)).powersetCard k := by
  refine Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) ?_
  rw [(toColex_lt_iff_sum_two_pow_lt_and_card_colexInitSeg n k m).right,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, min_eq_right hm]

private theorem notMem_image_castSucc_last {n : ℕ} (B : Finset (Fin n)) :
    Fin.last n ∉ B.image Fin.castSucc := fun hm => by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
  exact (Fin.castSucc_lt_last i).ne hi

private theorem eq_insert_last_of_mem_last {n : ℕ} {C : Finset (Fin (n + 1))}
    (hClast : Fin.last n ∈ C) :
    let BC : Finset (Fin n) := Finset.univ.filter fun i => i.castSucc ∈ C
    C = insert (Fin.last n) (BC.image Fin.castSucc) ∧ C.card = BC.card + 1 := by
  let BC : Finset (Fin n) := Finset.univ.filter fun i => i.castSucc ∈ C
  have hC_eq : C = insert (Fin.last n) (BC.image Fin.castSucc) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_image, BC, Finset.mem_filter, Finset.mem_univ,
      true_and]
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [true_or, hClast]
    · simp only [(Fin.castSucc_lt_last i).ne, false_or]
      exact ⟨fun h => ⟨i, h, rfl⟩, fun ⟨i', hi', hEq⟩ => Fin.castSucc_injective n hEq ▸ hi'⟩
  refine ⟨hC_eq, ?_⟩
  conv_lhs => rw [hC_eq]
  rw [Finset.card_insert_of_notMem (notMem_image_castSucc_last BC),
    Finset.card_image_of_injective _ (Fin.castSucc_injective n)]

private theorem eq_colexInitSeg_of_isInitSeg_card {n k m : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hhi : m ≤ n.choose k) (hinit : Finset.Colex.IsInitSeg ℱ k) (hcard : ℱ.card = m) :
    colexInitSeg n k m = ℱ := by
  have hcard_lhs : (colexInitSeg n k m).card = m := by
    rw [(toColex_lt_iff_sum_two_pow_lt_and_card_colexInitSeg n k m).right, min_eq_left hhi]
  rcases (isInitSeg_colexInitSeg n k m).total hinit with h1 | h2
  · exact Finset.eq_of_subset_of_card_le h1 (by omega)
  · exact (Finset.eq_of_subset_of_card_le h2 (by omega)).symm

private theorem eq_image_castSucc_of_notMem_last {n : ℕ} {C : Finset (Fin (n + 1))}
    (hClast : Fin.last n ∉ C) :
    let BC : Finset (Fin n) := Finset.univ.filter fun i => i.castSucc ∈ C
    C = BC.image Fin.castSucc ∧ BC.card = C.card := by
  let BC : Finset (Fin n) := Finset.univ.filter fun i => i.castSucc ∈ C
  have hC_eq : C = BC.image Fin.castSucc := by
    ext j
    simp only [Finset.mem_image, BC, Finset.mem_filter, Finset.mem_univ, true_and]
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [hClast, false_iff, not_exists, not_and]
      intro i _; exact (Fin.castSucc_lt_last i).ne
    · exact ⟨fun h => ⟨i, h, rfl⟩, fun ⟨i', hi', hEq⟩ => Fin.castSucc_injective n hEq ▸ hi'⟩
  refine ⟨hC_eq, ?_⟩
  rw [← Finset.card_image_of_injective BC (Fin.castSucc_injective n), ← hC_eq]

private theorem colexInitSeg_succ_split {n k m : ℕ} (hk : 1 ≤ k) (hlo : n.choose k ≤ m)
    (hhi : m ≤ (n + 1).choose k) :
    colexInitSeg (n + 1) k m =
      ((Finset.univ : Finset (Fin n)).powersetCard k).image (Finset.image Fin.castSucc) ∪
      (colexInitSeg n (k - 1) (m - n.choose k)).image
        (fun B => insert (Fin.last n) (B.image Fin.castSucc)) := by
  set L := ((Finset.univ : Finset (Fin n)).powersetCard k).image (Finset.image Fin.castSucc)
  set R := (colexInitSeg n (k - 1) (m - n.choose k)).image
    (fun B => insert (Fin.last n) (B.image Fin.castSucc))
  have hinj_cast : Function.Injective (Finset.image (Fin.castSucc : Fin n → Fin (n + 1))) :=
    Finset.image_injective (Fin.castSucc_injective n)
  have hinj_ins : Function.Injective
      (fun B : Finset (Fin n) => insert (Fin.last n) (B.image Fin.castSucc)) := by
    intro B₁ B₂ h
    have hnot : ∀ B : Finset (Fin n), Fin.last n ∉ B.image Fin.castSucc := fun B hm => by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
      exact (Fin.castSucc_lt_last i).ne hi
    have her := congrArg (fun S => S.erase (Fin.last n)) h
    rw [Finset.erase_insert (hnot B₁), Finset.erase_insert (hnot B₂)] at her
    exact hinj_cast her
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro A hAL hAR
    obtain ⟨B₁, _, rfl⟩ := Finset.mem_image.mp hAL
    obtain ⟨B₂, _, hEq⟩ := Finset.mem_image.mp hAR
    have hmem : Fin.last n ∈ B₁.image Fin.castSucc :=
      hEq ▸ Finset.mem_insert_self (Fin.last n) _
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    exact (Fin.castSucc_lt_last i).ne hi
  have hcard_union : (L ∪ R).card = m := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj_cast,
      Finset.card_image_of_injective _ hinj_ins, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, (toColex_lt_iff_sum_two_pow_lt_and_card_colexInitSeg n (k - 1) _).right]
    have hrem : m - n.choose k ≤ n.choose (k - 1) := by
      cases k with
      | zero => omega
      | succ k' =>
        have hstep : (n + 1).choose (k' + 1) = n.choose k' + n.choose (k' + 1) :=
          Nat.choose_succ_succ n k'
        have hsub : k' + 1 - 1 = k' := rfl
        rw [hsub]
        omega
    rw [min_eq_left hrem]
    omega
  have hLR_init : Finset.Colex.IsInitSeg (L ∪ R) k := by
    refine ⟨?_, ?_⟩
    · intro A hA
      rcases Finset.mem_union.mp hA with hAL | hAR
      · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hAL
        rw [Finset.card_image_of_injective _ (Fin.castSucc_injective n)]
        exact (Finset.mem_powersetCard.mp hB).right
      · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hAR
        have hnot : Fin.last n ∉ B.image Fin.castSucc := fun hm => by
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
          exact (Fin.castSucc_lt_last i).ne hi
        rw [Finset.card_insert_of_notMem hnot,
          Finset.card_image_of_injective _ (Fin.castSucc_injective n),
          (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).left).right]
        omega
    · intro A C hA ⟨hCA, hCk⟩
      by_cases hClast : Fin.last n ∈ C
      · have hAlast : Fin.last n ∈ A := by
          by_contra hnot
          have hlt_pow : (∑ i ∈ A, 2 ^ i.val) < ∑ i ∈ C, 2 ^ i.val := by
            have hA_lt : (∑ i ∈ A, 2 ^ i.val) < 2 ^ n := by
              have hsub : A.image Fin.val ⊆ Finset.range n := fun j hj => by
                obtain ⟨i, hiA, rfl⟩ := Finset.mem_image.mp hj
                exact Finset.mem_range.mpr (lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt)
                  (fun h => hnot ((Fin.ext (by simpa only [Fin.val_last] using h) :
                    i = Fin.last n) ▸ hiA)))
              have h1 : (∑ i ∈ A, 2 ^ i.val) = ∑ j ∈ A.image Fin.val, 2 ^ j :=
                (Finset.sum_image (fun _ _ _ _ h => Fin.ext h)).symm
              rw [h1]
              calc ∑ j ∈ A.image Fin.val, 2 ^ j
                  ≤ ∑ j ∈ Finset.range n, 2 ^ j :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
                _ < 2 ^ n := sum_range_two_pow_lt n
            have hC_ge : 2 ^ n ≤ ∑ i ∈ C, 2 ^ i.val := by
              simpa only [Fin.val_last] using
                Finset.single_le_sum (f := fun i : Fin (n + 1) => 2 ^ i.val)
                  (fun _ _ => Nat.zero_le _) hClast
            omega
          have hAC := ((toColex_lt_iff_sum_two_pow_lt_and_card_colexInitSeg (n + 1) k m).left
            A C).mpr hlt_pow
          exact lt_asymm hCA hAC
        have hAR : A ∈ R := by
          rcases Finset.mem_union.mp hA with hAL | hAR
          · obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hAL
            obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hAlast
            exact absurd hi (Fin.castSucc_lt_last i).ne
          · exact hAR
        obtain ⟨BA, hBA, rfl⟩ := Finset.mem_image.mp hAR
        obtain ⟨hC_eq, hC_card⟩ := eq_insert_last_of_mem_last hClast
        set BC : Finset (Fin n) := Finset.univ.filter fun i => i.castSucc ∈ C
        have hBC_card : BC.card = k - 1 := by omega
        have hBC_lt : toColex BC < toColex BA := by
          rw [← Finset.Colex.toColex_image_lt_toColex_image
              (fun _ _ h => Fin.castSucc_lt_castSucc_iff.mpr h)]
          rw [hC_eq] at hCA
          have hsum := ((toColex_lt_iff_sum_two_pow_lt_and_card_colexInitSeg (n + 1) k m).left
            _ _).mp hCA
          rw [Finset.sum_insert (notMem_image_castSucc_last BC),
            Finset.sum_insert (notMem_image_castSucc_last BA)] at hsum
          refine ((toColex_lt_iff_sum_two_pow_lt_and_card_colexInitSeg (n + 1) k m).left _ _).mpr ?_
          change (∑ i ∈ BC.image Fin.castSucc, 2 ^ i.val) < ∑ i ∈ BA.image Fin.castSucc, 2 ^ i.val
          omega
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨BC, (isInitSeg_colexInitSeg n (k - 1) (m - n.choose k)).right hBA ⟨hBC_lt, hBC_card⟩,
            hC_eq.symm⟩)
      · obtain ⟨hC_eq, hBC_card⟩ := eq_image_castSucc_of_notMem_last hClast
        exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨_, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hBC_card.trans hCk⟩, hC_eq.symm⟩)
  exact eq_colexInitSeg_of_isInitSeg_card hhi hLR_init hcard_union

private theorem colexInitSeg_succ_of_le {n k m : ℕ} (hm : m ≤ n.choose k) :
    colexInitSeg (n + 1) k m = (colexInitSeg n k m).image (Finset.image Fin.castSucc) := by
  set L := (colexInitSeg n k m).image (Finset.image Fin.castSucc)
  have hinj : Function.Injective (Finset.image (Fin.castSucc : Fin n → Fin (n + 1))) :=
    Finset.image_injective (Fin.castSucc_injective n)
  have hL_card : L.card = m := by
    rw [Finset.card_image_of_injective _ hinj,
      (toColex_lt_iff_sum_two_pow_lt_and_card_colexInitSeg n k m).right, min_eq_left hm]
  have hL_init : Finset.Colex.IsInitSeg L k := by
    refine ⟨?_, ?_⟩
    · intro A hA
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
      rw [Finset.card_image_of_injective _ (Fin.castSucc_injective n)]
      exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).left).right
    · intro A C hA ⟨hCA, hCk⟩
      obtain ⟨BA, hBA, rfl⟩ := Finset.mem_image.mp hA
      have hClast : Fin.last n ∉ C := by
        intro hmem
        have hlt := ((toColex_lt_iff_sum_two_pow_lt_and_card_colexInitSeg (n + 1) k m).left
          C (BA.image Fin.castSucc)).mp hCA
        have hC_ge : 2 ^ n ≤ ∑ i ∈ C, 2 ^ i.val := by
          simpa only [Fin.val_last] using
            Finset.single_le_sum (f := fun i : Fin (n + 1) => 2 ^ i.val)
              (fun _ _ => Nat.zero_le _) hmem
        have hA_lt : (∑ i ∈ BA.image Fin.castSucc, 2 ^ i.val) < 2 ^ n := by
          rw [Finset.sum_image (fun _ _ _ _ h => Fin.castSucc_injective n h)]
          have hsub : BA.image Fin.val ⊆ Finset.range n := fun j hj => by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
            exact Finset.mem_range.mpr i.isLt
          have h1 : (∑ i ∈ BA, 2 ^ (i.castSucc).val) = ∑ j ∈ BA.image Fin.val, 2 ^ j := by
            simpa only [Fin.val_castSucc] using
              (Finset.sum_image (f := fun j => 2 ^ j) (g := Fin.val)
                (fun _ _ _ _ h => Fin.ext h)).symm
          rw [h1]
          calc ∑ j ∈ BA.image Fin.val, 2 ^ j
              ≤ ∑ j ∈ Finset.range n, 2 ^ j :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
            _ < 2 ^ n := sum_range_two_pow_lt n
        omega
      obtain ⟨hC_eq, hBC_card⟩ := eq_image_castSucc_of_notMem_last hClast
      have hBC_lt : toColex (Finset.univ.filter fun i : Fin n => i.castSucc ∈ C) < toColex BA := by
        rw [← Finset.Colex.toColex_image_lt_toColex_image
            (fun _ _ h => Fin.castSucc_lt_castSucc_iff.mpr h), ← hC_eq]
        exact hCA
      exact Finset.mem_image.mpr
        ⟨_, (isInitSeg_colexInitSeg n k m).right hBA ⟨hBC_lt, hBC_card.trans hCk⟩, hC_eq.symm⟩
  exact eq_colexInitSeg_of_isInitSeg_card
    (hm.trans (Nat.choose_le_choose k (Nat.le_succ n))) hL_init hL_card

private theorem shadow_image_castSucc {n : ℕ} (𝒜 : Finset (Finset (Fin n))) :
    ∂ (𝒜.image (Finset.image (Fin.castSucc : Fin n → Fin (n + 1)))) =
      (∂ 𝒜).image (Finset.image Fin.castSucc) := by
  ext C
  simp only [Finset.mem_shadow_iff, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨A, hA, rfl⟩, y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    refine ⟨A.erase x, ⟨A, hA, x, hx, rfl⟩, ?_⟩
    rw [Finset.image_erase (Fin.castSucc_injective n)]
  · rintro ⟨_, ⟨A, hA, x, hx, rfl⟩, rfl⟩
    refine ⟨A.image Fin.castSucc, ⟨A, hA, rfl⟩, x.castSucc, Finset.mem_image_of_mem _ hx, ?_⟩
    rw [Finset.image_erase (Fin.castSucc_injective n)]

private theorem shadow_iterate_image_castSucc {n : ℕ} (s : ℕ) (𝒜 : Finset (Finset (Fin n))) :
    ∂^[s] (𝒜.image (Finset.image (Fin.castSucc : Fin n → Fin (n + 1)))) =
      (∂^[s] 𝒜).image (Finset.image Fin.castSucc) := by
  induction s generalizing 𝒜 with
  | zero => simp
  | succ s ih =>
    simp only [Function.iterate_succ_apply, shadow_image_castSucc, ih]

private theorem shadow_iterate_powersetCard {n k s : ℕ} (hsk : s ≤ k) (hkn : k ≤ n) :
    ∂^[s] ((Finset.univ : Finset (Fin n)).powersetCard k) =
      (Finset.univ : Finset (Fin n)).powersetCard (k - s) := by
  ext B
  rw [Finset.mem_shadow_iterate_iff_exists_sdiff, Finset.mem_powersetCard]
  constructor
  · rintro ⟨A, hA, hBA, hsdiff⟩
    have hAc := (Finset.mem_powersetCard.mp hA).right
    have hadd := Finset.card_sdiff_add_card_eq_card hBA
    exact ⟨Finset.subset_univ _, by omega⟩
  · rintro ⟨_, hBc⟩
    obtain ⟨A, hBA, _, hAc⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ B)
      (by omega : B.card ≤ k) (by simpa only [Finset.card_univ, Fintype.card_fin] using hkn)
    refine ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hAc⟩, hBA, ?_⟩
    rw [Finset.card_sdiff_of_subset hBA, hAc, hBc]
    omega

private theorem shadow_iterate_union {α : Type*} [DecidableEq α] (s : ℕ)
    (𝒜 ℬ : Finset (Finset α)) :
    ∂^[s] (𝒜 ∪ ℬ) = ∂^[s] 𝒜 ∪ ∂^[s] ℬ := by
  ext C
  simp only [Finset.mem_union, Finset.mem_shadow_iterate_iff_exists_sdiff]
  constructor
  · rintro ⟨A, hA | hA, hCA, hsd⟩
    · exact Or.inl ⟨A, hA, hCA, hsd⟩
    · exact Or.inr ⟨A, hA, hCA, hsd⟩
  · rintro (⟨A, hA, hCA, hsd⟩ | ⟨A, hA, hCA, hsd⟩)
    · exact ⟨A, Or.inl hA, hCA, hsd⟩
    · exact ⟨A, Or.inr hA, hCA, hsd⟩

private theorem card_shadow_iterate_colexInitSeg_le (n k s m : ℕ) :
    (∂^[s] (colexInitSeg n k m)).card ≤ n.choose (k - s) := by
  calc (∂^[s] (colexInitSeg n k m)).card
      ≤ ((Finset.univ : Finset (Fin n)).powersetCard (k - s)).card := by
        refine Finset.card_le_card fun B hB => ?_
        obtain ⟨A, hA, hBA, hsd⟩ := Finset.mem_shadow_iterate_iff_exists_sdiff.mp hB
        have hAc : A.card = k := (isInitSeg_colexInitSeg n k m).left hA
        have hadd := Finset.card_sdiff_add_card_eq_card hBA
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by omega⟩
    _ = n.choose (k - s) := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private theorem shadow_iterate_colexInitSeg_aux (n : ℕ) :
    ∀ k s m : ℕ, 1 ≤ s → s ≤ k → m ≤ n.choose k →
      ∂^[s] (colexInitSeg n k m) = colexInitSeg n (k - s) (cascadeIterShadow k s m) ∧
        (∂^[s] (colexInitSeg n k m)).card = cascadeIterShadow k s m := by
  induction n with
  | zero =>
    intro k s m hs hsk hm
    have hch0 : Nat.choose 0 k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hm0 : m = 0 := by omega
    subst hm0
    have he1 : colexInitSeg 0 k 0 = ∅ := by simp [colexInitSeg]
    have he2 : colexInitSeg 0 (k - s) 0 = ∅ := by simp [colexInitSeg]
    rw [cascadeIterShadow_zero, he1, he2, Finset.shadow_iterate_empty]
    simp
  | succ n ih =>
    intro k s m hs hsk hm
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · have he1 : colexInitSeg (n + 1) k 0 = ∅ := by simp [colexInitSeg]
      have he2 : colexInitSeg (n + 1) (k - s) 0 = ∅ := by simp [colexInitSeg]
      rw [cascadeIterShadow_zero, he1, he2, Finset.shadow_iterate_empty]
      simp
    · rcases le_or_gt m (n.choose k) with hle | hgt
      · obtain ⟨hsh, hcard⟩ := ih k s m hs hsk hle
        have hcs_le : cascadeIterShadow k s m ≤ n.choose (k - s) :=
          hcard ▸ card_shadow_iterate_colexInitSeg_le n k s m
        rw [colexInitSeg_succ_of_le hle, shadow_iterate_image_castSucc, hsh,
          ← colexInitSeg_succ_of_le hcs_le]
        refine ⟨rfl, ?_⟩
        rw [(toColex_lt_iff_sum_two_pow_lt_and_card_colexInitSeg (n + 1) (k - s) _).right,
          min_eq_left (hcs_le.trans (Nat.choose_le_choose _ (Nat.le_succ n)))]
      · have hkn1 : k ≤ n + 1 := by
          by_contra hlt
          rw [Nat.choose_eq_zero_of_lt (by omega)] at hm
          omega
        rcases hsk.eq_or_lt with rfl | hsk_lt
        · -- `s = k` and `m ≥ 1`: `∂^[k]` is `{∅}` of size `1 = cascadeIterShadow k k m`
          have hsh_eq : ∂^[s] (colexInitSeg (n + 1) s m) = {∅} := by
            ext B
            rw [Finset.mem_shadow_iterate_iff_exists_sdiff, Finset.mem_singleton]
            constructor
            · rintro ⟨A, hA, hBA, hsd⟩
              have hAc : A.card = s := (isInitSeg_colexInitSeg (n + 1) s m).left hA
              have hadd := Finset.card_sdiff_add_card_eq_card hBA
              exact Finset.card_eq_zero.mp (by omega)
            · rintro rfl
              have hne : (colexInitSeg (n + 1) s m).Nonempty := by
                rw [← Finset.card_pos,
                  (toColex_lt_iff_sum_two_pow_lt_and_card_colexInitSeg (n + 1) s m).right,
                  min_eq_left hm]
                omega
              obtain ⟨A, hA⟩ := hne
              have hAc : A.card = s := (isInitSeg_colexInitSeg (n + 1) s m).left hA
              exact ⟨A, hA, Finset.empty_subset A, by simp [hAc]⟩
          have h0 : colexInitSeg (n + 1) 0 1 = {∅} := by
            rw [colexInitSeg_eq_powersetCard (by simp)]
            simp
          rw [Nat.sub_self, cascadeIterShadow_self_of_pos hs hmpos, hsh_eq, h0]
          simp
        · -- `1 ≤ s < k`, so `k = k' + 1` with `s ≤ k'`
          obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          rcases hm.eq_or_lt with rfl | hmlt
          · have hcas : binomCascade (k' + 1) ((n + 1).choose (k' + 1)) = [n + 1] :=
              binomCascade_choose (by omega) hkn1
            have hcs : cascadeIterShadow (k' + 1) s ((n + 1).choose (k' + 1)) =
                (n + 1).choose (k' + 1 - s) := by
              rw [cascadeIterShadow_of_eq hcas]
              change (∑ i : Fin 1,
                if s + i.val ≤ k' + 1 then ([n + 1][i.val]'(by simp)).choose
                  (k' + 1 - i.val - s) else 0) = _
              rw [Fin.sum_univ_one]
              simp only [Fin.val_zero, add_zero, hsk, ↓reduceIte, List.getElem_cons_zero,
                Nat.sub_zero]
            rw [colexInitSeg_eq_powersetCard le_rfl, shadow_iterate_powersetCard (by omega) hkn1,
              hcs, colexInitSeg_eq_powersetCard le_rfl]
            refine ⟨rfl, ?_⟩
            rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
          · let m' := m - n.choose (k' + 1)
            have hstep_n : (n + 1).choose (k' + 1) = n.choose k' + n.choose (k' + 1) :=
              Nat.choose_succ_succ n k'
            have hm'_pos : 1 ≤ m' := by omega
            have hm'_le : m' ≤ n.choose k' := by omega
            have hkn : k' + 1 ≤ n := by
              by_contra hlt
              have hzero : n.choose (k' + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
              have hne1 : n + 1 = k' + 1 := by omega
              rw [hne1, Nat.choose_self] at hmlt
              omega
            have hcas_eq : binomCascade (k' + 1) m = n :: binomCascade k' m' := by
              symm
              refine (existsUnique_isBinomCascade (k := k' + 1) (by omega) m).right.right _ ?_
              rw [isBinomCascade_cons_iff]
              have hrec := (existsUnique_isBinomCascade (k := k') (by omega) m').left
              refine ⟨hkn, fun j => ?_, hgt.le, hrec⟩
              have hlen_pos : 0 < (binomCascade k' m').length :=
                lt_of_le_of_lt (Nat.zero_le _) j.isLt
              by_contra hnot
              have hle_n : n ≤ (binomCascade k' m')[j.val] := by omega
              have hj0 : n ≤ (binomCascade k' m')[0]'hlen_pos := by
                rcases Nat.eq_zero_or_pos j.val with hjz | hjpos
                · simpa [hjz] using hle_n
                · exact le_trans hle_n (le_of_lt (hrec.right.left ⟨0, hlen_pos⟩ j
                    (Fin.mk_lt_mk.mpr hjpos)))
              have hch : n.choose k' ≤ m' := by
                calc n.choose k'
                    ≤ ((binomCascade k' m')[0]'hlen_pos).choose k' :=
                      Nat.choose_le_choose _ hj0
                  _ ≤ ∑ i : Fin (binomCascade k' m').length,
                      ((binomCascade k' m')[i.val]).choose (k' - i.val) := by
                      simpa using Finset.single_le_sum
                        (f := fun i : Fin (binomCascade k' m').length =>
                          ((binomCascade k' m')[i.val]).choose (k' - i.val))
                        (fun _ _ => Nat.zero_le _)
                        (Finset.mem_univ (⟨0, hlen_pos⟩ : Fin _))
                  _ = m' := hrec.right.right.right
              omega
            have hcs_split : cascadeIterShadow (k' + 1) s m =
                n.choose (k' + 1 - s) + cascadeIterShadow k' s m' :=
              cascadeIterShadow_cons (by omega) hcas_eq
            obtain ⟨hsh_rec, hcard_rec⟩ := ih k' s m' hs (by omega) hm'_le
            have hcs_rec_le : cascadeIterShadow k' s m' ≤ n.choose (k' - s) :=
              hcard_rec ▸ card_shadow_iterate_colexInitSeg_le n k' s m'
            have hsh_union : ∂^[s] (colexInitSeg (n + 1) (k' + 1) m) =
                ((Finset.univ : Finset (Fin n)).powersetCard (k' + 1 - s)).image
                  (Finset.image Fin.castSucc) ∪
                (∂^[s] (colexInitSeg n k' m')).image
                  (fun C => insert (Fin.last n) (C.image Fin.castSucc)) := by
              rw [colexInitSeg_succ_split (by omega) hgt.le hmlt.le, shadow_iterate_union,
                shadow_iterate_image_castSucc, shadow_iterate_powersetCard (by omega) hkn]
              ext D
              simp only [Finset.mem_union, Finset.mem_image,
                Finset.mem_shadow_iterate_iff_exists_sdiff]
              constructor
              · rintro (hL | ⟨A, ⟨B, hB, rfl⟩, hDA, hsd⟩)
                · exact Or.inl hL
                · by_cases hDlast : Fin.last n ∈ D
                  · right
                    obtain ⟨hD_eq, hcardD⟩ := eq_insert_last_of_mem_last hDlast
                    set DC : Finset (Fin n) := Finset.univ.filter fun i => i.castSucc ∈ D
                    have hDC_sub : DC ⊆ B := fun i hi => by
                      have him : i.castSucc ∈ insert (Fin.last n) (B.image Fin.castSucc) :=
                        hDA (Finset.mem_filter.mp hi).right
                      rcases Finset.mem_insert.mp him with h | h
                      · exact absurd h (Fin.castSucc_lt_last i).ne
                      · obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp h
                        exact Fin.castSucc_injective n hji ▸ hj
                    have hcardB :
                        (insert (Fin.last n) (B.image Fin.castSucc)).card = B.card + 1 := by
                      rw [Finset.card_insert_of_notMem (notMem_image_castSucc_last B),
                        Finset.card_image_of_injective _ (Fin.castSucc_injective n)]
                    have hsdB : (B \ DC).card = s := by
                      have h1 := Finset.card_sdiff_add_card_eq_card hDA
                      have h2 := Finset.card_sdiff_add_card_eq_card hDC_sub
                      omega
                    exact ⟨DC, ⟨B, hB, hDC_sub, hsdB⟩, hD_eq.symm⟩
                  · left
                    obtain ⟨hD_eq, hDC_eq⟩ := eq_image_castSucc_of_notMem_last hDlast
                    have hBc : B.card = k' := (isInitSeg_colexInitSeg n k' m').left hB
                    have hcardA : (insert (Fin.last n) (B.image Fin.castSucc)).card = k' + 1 := by
                      rw [Finset.card_insert_of_notMem (notMem_image_castSucc_last B),
                        Finset.card_image_of_injective _ (Fin.castSucc_injective n), hBc]
                    have hDC_card :
                        (Finset.univ.filter fun i : Fin n => i.castSucc ∈ D).card = k' + 1 - s := by
                      have h1 := Finset.card_sdiff_add_card_eq_card hDA
                      rw [hcardA, hsd] at h1
                      omega
                    exact ⟨_, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hDC_card⟩,
                      hD_eq.symm⟩
              · rintro (hL | ⟨C, ⟨B, hB, hCB, hsd⟩, rfl⟩)
                · exact Or.inl hL
                · right
                  have hsub : insert (Fin.last n) (C.image Fin.castSucc) ⊆
                      insert (Fin.last n) (B.image Fin.castSucc) :=
                    Finset.insert_subset_insert _ (Finset.image_subset_image hCB)
                  have hsd' : (insert (Fin.last n) (B.image Fin.castSucc) \
                      insert (Fin.last n) (C.image Fin.castSucc)).card = s := by
                    rw [Finset.card_sdiff_of_subset hsub,
                      Finset.card_insert_of_notMem (notMem_image_castSucc_last B),
                      Finset.card_insert_of_notMem (notMem_image_castSucc_last C),
                      Finset.card_image_of_injective _ (Fin.castSucc_injective n),
                      Finset.card_image_of_injective _ (Fin.castSucc_injective n)]
                    have h2 := Finset.card_sdiff_add_card_eq_card hCB
                    omega
                  exact ⟨insert (Fin.last n) (B.image Fin.castSucc), ⟨B, hB, rfl⟩, hsub, hsd'⟩
            have hcs_le_succ : cascadeIterShadow (k' + 1) s m ≤ (n + 1).choose (k' + 1 - s) := by
              have hsub_eq : k' + 1 - s = (k' - s) + 1 := by omega
              have hstep_s : (n + 1).choose ((k' - s) + 1) =
                  n.choose (k' - s) + n.choose ((k' - s) + 1) :=
                Nat.choose_succ_succ n (k' - s)
              rw [hcs_split, hsub_eq, hstep_s, ← hsub_eq]
              omega
            rw [hsh_union, hsh_rec]
            have hrhs := colexInitSeg_succ_split (n := n) (k := k' + 1 - s)
              (m := cascadeIterShadow (k' + 1) s m) (by omega) (by omega) hcs_le_succ
            have hsub_m : cascadeIterShadow (k' + 1) s m - n.choose (k' + 1 - s) =
                cascadeIterShadow k' s m' := by omega
            have hsub_k : k' + 1 - s - 1 = k' - s := by omega
            rw [hsub_m, hsub_k] at hrhs
            rw [← hrhs]
            refine ⟨rfl, ?_⟩
            rw [(toColex_lt_iff_sum_two_pow_lt_and_card_colexInitSeg (n + 1) (k' + 1 - s) _).right,
              min_eq_left hcs_le_succ]

/-- **Exact shadow of colex initial segments:** `∂ (colexInitSeg n k m)` and iterated shadows
`∂^[s] (colexInitSeg n k m)` are themselves colex initial segments with exact cascade cardinalities.
-/
theorem shadow_colexInitSeg_eq {n k m : ℕ} (hk : 1 ≤ k) (hm : m ≤ n.choose k) :
    ∂ (colexInitSeg n k m) = colexInitSeg n (k - 1) (cascadeShadow k m) ∧
      (∂ (colexInitSeg n k m)).card = cascadeShadow k m ∧
      ∀ s : ℕ, 1 ≤ s → s ≤ k →
        ∂^[s] (colexInitSeg n k m) = colexInitSeg n (k - s) (cascadeIterShadow k s m) ∧
          (∂^[s] (colexInitSeg n k m)).card = cascadeIterShadow k s m := by
  have h1 := shadow_iterate_colexInitSeg_aux n k 1 m le_rfl hk hm
  rw [Function.iterate_one, cascadeIterShadow_one_eq_cascadeShadow hk] at h1
  exact ⟨h1.left, h1.right, fun s hs hsk => shadow_iterate_colexInitSeg_aux n k s m hs hsk hm⟩

private theorem kruskal_katona_prep {n k : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : 𝒜 ⊆ (Finset.univ : Finset (Fin n)).powersetCard k) :
    𝒜.card ≤ n.choose k ∧ (𝒜 : Set (Finset (Fin n))).Sized k ∧
      (colexInitSeg n k 𝒜.card).card ≤ 𝒜.card := by
  have hcard_le : 𝒜.card ≤ n.choose k := by
    calc 𝒜.card ≤ ((Finset.univ : Finset (Fin n)).powersetCard k).card := Finset.card_le_card h𝒜
      _ = n.choose k := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hsized : (𝒜 : Set (Finset (Fin n))).Sized k := fun A hA =>
    (Finset.mem_powersetCard.mp (h𝒜 hA)).right
  have hCcard : (colexInitSeg n k 𝒜.card).card ≤ 𝒜.card := by
    rw [(toColex_lt_iff_sum_two_pow_lt_and_card_colexInitSeg n k 𝒜.card).right,
      min_eq_left hcard_le]
  exact ⟨hcard_le, hsized, hCcard⟩

/-- **Kruskal–Katona theorem (numerical cascade form):** `colexInitSeg n k 𝒜.card` minimizes shadow
cardinality, attaining exact lower bound `cascadeShadow k 𝒜.card`. -/
theorem kruskal_katona_shadow {n k : ℕ} (hk : 1 ≤ k) {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : 𝒜 ⊆ (Finset.univ : Finset (Fin n)).powersetCard k) :
    (∂ (colexInitSeg n k 𝒜.card)).card ≤ (∂ 𝒜).card ∧
      cascadeShadow k 𝒜.card ≤ (∂ 𝒜).card := by
  obtain ⟨hcard_le, hsized, hCcard⟩ := kruskal_katona_prep h𝒜
  have hkk : (∂ (colexInitSeg n k 𝒜.card)).card ≤ (∂ 𝒜).card :=
    Finset.kruskal_katona hsized hCcard (isInitSeg_colexInitSeg n k 𝒜.card)
  have heq := (shadow_colexInitSeg_eq hk hcard_le).right.left
  exact ⟨hkk, heq ▸ hkk⟩

/-- **Iterated `s`-step Kruskal–Katona theorem (numerical cascade form).** -/
theorem kruskal_katona_shadow_iterate {n k s : ℕ} (hs : 1 ≤ s) (hsk : s ≤ k)
    {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : 𝒜 ⊆ (Finset.univ : Finset (Fin n)).powersetCard k) :
    (∂^[s] (colexInitSeg n k 𝒜.card)).card ≤ (∂^[s] 𝒜).card ∧
      cascadeIterShadow k s 𝒜.card ≤ (∂^[s] 𝒜).card := by
  obtain ⟨hcard_le, hsized, hCcard⟩ := kruskal_katona_prep h𝒜
  have hkk : (∂^[s] (colexInitSeg n k 𝒜.card)).card ≤ (∂^[s] 𝒜).card :=
    Finset.iterated_kk hsized hCcard (isInitSeg_colexInitSeg n k 𝒜.card)
  have heq := ((shadow_colexInitSeg_eq (by omega) hcard_le).right.right s hs hsk).right
  exact ⟨hkk, heq ▸ hkk⟩

private theorem cascadeIterShadow_mono {k s u v : ℕ} (hs : 1 ≤ s) (hsk : s ≤ k) (huv : u ≤ v) :
    cascadeIterShadow k s u ≤ cascadeIterShadow k s v := by
  let N := v + k
  have hv_le : v ≤ N.choose k := by
    have h1 : ∀ a b : ℕ, 1 ≤ b → a ≤ (a + b).choose b := by
      intro a b hb
      induction b with
      | zero => omega
      | succ b' ih =>
        cases b' with
        | zero => simp
        | succ b'' =>
          have hstep : (a + (b'' + 1 + 1)).choose (b'' + 1 + 1) =
              (a + (b'' + 1)).choose (b'' + 1) + (a + (b'' + 1)).choose (b'' + 1 + 1) :=
            Nat.choose_succ_succ (a + (b'' + 1)) (b'' + 1)
          have := ih (by omega)
          omega
    exact h1 v k (by omega)
  have hu_le : u ≤ N.choose k := huv.trans hv_le
  rw [← ((shadow_colexInitSeg_eq (n := N) (by omega) hu_le).right.right s hs hsk).right,
    ← ((shadow_colexInitSeg_eq (n := N) (by omega) hv_le).right.right s hs hsk).right]
  refine Finset.card_le_card ?_
  have hmono : ∀ t : ℕ, ∀ 𝒜 ℬ : Finset (Finset (Fin N)), 𝒜 ⊆ ℬ → ∂^[t] 𝒜 ⊆ ∂^[t] ℬ := by
    intro t
    induction t with
    | zero => intro _ _ h; exact h
    | succ t ih =>
      intro 𝒜 ℬ h
      simp only [Function.iterate_succ_apply]
      exact ih _ _ (Finset.shadow_mono h)
  exact hmono s _ _ (colexInitSeg_mono huv)

private theorem cascadeShadow_mono {k u v : ℕ} (hk : 1 ≤ k) (huv : u ≤ v) :
    cascadeShadow k u ≤ cascadeShadow k v := by
  rw [← cascadeIterShadow_one_eq_cascadeShadow hk, ← cascadeIterShadow_one_eq_cascadeShadow hk]
  exact cascadeIterShadow_mono le_rfl hk huv

/-- **Lovász's integer-binomial shadow theorem** without upper ground-set cap `x ≤ n` and including
nonempty families with `x < k`. -/
theorem lovasz_choose_le_shadow_iterate {n k s x : ℕ} (hs : 1 ≤ s) (hsk : s ≤ k)
    {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : 𝒜 ⊆ (Finset.univ : Finset (Fin n)).powersetCard k)
    (hcard : x.choose k ≤ 𝒜.card) (hx : k ≤ x ∨ 1 ≤ 𝒜.card) :
    x.choose (k - s) ≤ (∂^[s] 𝒜).card := by
  rcases le_or_gt k x with hkx | hxk
  · have hcas : binomCascade k (x.choose k) = [x] := binomCascade_choose (by omega) hkx
    have hiter_eq : cascadeIterShadow k s (x.choose k) = x.choose (k - s) := by
      rw [cascadeIterShadow_of_eq hcas]
      change (∑ i : Fin 1,
        if s + i.val ≤ k then ([x][i.val]'(by simp)).choose (k - i.val - s) else 0) = _
      rw [Fin.sum_univ_one]
      simp only [Fin.val_zero, add_zero, hsk, ↓reduceIte, List.getElem_cons_zero, Nat.sub_zero]
    calc x.choose (k - s)
        = cascadeIterShadow k s (x.choose k) := hiter_eq.symm
      _ ≤ cascadeIterShadow k s 𝒜.card := cascadeIterShadow_mono hs hsk hcard
      _ ≤ (∂^[s] 𝒜).card := (kruskal_katona_shadow_iterate hs hsk h𝒜).right
  · have hpos : 1 ≤ 𝒜.card := hx.resolve_left (by omega)
    obtain ⟨A, hA⟩ := Finset.card_pos.mp (by omega : 0 < 𝒜.card)
    have hAc : A.card = k := (Finset.mem_powersetCard.mp (h𝒜 hA)).right
    have hsub : A.powersetCard (k - s) ⊆ ∂^[s] 𝒜 := by
      intro B hB
      obtain ⟨hBA, hBc⟩ := Finset.mem_powersetCard.mp hB
      rw [Finset.mem_shadow_iterate_iff_exists_sdiff]
      refine ⟨A, hA, hBA, ?_⟩
      rw [Finset.card_sdiff_of_subset hBA, hAc, hBc]
      omega
    calc x.choose (k - s)
        ≤ k.choose (k - s) := Nat.choose_le_choose _ (by omega)
      _ = (A.powersetCard (k - s)).card := by rw [Finset.card_powersetCard, hAc]
      _ ≤ (∂^[s] 𝒜).card := Finset.card_le_card hsub

private theorem cascadeShadow_le_layer_prev {n k : ℕ} {Δ : Finset (Finset (Fin n))}
    (hΔ : IsLowerSet (Δ : Set (Finset (Fin n)))) :
    cascadeShadow (k + 1) (Δ.filter fun A => A.card = k + 1).card ≤
      (Δ.filter fun A => A.card = k).card := by
  let L := Δ.filter fun A => A.card = k + 1
  have hLsub : L ⊆ (Finset.univ : Finset (Fin n)).powersetCard (k + 1) := fun A hA =>
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hA).right⟩
  have hsh_sub : ∂ L ⊆ Δ.filter fun A => A.card = k := by
    intro B hB
    obtain ⟨A, hAL, x, hx, rfl⟩ := Finset.mem_shadow_iff.mp hB
    have hAΔ : A ∈ Δ := (Finset.mem_filter.mp hAL).left
    have hAc : A.card = k + 1 := (Finset.mem_filter.mp hAL).right
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_coe.mp (hΔ (Finset.erase_subset x A) (Finset.mem_coe.mpr hAΔ)), ?_⟩
    rw [Finset.card_erase_of_mem hx, hAc]
    rfl
  exact (kruskal_katona_shadow (by omega) hLsub).right.trans (Finset.card_le_card hsh_sub)

/-- **Kruskal–Katona `f`-vector theorem on `Fin n`** for finite abstract simplicial complexes
(`IsLowerSet (Δ : Set (Finset (Fin n)))`). -/
theorem kruskal_katona_fVector_fin_iff (n : ℕ) (f : Fin (n + 1) → ℕ) :
    (∃ Δ : Finset (Finset (Fin n)),
      IsLowerSet (Δ : Set (Finset (Fin n))) ∧
        ∀ k : Fin (n + 1), (Δ.filter fun A => A.card = k.val).card = f k) ↔
      (∀ k : Fin (n + 1), f k ≤ n.choose k.val) ∧
        ∀ k : Fin n, cascadeShadow (k.val + 1) (f k.succ) ≤ f k.castSucc := by
  constructor
  · rintro ⟨Δ, hΔ, hf⟩
    refine ⟨fun k => ?_, fun k => ?_⟩
    · rw [← hf k]
      calc (Δ.filter fun A => A.card = k.val).card
          ≤ ((Finset.univ : Finset (Fin n)).powersetCard k.val).card := by
            refine Finset.card_le_card fun A hA =>
              Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hA).right⟩
        _ = n.choose k.val := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    · rw [← hf k.succ, ← hf k.castSucc]
      exact cascadeShadow_le_layer_prev hΔ
  · rintro ⟨hle, hcas⟩
    let Δ : Finset (Finset (Fin n)) :=
      Finset.univ.biUnion fun k : Fin (n + 1) => colexInitSeg n k.val (f k)
    have hlayer : ∀ k : Fin (n + 1), Δ.filter (fun A => A.card = k.val) =
        colexInitSeg n k.val (f k) := by
      intro k
      ext A
      simp only [Δ, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨j, hAj⟩, hAc⟩
        have hAjc : A.card = j.val := (isInitSeg_colexInitSeg n j.val (f j)).left hAj
        have hjk : j = k := Fin.ext (by omega)
        exact hjk ▸ hAj
      · intro hAk
        exact ⟨⟨k, hAk⟩, (isInitSeg_colexInitSeg n k.val (f k)).left hAk⟩
    refine ⟨Δ, ?_, fun k => ?_⟩
    · have herase : ∀ A ∈ Δ, ∀ x ∈ A, A.erase x ∈ Δ := by
        intro A hA x hx
        obtain ⟨k, _, hAk⟩ := Finset.mem_biUnion.mp hA
        have hAc : A.card = k.val := (isInitSeg_colexInitSeg n k.val (f k)).left hAk
        have hkpos : 1 ≤ k.val := by
          have : 0 < A.card := Finset.card_pos.mpr ⟨x, hx⟩
          omega
        let k' : Fin n := ⟨k.val - 1, by have := k.isLt; omega⟩
        have hks : k'.succ = k := Fin.ext (by simp only [Fin.val_succ, k']; omega)
        have hmem_sh : A.erase x ∈ ∂ (colexInitSeg n (k'.val + 1) (f k'.succ)) := by
          rw [Finset.mem_shadow_iff]
          have hAk' : A ∈ colexInitSeg n (k'.val + 1) (f k'.succ) := by
            rw [← Fin.val_succ, hks]; exact hAk
          exact ⟨A, hAk', x, hx, rfl⟩
        have hsh_eq := (shadow_colexInitSeg_eq (n := n) (k := k'.val + 1) (m := f k'.succ)
          (by omega) (by simpa only [Fin.val_succ] using hle k'.succ)).left
        rw [hsh_eq, Nat.add_sub_cancel] at hmem_sh
        exact Finset.mem_biUnion.mpr ⟨k'.castSucc, Finset.mem_univ _,
          colexInitSeg_mono (hcas k') hmem_sh⟩
      intro A B hBA hA
      have hA' : A ∈ Δ := Finset.mem_coe.mp hA
      have haux : ∀ d : ℕ, ∀ B : Finset (Fin n), B ⊆ A → (A \ B).card = d → B ∈ Δ := by
        intro d
        induction d with
        | zero =>
          intro B hBA hsdiff
          have hsub : A ⊆ B := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hsdiff)
          exact Finset.Subset.antisymm hBA hsub ▸ hA'
        | succ d ih =>
          intro B hBA hsdiff
          obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (A \ B).card)
          have hxA : x ∈ A := (Finset.mem_sdiff.mp hx).left
          have hxB : x ∉ B := (Finset.mem_sdiff.mp hx).right
          have hins_sub : insert x B ⊆ A := Finset.insert_subset hxA hBA
          have hsd' : (A \ insert x B).card = d := by
            have h1 : A \ insert x B = (A \ B).erase x := by
              ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
              tauto
            rw [h1, Finset.card_erase_of_mem hx, hsdiff]
            omega
          have hmem_ins : insert x B ∈ Δ := ih (insert x B) hins_sub hsd'
          have her := herase (insert x B) hmem_ins x (Finset.mem_insert_self x B)
          rwa [Finset.erase_insert hxB] at her
      exact Finset.mem_coe.mpr (haux (A \ B).card B hBA rfl)
    · rw [hlayer k, (toColex_lt_iff_sum_two_pow_lt_and_card_colexInitSeg n k.val (f k)).right,
        min_eq_left (hle k)]

private theorem cascadeShadow_gt_choose_of_gt {r n m : ℕ} (hr : 2 ≤ r) (hm : n.choose r < m) :
    n.choose (r - 1) < cascadeShadow r m := by
  have h1 : n.choose r + 1 ≤ m := by omega
  have hmono : cascadeShadow r (n.choose r + 1) ≤ cascadeShadow r m :=
    cascadeShadow_mono (by omega) h1
  refine lt_of_lt_of_le ?_ hmono
  rcases le_or_gt r n with hrn | hnr
  · have hcas : binomCascade r (n.choose r + 1) = [n, r - 1] := by
      symm
      refine (existsUnique_isBinomCascade (by omega) (n.choose r + 1)).right.right [n, r - 1] ?_
      cases r with
      | zero => omega
      | succ r' =>
        rw [isBinomCascade_cons_iff]
        have h1' : n.choose (r' + 1) + 1 - n.choose (r' + 1) = 1 := by omega
        rw [h1']
        refine ⟨hrn, fun j => by
          have hj : j.val = 0 := by
            have := j.isLt; simp only [List.length_cons, List.length_nil] at this; omega
          simp only [hj, List.getElem_cons_zero]; omega, by omega, ?_⟩
        have hbase := binomCascade_choose (k := r') (a := r') (by omega) le_rfl
        rw [Nat.choose_self] at hbase
        simpa [hbase] using (existsUnique_isBinomCascade (k := r') (by omega) 1).left
    have hval : cascadeShadow r (n.choose r + 1) = n.choose (r - 1) + (r - 1).choose (r - 2) := by
      rw [cascadeShadow_of_eq hcas]
      change (∑ i : Fin 2, ([n, r - 1][i.val]'(by simp [i.isLt])).choose (r - 1 - i.val)) = _
      rw [Fin.sum_univ_two]
      simp only [Fin.val_zero, Nat.sub_zero, List.getElem_cons_zero, Fin.val_one,
        List.getElem_cons_succ]
      congr 1
    have hpos : 0 < (r - 1).choose (r - 2) := Nat.choose_pos (by omega)
    omega
  · have hch0 : n.choose r = 0 := Nat.choose_eq_zero_of_lt hnr
    rw [hch0, zero_add]
    have hcas : binomCascade r 1 = [r] := by
      simpa [Nat.choose_self] using binomCascade_choose (k := r) (a := r) (by omega) le_rfl
    have hval : cascadeShadow r 1 = r := by
      rw [cascadeShadow_of_eq hcas]
      change (∑ i : Fin 1, ([r][i.val]'(by simp)).choose (r - 1 - i.val)) = _
      rw [Fin.sum_univ_one]
      simp only [Fin.val_zero, Nat.sub_zero, List.getElem_cons_zero]
      rw [← Nat.choose_symm (by omega : r - 1 ≤ r), show r - (r - 1) = 1 by omega,
        Nat.choose_one_right]
    rw [hval]
    rcases (Nat.succ_le_of_lt hnr).eq_or_lt with hEq | hlt
    · have h1 : n.choose (r - 1) = 1 := by
        have : r - 1 = n := by omega
        rw [this, Nat.choose_self]
      omega
    · have h0 : n.choose (r - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      omega

/-- **Kruskal–Katona–Schützenberger unbounded-ground-set `f`-vector theorem** for finite abstract
simplicial complexes (`IsLowerSet (Δ : Set (Finset (Fin n)))`). -/
theorem kruskal_katona_fVector_exists_iff (d : ℕ) (f : Fin (d + 1) → ℕ) :
    (∃ (n : ℕ) (Δ : Finset (Finset (Fin n))),
      IsLowerSet (Δ : Set (Finset (Fin n))) ∧
        ∀ k : Fin (d + 1), (Δ.filter fun A => A.card = k.val).card = f k) ↔
      f ⟨0, Nat.zero_lt_succ d⟩ ≤ 1 ∧
        ∀ k : Fin d, cascadeShadow (k.val + 1) (f k.succ) ≤ f k.castSucc := by
  constructor
  · rintro ⟨n, Δ, hΔ, hf⟩
    refine ⟨?_, fun k => ?_⟩
    · rw [← hf ⟨0, Nat.zero_lt_succ d⟩]
      calc (Δ.filter fun A => A.card = 0).card
          ≤ ((Finset.univ : Finset (Fin n)).powersetCard 0).card := by
            refine Finset.card_le_card fun A hA =>
              Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hA).right⟩
        _ = 1 := by simp
    · rw [← hf k.succ, ← hf k.castSucc]
      exact cascadeShadow_le_layer_prev hΔ
  · rintro ⟨hf0, hcas⟩
    cases d with
    | zero =>
      refine ⟨0, colexInitSeg 0 0 (f ⟨0, by omega⟩), ?_, fun k => ?_⟩
      · intro A B hBA hA
        have hA0 : A = ∅ :=
          Finset.card_eq_zero.mp ((isInitSeg_colexInitSeg 0 0 _).left (Finset.mem_coe.mp hA))
        have hB0 : B = ∅ := Finset.subset_empty.mp (hA0 ▸ hBA)
        exact Finset.mem_coe.mpr (hB0 ▸ hA0 ▸ Finset.mem_coe.mp hA)
      · have hk0 : k = ⟨0, by omega⟩ := Fin.ext (by have := k.isLt; omega)
        subst hk0
        have hfilt : (colexInitSeg 0 0 (f ⟨0, by omega⟩)).filter (fun A => A.card = 0) =
            colexInitSeg 0 0 (f ⟨0, by omega⟩) :=
          Finset.filter_true_of_mem fun A hA => (isInitSeg_colexInitSeg 0 0 _).left hA
        rw [hfilt, (toColex_lt_iff_sum_two_pow_lt_and_card_colexInitSeg 0 0 _).right]
        simpa using hf0
    | succ d' =>
      let n := f ⟨1, by omega⟩
      have hle_choose : ∀ r : ℕ, (hr : r < d' + 2) → f ⟨r, hr⟩ ≤ n.choose r := by
        intro r
        induction r with
        | zero => intro _; simpa using hf0
        | succ r' ih =>
          intro hr
          cases r' with
          | zero => simp [n]
          | succ r'' =>
            have hprev := ih (by omega)
            by_contra hgt
            push Not at hgt
            have hgt_sh : n.choose (r'' + 1) < cascadeShadow (r'' + 2) (f ⟨r'' + 2, hr⟩) := by
              have h0 := cascadeShadow_gt_choose_of_gt (by omega : 2 ≤ r'' + 2) hgt
              have hsub1 : r'' + 2 - 1 = r'' + 1 := by omega
              rw [hsub1] at h0
              exact h0
            have h1 : cascadeShadow (r'' + 2) (f ⟨r'' + 2, hr⟩) ≤ f ⟨r'' + 1, by omega⟩ :=
              hcas ⟨r'' + 1, by omega⟩
            omega
      let g : Fin (n + 1) → ℕ := fun k =>
        if hk : k.val < d' + 2 then f ⟨k.val, hk⟩ else 0
      have hg_le : ∀ k : Fin (n + 1), g k ≤ n.choose k.val := fun k => by
        dsimp only [g]
        split_ifs with hk
        · exact hle_choose k.val hk
        · exact Nat.zero_le _
      have hg_cas : ∀ k : Fin n, cascadeShadow (k.val + 1) (g k.succ) ≤ g k.castSucc := fun k => by
        dsimp only [g]
        by_cases hk1 : k.val + 1 < d' + 2
        · have hk0 : k.val < d' + 2 := by omega
          simp only [Fin.val_succ, hk1, ↓reduceDIte, Fin.val_castSucc, hk0]
          exact hcas ⟨k.val, by omega⟩
        · simp only [Fin.val_succ, hk1, ↓reduceDIte, cascadeShadow_zero]
          exact Nat.zero_le _
      obtain ⟨Δ, hΔ, hΔf⟩ := (kruskal_katona_fVector_fin_iff n g).mpr ⟨hg_le, hg_cas⟩
      refine ⟨n, Δ, hΔ, fun k => ?_⟩
      by_cases hkn : k.val ≤ n
      · have h1 := hΔf ⟨k.val, by omega⟩
        simp only [g, k.isLt, ↓reduceDIte, Fin.eta] at h1
        exact h1
      · have hf_zero : f k = 0 := by
          have hle : f k ≤ n.choose k.val := hle_choose k.val k.isLt
          rw [Nat.choose_eq_zero_of_lt (by omega)] at hle
          omega
        rw [hf_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro A _ hAc
        have hAle : A.card ≤ n := by
          simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ A
        omega

/-! ### 3. Harper–Lindsey–Bernstein–Hart Discrete Hypercube Edge Isoperimetry -/

/-- Flip coordinate `i` of a Boolean cube vertex `x : Fin n → Bool`. -/
@[expose] def flipCubeBit {n : ℕ} (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update x i !(x i)

/-- Number of undirected hypercube edges with both endpoints inside `S`. -/
@[expose] def cubeInternalEdges {n : ℕ} (S : Finset (Fin n → Bool)) : ℕ :=
  ∑ x ∈ S, (Finset.univ.filter fun i : Fin n => x i = false ∧ flipCubeBit x i ∈ S).card

/-- Hypercube edge boundary `|∂_e S|`: number of edges leaving `S`. -/
@[expose] def cubeEdgeBoundary {n : ℕ} (S : Finset (Fin n → Bool)) : ℕ :=
  ∑ x ∈ S, (Finset.univ.filter fun i : Fin n => flipCubeBit x i ∉ S).card

/-- Computable binary-bit count (popcount) of a natural number `i`. -/
@[expose] def natPopcount (i : ℕ) : ℕ :=
  ((Finset.range i).filter fun b => i.testBit b).card

/-- Standard binary initial segment of the first `m` vertices of `Fin n → Bool`. -/
@[expose] def binaryCubeSeg (n m : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x => (∑ i : Fin n, if x i then 2 ^ i.val else 0) < m

private theorem flipCubeBit_self {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    flipCubeBit x i i = !(x i) := by
  unfold flipCubeBit
  exact Function.update_self i (!(x i)) x

private theorem flipCubeBit_of_ne {n : ℕ} (x : Fin n → Bool) {i j : Fin n} (hij : j ≠ i) :
    flipCubeBit x i j = x j := by
  unfold flipCubeBit
  exact Function.update_of_ne hij (!(x i)) x

private theorem flipCubeBit_involutive {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    flipCubeBit (flipCubeBit x i) i = x := by
  funext j
  by_cases hji : j = i
  · subst hji; simp [flipCubeBit_self]
  · simp [flipCubeBit_of_ne _ hji]

private theorem testBit_eq_false_of_le {i b : ℕ} (h : i ≤ b) : i.testBit b = false :=
  Nat.testBit_lt_two_pow (lt_of_le_of_lt h (Nat.lt_two_pow_self))

private theorem natPopcount_eq_filter_range {i N : ℕ} (h : i ≤ N) :
    natPopcount i = ((Finset.range N).filter fun b => i.testBit b).card := by
  unfold natPopcount
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hb, htb⟩; exact ⟨lt_of_lt_of_le hb h, htb⟩
  · rintro ⟨hb, htb⟩
    refine ⟨?_, htb⟩
    by_contra hge
    rw [testBit_eq_false_of_le (by omega)] at htb
    exact Bool.false_ne_true htb

private theorem natPopcount_two_mul (i : ℕ) : natPopcount (2 * i) = natPopcount i := by
  rw [natPopcount_eq_filter_range (N := 2 * i + 1) (by omega),
    natPopcount_eq_filter_range (N := 2 * i) (by omega)]
  refine Finset.card_bij (fun b _ => b - 1) ?_ ?_ ?_
  · intro b hb
    obtain ⟨hbr, htb⟩ := Finset.mem_filter.mp hb
    have hbr' := Finset.mem_range.mp hbr
    cases b with
    | zero =>
      rw [Nat.testBit_zero] at htb
      simp at htb
    | succ b' =>
      rw [Nat.testBit_succ, Nat.mul_div_right _ (by decide)] at htb
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), htb⟩
  · intro b₁ hb₁ b₂ hb₂ hEq
    have h1 : b₁ ≠ 0 := by
      rintro rfl
      have := (Finset.mem_filter.mp hb₁).right; rw [Nat.testBit_zero] at this; simp at this
    have h2 : b₂ ≠ 0 := by
      rintro rfl
      have := (Finset.mem_filter.mp hb₂).right; rw [Nat.testBit_zero] at this; simp at this
    omega
  · intro b hb
    obtain ⟨hbr, htb⟩ := Finset.mem_filter.mp hb
    refine ⟨b + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
      have := Finset.mem_range.mp hbr; omega), ?_⟩, by omega⟩
    rw [Nat.testBit_succ, Nat.mul_div_right _ (by decide)]
    exact htb

private theorem natPopcount_two_mul_add_one (i : ℕ) :
    natPopcount (2 * i + 1) = natPopcount i + 1 := by
  rw [natPopcount_eq_filter_range (N := 2 * i + 1) le_rfl,
    natPopcount_eq_filter_range (N := 2 * i) (by omega)]
  have h0mem : 0 ∈ (Finset.range (2 * i + 1)).filter fun b => (2 * i + 1).testBit b := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rw [Nat.testBit_zero]
    simp
  rw [← Finset.card_erase_add_one h0mem]
  congr 1
  refine Finset.card_bij (fun b _ => b - 1) ?_ ?_ ?_
  · intro b hb
    obtain ⟨hb0, hbf⟩ := Finset.mem_erase.mp hb
    obtain ⟨hbr, htb⟩ := Finset.mem_filter.mp hbf
    have hbr' := Finset.mem_range.mp hbr
    cases b with
    | zero => exact absurd rfl hb0
    | succ b' =>
      rw [Nat.testBit_succ, show (2 * i + 1) / 2 = i by omega] at htb
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), htb⟩
  · intro b₁ hb₁ b₂ hb₂ hEq
    have h1 := (Finset.mem_erase.mp hb₁).left
    have h2 := (Finset.mem_erase.mp hb₂).left
    omega
  · intro b hb
    obtain ⟨hbr, htb⟩ := Finset.mem_filter.mp hb
    refine ⟨b + 1, Finset.mem_erase.mpr ⟨by omega, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
      have := Finset.mem_range.mp hbr; omega), ?_⟩⟩, by omega⟩
    rw [Nat.testBit_succ, show (2 * i + 1) / 2 = i by omega]
    exact htb

private def popSum (m : ℕ) : ℕ := ∑ i ∈ Finset.range m, natPopcount i

private theorem popSum_two_mul (k : ℕ) : popSum (2 * k) = 2 * popSum k + k := by
  induction k with
  | zero => simp [popSum]
  | succ k ih =>
    have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    simp only [popSum] at ih ⊢
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      natPopcount_two_mul, natPopcount_two_mul_add_one]
    omega

private theorem popSum_two_mul_add_one (k : ℕ) :
    popSum (2 * k + 1) = popSum k + popSum (k + 1) + k := by
  have h1 : popSum (2 * k + 1) = popSum (2 * k) + natPopcount (2 * k) :=
    Finset.sum_range_succ _ _
  have h2 : popSum (k + 1) = popSum k + natPopcount k := Finset.sum_range_succ _ _
  rw [h1, popSum_two_mul, natPopcount_two_mul]
  omega

private theorem popSum_add_le : ∀ s a b : ℕ, a + b = s → b ≤ a →
    popSum a + popSum b + b ≤ popSum (a + b) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro a b hab hba
    rcases Nat.eq_zero_or_pos b with rfl | hbpos
    · simp [popSum]
    · rcases Nat.even_or_odd' a with ⟨p, rfl | rfl⟩ <;>
      rcases Nat.even_or_odd' b with ⟨q, rfl | rfl⟩
      · have h1 := ih (p + q) (by omega) p q rfl (by omega)
        have heq : 2 * p + 2 * q = 2 * (p + q) := by omega
        rw [heq, popSum_two_mul, popSum_two_mul, popSum_two_mul]
        omega
      · have h1 := ih (p + q) (by omega) p q rfl (by omega)
        have h2 := ih (p + (q + 1)) (by omega) p (q + 1) rfl (by omega)
        have heq : 2 * p + (2 * q + 1) = 2 * (p + q) + 1 := by omega
        have heq2 : p + (q + 1) = (p + q) + 1 := by omega
        rw [heq2] at h2
        rw [heq, popSum_two_mul, popSum_two_mul_add_one, popSum_two_mul_add_one]
        omega
      · have h1 := ih (p + q) (by omega) p q rfl (by omega)
        have h2 := ih (p + 1 + q) (by omega) (p + 1) q rfl (by omega)
        have heq : (2 * p + 1) + 2 * q = 2 * (p + q) + 1 := by omega
        have heq2 : p + 1 + q = (p + q) + 1 := by omega
        rw [heq2] at h2
        rw [heq, popSum_two_mul_add_one, popSum_two_mul, popSum_two_mul_add_one]
        omega
      · rcases (by omega : q ≤ p).eq_or_lt with rfl | hqp
        · have heq : (2 * q + 1) + (2 * q + 1) = 2 * (2 * q + 1) := by omega
          rw [heq, popSum_two_mul]
          omega
        · have h1 := ih (p + 1 + q) (by omega) (p + 1) q rfl (by omega)
          have h2 := ih (p + (q + 1)) (by omega) p (q + 1) rfl (by omega)
          have heq : (2 * p + 1) + (2 * q + 1) = 2 * (p + q + 1) := by omega
          have heq1 : p + 1 + q = p + q + 1 := by omega
          have heq2 : p + (q + 1) = p + q + 1 := by omega
          rw [heq1] at h1; rw [heq2] at h2
          rw [heq, popSum_two_mul_add_one, popSum_two_mul_add_one, popSum_two_mul]
          omega

private def cubeCode {n : ℕ} (x : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if x i then 2 ^ i.val else 0

private theorem cubeCode_lt_two_pow {n : ℕ} (x : Fin n → Bool) : cubeCode x < 2 ^ n := by
  calc cubeCode x
      ≤ ∑ i : Fin n, 2 ^ i.val := Finset.sum_le_sum fun i _ => by cases x i <;> simp
    _ = ∑ j ∈ Finset.range n, 2 ^ j := by
        refine Finset.sum_bij (fun i _ => i.val) (fun i _ => Finset.mem_range.mpr i.isLt)
          (fun _ _ _ _ h => Fin.ext h) (fun j hj => ⟨⟨j, Finset.mem_range.mp hj⟩,
            Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
    _ < 2 ^ n := sum_range_two_pow_lt n

private theorem cubeCode_eq_sum_supp {n : ℕ} (x : Fin n → Bool) :
    cubeCode x = ∑ i ∈ Finset.univ.filter (fun i : Fin n => x i = true), 2 ^ i.val := by
  unfold cubeCode
  rw [Finset.sum_filter]

private theorem cubeCode_injective (n : ℕ) : Function.Injective (@cubeCode n) := by
  intro x y h
  have h1 : (Finset.univ.filter fun i : Fin n => x i = true).image Fin.val =
      (Finset.univ.filter fun i : Fin n => y i = true).image Fin.val := by
    apply Finset.geomSum_injective (n := 2) le_rfl
    dsimp only
    rw [Finset.sum_image (fun _ _ _ _ he => Fin.ext he),
      Finset.sum_image (fun _ _ _ _ he => Fin.ext he),
      ← cubeCode_eq_sum_supp, ← cubeCode_eq_sum_supp, h]
  funext i
  have hmem : i.val ∈ (Finset.univ.filter fun j : Fin n => x j = true).image Fin.val ↔
      i.val ∈ (Finset.univ.filter fun j : Fin n => y j = true).image Fin.val := by rw [h1]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  have hx : x i = true ↔ y i = true := by
    constructor
    · intro hxi
      obtain ⟨j, hjy, hji⟩ := hmem.mp ⟨i, hxi, rfl⟩
      exact (Fin.ext hji) ▸ hjy
    · intro hyi
      obtain ⟨j, hjx, hji⟩ := hmem.mpr ⟨i, hyi, rfl⟩
      exact (Fin.ext hji) ▸ hjx
  cases hxi : x i <;> cases hyi : y i <;> simp_all

private theorem cubeCode_equiv (n : ℕ) :
    ∃ e : (Fin n → Bool) ≃ Fin (2 ^ n), ∀ x, (e x).val = cubeCode x := by
  let f : (Fin n → Bool) → Fin (2 ^ n) := fun x => ⟨cubeCode x, cubeCode_lt_two_pow x⟩
  have hbij : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨fun x y h =>
      cubeCode_injective n (congrArg Fin.val h), ?_⟩
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
  exact ⟨Equiv.ofBijective f hbij, fun _ => rfl⟩

private theorem natPopcount_cubeCode {n : ℕ} (x : Fin n → Bool) :
    natPopcount (cubeCode x) = (Finset.univ.filter fun i : Fin n => x i = true).card := by
  induction n with
  | zero => simp [cubeCode, natPopcount]
  | succ n ih =>
    let x' : Fin n → Bool := fun i => x i.succ
    have hcode : cubeCode x = 2 * cubeCode x' + (if x 0 then 1 else 0) := by
      unfold cubeCode
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ', Finset.mul_sum]
      have hmul : ∑ i : Fin n, (if x i.succ then 2 * 2 ^ i.val else 0) =
          ∑ i : Fin n, 2 * (if x' i then 2 ^ i.val else 0) :=
        Finset.sum_congr rfl fun i _ => by dsimp only [x']; split_ifs <;> simp
      rw [hmul, add_comm]
    have hcard : (Finset.univ.filter fun i : Fin (n + 1) => x i = true).card =
        (Finset.univ.filter fun i : Fin n => x' i = true).card + (if x 0 then 1 else 0) := by
      have hfilt : (Finset.univ.filter fun i : Fin (n + 1) => x i = true).card =
          ∑ i : Fin (n + 1), if x i then 1 else 0 := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      have hfilt' : (Finset.univ.filter fun i : Fin n => x' i = true).card =
          ∑ i : Fin n, if x' i then 1 else 0 := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [hfilt, hfilt', Fin.sum_univ_succ, add_comm]
    rw [hcode, hcard, ← ih x']
    cases hx0 : x 0
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, natPopcount_two_mul]
    · simp only [↓reduceIte, natPopcount_two_mul_add_one]

private theorem sum_cubeInternalEdges_dir {n : ℕ} (S : Finset (Fin n → Bool)) (b : Bool) :
    (∑ x ∈ S, (Finset.univ.filter fun i : Fin n => x i = b ∧ flipCubeBit x i ∈ S).card) =
      ((S ×ˢ (Finset.univ : Finset (Fin n))).filter
        fun p => p.fst p.snd = b ∧ flipCubeBit p.fst p.snd ∈ S).card := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

private theorem cubeInternalEdges_eq_true_dir {n : ℕ} (S : Finset (Fin n → Bool)) :
    cubeInternalEdges S =
      ∑ x ∈ S, (Finset.univ.filter fun i : Fin n => x i = true ∧ flipCubeBit x i ∈ S).card := by
  unfold cubeInternalEdges
  rw [sum_cubeInternalEdges_dir S false, sum_cubeInternalEdges_dir S true]
  refine Finset.card_bij (fun p _ => (flipCubeBit p.fst p.snd, p.snd)) ?_ ?_ ?_
  · rintro ⟨x, i⟩ hp
    obtain ⟨hmem, hxf, hfl⟩ := Finset.mem_filter.mp hp
    have hxS : x ∈ S := (Finset.mem_product.mp hmem).left
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hfl, Finset.mem_univ i⟩, ?_, ?_⟩
    · simp only [flipCubeBit_self]
      have hxf' : x i = false := hxf
      rw [hxf']; rfl
    · rwa [flipCubeBit_involutive]
  · rintro ⟨x₁, i₁⟩ _ ⟨x₂, i₂⟩ _ hEq
    have hi : i₁ = i₂ := congrArg Prod.snd hEq
    subst hi
    have hx : flipCubeBit x₁ i₁ = flipCubeBit x₂ i₁ := congrArg Prod.fst hEq
    have hx' := congrArg (fun y => flipCubeBit y i₁) hx
    rw [flipCubeBit_involutive, flipCubeBit_involutive] at hx'
    exact Prod.ext hx' rfl
  · rintro ⟨y, i⟩ hp
    obtain ⟨hmem, hyt, hfl⟩ := Finset.mem_filter.mp hp
    have hyS : y ∈ S := (Finset.mem_product.mp hmem).left
    refine ⟨(flipCubeBit y i, i), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hfl, Finset.mem_univ i⟩, ?_, ?_⟩, ?_⟩
    · simp only [flipCubeBit_self]
      have hyt' : y i = true := hyt
      rw [hyt']; rfl
    · rwa [flipCubeBit_involutive]
    · exact Prod.ext (flipCubeBit_involutive y i) rfl

private theorem cubeCode_flipCubeBit_true {n : ℕ} {y : Fin n → Bool} {i : Fin n}
    (hyi : y i = true) :
    cubeCode (flipCubeBit y i) + 2 ^ i.val = cubeCode y := by
  unfold cubeCode
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hself : (if flipCubeBit y i i then 2 ^ i.val else 0) = 0 := by
    simp [flipCubeBit_self, hyi]
  have hyval : (if y i then 2 ^ i.val else 0) = 2 ^ i.val := by simp [hyi]
  have hrest : ∑ j ∈ Finset.univ.erase i, (if flipCubeBit y i j then 2 ^ j.val else 0) =
      ∑ j ∈ Finset.univ.erase i, (if y j then 2 ^ j.val else 0) :=
    Finset.sum_congr rfl fun j hj => by rw [flipCubeBit_of_ne y (Finset.ne_of_mem_erase hj)]
  rw [hself, zero_add, hrest, hyval, add_comm]

/-- Hypercube handshake identity, cardinality of `binaryCubeSeg n m`, and exact popcount-sum
formula for internal edges of `binaryCubeSeg n m`. -/
theorem cubeEdge_handshake_and_binaryCubeSeg (n : ℕ) (S : Finset (Fin n → Bool)) :
    2 * cubeInternalEdges S + cubeEdgeBoundary S = n * S.card ∧
      ∀ m : ℕ, m ≤ 2 ^ n →
        (binaryCubeSeg n m).card = m ∧
          cubeInternalEdges (binaryCubeSeg n m) = ∑ i ∈ Finset.range m, natPopcount i := by
  constructor
  · have h2 : 2 * cubeInternalEdges S = cubeInternalEdges S +
        ∑ x ∈ S, (Finset.univ.filter fun i : Fin n => x i = true ∧ flipCubeBit x i ∈ S).card := by
      rw [two_mul, ← cubeInternalEdges_eq_true_dir S]
    rw [h2, cubeInternalEdges, cubeEdgeBoundary, add_assoc, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    have hpt : ∀ x ∈ S,
        (Finset.univ.filter fun i : Fin n => x i = false ∧ flipCubeBit x i ∈ S).card +
        ((Finset.univ.filter fun i : Fin n => x i = true ∧ flipCubeBit x i ∈ S).card +
         (Finset.univ.filter fun i : Fin n => flipCubeBit x i ∉ S).card) = n := by
      intro x _
      have h1 : (Finset.univ.filter fun i : Fin n => x i = false ∧ flipCubeBit x i ∈ S).card +
          (Finset.univ.filter fun i : Fin n => x i = true ∧ flipCubeBit x i ∈ S).card =
          (Finset.univ.filter fun i : Fin n => flipCubeBit x i ∈ S).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext i
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          cases x i <;> simp
        · rw [Finset.disjoint_left]
          intro i h1 h2
          have hf := (Finset.mem_filter.mp h1).right.left
          have ht := (Finset.mem_filter.mp h2).right.left
          rw [hf] at ht
          exact Bool.false_ne_true ht
      rw [← add_assoc, h1, Finset.card_filter_add_card_filter_not, Finset.card_univ,
        Fintype.card_fin]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro m hm
    obtain ⟨e, he⟩ := cubeCode_equiv n
    have hcard : (binaryCubeSeg n m).card = m := by
      have hbij : (binaryCubeSeg n m).card = (Finset.range m).card := by
        refine Finset.card_bij (fun x _ => cubeCode x)
          (fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).right)
          (fun _ _ _ _ h => cubeCode_injective n h)
          (fun i hi => ?_)
        have him : i < m := Finset.mem_range.mp hi
        refine ⟨e.symm ⟨i, lt_of_lt_of_le him hm⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · change cubeCode (e.symm ⟨i, lt_of_lt_of_le him hm⟩) < m
          rw [← he, e.apply_symm_apply]
          exact him
        · rw [← he, e.apply_symm_apply]
      rw [hbij, Finset.card_range]
    refine ⟨hcard, ?_⟩
    rw [cubeInternalEdges_eq_true_dir]
    have hterm : ∀ y ∈ binaryCubeSeg n m,
        (Finset.univ.filter fun i : Fin n => y i = true ∧
          flipCubeBit y i ∈ binaryCubeSeg n m).card = natPopcount (cubeCode y) := by
      intro y hy
      rw [natPopcount_cubeCode y]
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
      intro hyi
      have hym : cubeCode y < m := (Finset.mem_filter.mp hy).right
      have hsub := cubeCode_flipCubeBit_true hyi
      have hpos : 0 < 2 ^ i.val := Nat.two_pow_pos _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change cubeCode (flipCubeBit y i) < m
      omega
    rw [Finset.sum_congr rfl hterm]
    refine Finset.sum_bij (fun y _ => cubeCode y)
      (fun y hy => Finset.mem_range.mpr (Finset.mem_filter.mp hy).right)
      (fun _ _ _ _ h => cubeCode_injective n h)
      (fun i hi => ?_) (fun _ _ => rfl)
    have him : i < m := Finset.mem_range.mp hi
    refine ⟨e.symm ⟨i, lt_of_lt_of_le him hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · change cubeCode (e.symm ⟨i, lt_of_lt_of_le him hm⟩) < m
      rw [← he, e.apply_symm_apply]
      exact him
    · rw [← he, e.apply_symm_apply]

private theorem card_slice_snoc {n : ℕ} (S : Finset (Fin (n + 1) → Bool)) (b : Bool) :
    (Finset.univ.filter fun x : Fin n → Bool => Fin.snoc x b ∈ S).card =
      (S.filter fun y => y (Fin.last n) = b).card := by
  refine Finset.card_bij (fun x _ => Fin.snoc x b) ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hx).right, Fin.snoc_last (α := fun _ => Bool) b x⟩
  · intro x₁ _ x₂ _ h
    funext i
    have := congrFun h i.castSucc
    simpa only [Fin.snoc_castSucc] using this
  · intro y hy
    obtain ⟨hyS, hyl⟩ := Finset.mem_filter.mp hy
    refine ⟨fun i => y i.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · have hy_eq : Fin.snoc (fun i : Fin n => y i.castSucc) b = y := by
        funext j; refine Fin.lastCases ?_ (fun i => by simp) j; simp [hyl]
      rwa [hy_eq]
    · funext j; refine Fin.lastCases ?_ (fun i => by simp) j; simp [hyl]

private theorem cubeInternalEdges_le_popSum : ∀ n : ℕ, ∀ S : Finset (Fin n → Bool),
    cubeInternalEdges S ≤ popSum S.card := by
  intro n
  induction n with
  | zero =>
    intro S
    simp [cubeInternalEdges, popSum]
  | succ n ih =>
    intro S
    let S₀ : Finset (Fin n → Bool) := Finset.univ.filter fun x => Fin.snoc x false ∈ S
    let S₁ : Finset (Fin n → Bool) := Finset.univ.filter fun x => Fin.snoc x true ∈ S
    have hcard_split : S.card = S₀.card + S₁.card := by
      rw [card_slice_snoc S false, card_slice_snoc S true]
      have hpart := Finset.card_filter_add_card_filter_not (s := S)
        (p := fun y : Fin (n + 1) → Bool => y (Fin.last n) = false)
      have hneg : (S.filter fun y => ¬ y (Fin.last n) = false) =
          S.filter fun y => y (Fin.last n) = true := by
        ext y; simp only [Finset.mem_filter]; cases y (Fin.last n) <;> simp
      rw [hneg] at hpart
      exact hpart.symm
    have hedge_split : cubeInternalEdges S =
        cubeInternalEdges S₀ + cubeInternalEdges S₁ + (S₀ ∩ S₁).card := by
      unfold cubeInternalEdges
      have hsplit_inner : ∀ y : Fin (n + 1) → Bool,
          (Finset.univ.filter fun i : Fin (n + 1) => y i = false ∧ flipCubeBit y i ∈ S).card =
          (Finset.univ.filter fun i : Fin n =>
            y i.castSucc = false ∧ flipCubeBit y i.castSucc ∈ S).card +
          (if y (Fin.last n) = false ∧ flipCubeBit y (Fin.last n) ∈ S then 1 else 0) := by
        intro y
        rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_castSucc,
          Finset.card_eq_sum_ones, Finset.sum_filter]
      simp_rw [hsplit_inner, Finset.sum_add_distrib]
      have hcross : (∑ y ∈ S, if y (Fin.last n) = false ∧ flipCubeBit y (Fin.last n) ∈ S
            then 1 else 0) = (S₀ ∩ S₁).card := by
        rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
        refine Finset.card_bij (fun y _ => fun i : Fin n => y i.castSucc) ?_ ?_ ?_
        · intro y hy
          obtain ⟨hyS, hyl, hfl⟩ := Finset.mem_filter.mp hy
          have hy0 : Fin.snoc (fun i : Fin n => y i.castSucc) false = y := by
            funext j; refine Fin.lastCases ?_ (fun i => by simp) j; simp [hyl]
          have hy1 : Fin.snoc (fun i : Fin n => y i.castSucc) true =
              flipCubeBit y (Fin.last n) := by
            funext j
            refine Fin.lastCases ?_ (fun i => ?_) j
            · simp [flipCubeBit_self, hyl]
            · simp [flipCubeBit_of_ne y (Fin.castSucc_lt_last i).ne]
          exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy0.symm ▸ hyS⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy1.symm ▸ hfl⟩⟩
        · intro y₁ hy₁ y₂ hy₂ hEq
          have hl1 := (Finset.mem_filter.mp hy₁).right.left
          have hl2 := (Finset.mem_filter.mp hy₂).right.left
          funext j
          refine Fin.lastCases ?_ (fun i => congrFun hEq i) j
          rw [hl1, hl2]
        · intro x hx
          obtain ⟨hx0, hx1⟩ := Finset.mem_inter.mp hx
          have h0S : Fin.snoc x false ∈ S := (Finset.mem_filter.mp hx0).right
          have h1S : Fin.snoc x true ∈ S := (Finset.mem_filter.mp hx1).right
          have hfl : flipCubeBit (Fin.snoc x false) (Fin.last n) = Fin.snoc x true := by
            funext j
            refine Fin.lastCases ?_ (fun i => ?_) j
            · simp [flipCubeBit_self]
            · simp [flipCubeBit_of_ne _ (Fin.castSucc_lt_last i).ne]
          refine ⟨Fin.snoc x false, Finset.mem_filter.mpr ⟨h0S,
            Fin.snoc_last (α := fun _ => Bool) false x, hfl.symm ▸ h1S⟩, ?_⟩
          funext i; simp
      have hslice_edge : ∀ b : Bool,
          (∑ y ∈ S.filter fun y => y (Fin.last n) = b,
            (Finset.univ.filter fun i : Fin n =>
              y i.castSucc = false ∧ flipCubeBit y i.castSucc ∈ S).card) =
          ∑ x ∈ (Finset.univ.filter fun x : Fin n → Bool => Fin.snoc x b ∈ S),
            (Finset.univ.filter fun i : Fin n =>
              x i = false ∧ flipCubeBit x i ∈
                Finset.univ.filter fun x : Fin n → Bool => Fin.snoc x b ∈ S).card := by
        intro b
        refine Finset.sum_bij (fun y _ => fun i : Fin n => y i.castSucc) ?_ ?_ ?_ ?_
        · intro y hy
          obtain ⟨hyS, hyl⟩ := Finset.mem_filter.mp hy
          have hyb : Fin.snoc (fun i : Fin n => y i.castSucc) b = y := by
            funext j; refine Fin.lastCases ?_ (fun i => by simp) j; simp [hyl]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyb.symm ▸ hyS⟩
        · intro y₁ hy₁ y₂ hy₂ hEq
          have hl1 := (Finset.mem_filter.mp hy₁).right
          have hl2 := (Finset.mem_filter.mp hy₂).right
          funext j; refine Fin.lastCases (by rw [hl1, hl2]) (fun i => congrFun hEq i) j
        · intro x hx
          refine ⟨Fin.snoc x b, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).right,
            Fin.snoc_last (α := fun _ => Bool) b x⟩, funext fun i => by simp⟩
        · intro y hy
          have hyl := (Finset.mem_filter.mp hy).right
          congr 1; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hsn : Fin.snoc (flipCubeBit (fun j : Fin n => y j.castSucc) i) b =
              flipCubeBit y i.castSucc := by
            funext j
            refine Fin.lastCases ?_ (fun k => ?_) j
            · simp [flipCubeBit_of_ne y (Fin.castSucc_lt_last i).ne.symm, hyl]
            · by_cases hki : k = i
              · subst hki; simp [flipCubeBit_self]
              · simp [flipCubeBit_of_ne _ hki,
                  flipCubeBit_of_ne y (fun h => hki (Fin.castSucc_injective n h))]
          simp only [hsn]
      have hhor_left :
          (∑ x ∈ S₀, (Finset.univ.filter fun i : Fin n =>
            x i = false ∧ flipCubeBit x i ∈ S₀).card) +
          (∑ x ∈ S₁, (Finset.univ.filter fun i : Fin n =>
            x i = false ∧ flipCubeBit x i ∈ S₁).card) =
          (∑ y ∈ S, (Finset.univ.filter fun i : Fin n =>
            y i.castSucc = false ∧ flipCubeBit y i.castSucc ∈ S).card) := by
        symm
        rw [← Finset.sum_filter_add_sum_filter_not S
          (fun y : Fin (n + 1) → Bool => y (Fin.last n) = false)]
        have hneg : (S.filter fun y => ¬ y (Fin.last n) = false) =
            S.filter fun y => y (Fin.last n) = true := by
          ext y; simp only [Finset.mem_filter]; cases y (Fin.last n) <;> simp
        rw [hneg, hslice_edge false, hslice_edge true]
      rw [hcross, ← hhor_left]
    have h0 := ih S₀
    have h1 := ih S₁
    have hinter_le_0 : (S₀ ∩ S₁).card ≤ S₀.card := Finset.card_le_card Finset.inter_subset_left
    have hinter_le_1 : (S₀ ∩ S₁).card ≤ S₁.card := Finset.card_le_card Finset.inter_subset_right
    rw [hedge_split, hcard_split]
    rcases le_total S₁.card S₀.card with hle | hle
    · have hsub := popSum_add_le (S₀.card + S₁.card) S₀.card S₁.card rfl hle
      omega
    · have hsub := popSum_add_le (S₁.card + S₀.card) S₁.card S₀.card rfl hle
      rw [add_comm S₁.card S₀.card] at hsub
      omega

/-- **Harper–Lindsey–Bernstein–Hart hypercube edge isoperimetric theorem.** -/
theorem harper_cube_edge_isoperimetry {n : ℕ} (S : Finset (Fin n → Bool)) :
    cubeInternalEdges S ≤ cubeInternalEdges (binaryCubeSeg n S.card) ∧
      cubeInternalEdges (binaryCubeSeg n S.card) = ∑ i ∈ Finset.range S.card, natPopcount i ∧
      cubeEdgeBoundary (binaryCubeSeg n S.card) ≤ cubeEdgeBoundary S := by
  have hSle : S.card ≤ 2 ^ n := by
    calc S.card ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_le_univ S
      _ = 2 ^ n := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  obtain ⟨hhandS, hbin⟩ := cubeEdge_handshake_and_binaryCubeSeg n S
  obtain ⟨hcardB, hedgeB⟩ := hbin S.card hSle
  have hhandB := (cubeEdge_handshake_and_binaryCubeSeg n (binaryCubeSeg n S.card)).left
  rw [hcardB] at hhandB
  have hle : cubeInternalEdges S ≤ cubeInternalEdges (binaryCubeSeg n S.card) := by
    rw [hedgeB]
    exact cubeInternalEdges_le_popSum n S
  exact ⟨hle, hedgeB, by omega⟩

private theorem two_mul_popSum_subcube_bound (k : ℕ) :
    (∀ m : ℕ, m ≤ 2 ^ k → 2 * popSum m ≤ k * m) ∧
      (∀ m : ℕ, 0 < m → m < 2 ^ k → 2 * popSum m < k * m) ∧
      2 * popSum (2 ^ k) = k * 2 ^ k := by
  induction k with
  | zero =>
    refine ⟨fun m hm => ?_, fun m h0 h1 => by omega, by simp [popSum, natPopcount]⟩
    have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl | rfl <;> simp [popSum, natPopcount]
  | succ k ih =>
    obtain ⟨ih_le, ih_lt, ih_eq⟩ := ih
    have hodd_lt : ∀ q : ℕ, q + 1 ≤ 2 ^ k → 2 * popSum (2 * q + 1) < (k + 1) * (2 * q + 1) := by
      intro q hq
      have h1 := ih_le q (by omega)
      have h2 := ih_le (q + 1) hq
      rw [popSum_two_mul_add_one]
      have : (k + 1) * (2 * q + 1) = k * q + k * (q + 1) + (2 * q + 1) := by ring
      omega
    refine ⟨fun m hm => ?_, fun m hm0 hm1 => ?_, ?_⟩
    · rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
      · have hq : q ≤ 2 ^ k := by rw [pow_succ'] at hm; omega
        have h1 := ih_le q hq
        rw [popSum_two_mul]
        have : (k + 1) * (2 * q) = 2 * (k * q) + 2 * q := by ring
        omega
      · exact Nat.le_of_lt (hodd_lt q (by rw [pow_succ'] at hm; omega))
    · rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
      · have hq0 : 0 < q := by omega
        have hq1 : q < 2 ^ k := by rw [pow_succ'] at hm1; omega
        have h1 := ih_lt q hq0 hq1
        rw [popSum_two_mul]
        have : (k + 1) * (2 * q) = 2 * (k * q) + 2 * q := by ring
        omega
      · exact hodd_lt q (by rw [pow_succ'] at hm1; omega)
    · rw [pow_succ', popSum_two_mul]
      have : (k + 1) * (2 * 2 ^ k) = 2 * (k * 2 ^ k) + 2 * 2 ^ k := by ring
      omega

/-- **Sharp `k`-subcube edge-boundary bound and attainment.** -/
theorem harper_subcube_edgeBoundary_bound {n k : ℕ} (hkn : k ≤ n) :
    (∀ S : Finset (Fin n → Bool), S.card ≤ 2 ^ k →
      2 * cubeInternalEdges S ≤ k * S.card ∧
        (n - k) * S.card ≤ cubeEdgeBoundary S ∧
        (0 < S.card → S.card < 2 ^ k → (n - k) * S.card < cubeEdgeBoundary S)) ∧
      (binaryCubeSeg n (2 ^ k)).card = 2 ^ k ∧
      cubeEdgeBoundary (binaryCubeSeg n (2 ^ k)) = (n - k) * 2 ^ k := by
  obtain ⟨hle_pop, hlt_pop, heq_pop⟩ := two_mul_popSum_subcube_bound k
  have hpow_le : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hkn
  obtain ⟨hcardK, hedgeK⟩ := (cubeEdge_handshake_and_binaryCubeSeg n ∅).right (2 ^ k) hpow_le
  have hhandK := (cubeEdge_handshake_and_binaryCubeSeg n (binaryCubeSeg n (2 ^ k))).left
  rw [hcardK, hedgeK] at hhandK
  have hsub_mul : ∀ m : ℕ, (n - k) * m + k * m = n * m := fun m => by
    rw [← add_mul, Nat.sub_add_cancel hkn]
  refine ⟨fun S hS => ?_, hcardK, ?_⟩
  · have hhandS := (cubeEdge_handshake_and_binaryCubeSeg n S).left
    have hopt := (harper_cube_edge_isoperimetry S).left
    have hbin := (harper_cube_edge_isoperimetry S).right.left
    have hpop : cubeInternalEdges S ≤ popSum S.card := by
      change cubeInternalEdges S ≤ ∑ i ∈ Finset.range S.card, natPopcount i
      rw [← hbin]; exact hopt
    have h2e : 2 * cubeInternalEdges S ≤ k * S.card :=
      le_trans (Nat.mul_le_mul_left 2 hpop) (hle_pop S.card hS)
    have hsm := hsub_mul S.card
    refine ⟨h2e, by omega, fun hpos hlt => ?_⟩
    have h2lt : 2 * cubeInternalEdges S < k * S.card :=
      lt_of_le_of_lt (Nat.mul_le_mul_left 2 hpop) (hlt_pop S.card hpos hlt)
    omega
  · have hsm := hsub_mul (2 ^ k)
    change 2 * popSum (2 ^ k) + cubeEdgeBoundary (binaryCubeSeg n (2 ^ k)) = n * 2 ^ k at hhandK
    omega

/-! ### 4. Harper's Discrete Hypercube Vertex Isoperimetry -/

/-- Hamming weight `#{i | x i = true}` of a cube vertex `x : Fin n → Bool`. -/
@[expose] def cubeWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i = true).card

/-- Hamming distance `#{i | x i ≠ y i}` between two cube vertices `x y : Fin n → Bool`. -/
@[expose] def cubeHammingDist {n : ℕ} (x y : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i ≠ y i).card

/-- Closed Hamming-`d` neighborhood `B_d(S) = {y | ∃ x ∈ S, cubeHammingDist x y ≤ d}`. -/
@[expose] def cubeClosedBall {n : ℕ} (d : ℕ) (S : Finset (Fin n → Bool)) :
    Finset (Fin n → Bool) :=
  Finset.univ.filter fun y => ∃ x ∈ S, cubeHammingDist x y ≤ d

/-- Hamming ball `{x : Fin n → Bool | cubeWeight x ≤ r}` centered at `false`. -/
@[expose] def hammingBall (n r : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x => cubeWeight x ≤ r

/-- Harper's simplicial strict total order on `Fin n → Bool`: ordered first by Hamming weight,
and within each weight layer by Mathlib's colexicographic order on the `false`-support. -/
@[expose] def HarperLT {n : ℕ} (x y : Fin n → Bool) : Prop :=
  cubeWeight x < cubeWeight y ∨
    (cubeWeight x = cubeWeight y ∧
      toColex (Finset.univ.filter fun i => x i = false) <
        toColex (Finset.univ.filter fun i => y i = false))

/-- Computable decidability of `HarperLT`. -/
instance instDecidableRelHarperLT (n : ℕ) : DecidableRel (@HarperLT n) :=
  fun x y => by unfold HarperLT; infer_instance

/-- Initial segment of the first `m` vertices of `Fin n → Bool` under `HarperLT`. -/
@[expose] def harperVertexSeg (n m : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x => (Finset.univ.filter fun y => HarperLT y x).card < m

private def cubeSupp {n : ℕ} (x : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => x i = true

private def cubeZeroSupp {n : ℕ} (x : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => x i = false

private def cubeEquivFinset (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun := cubeSupp
  invFun A i := decide (i ∈ A)
  left_inv x := by
    funext i
    simp only [cubeSupp, Finset.mem_filter, Finset.mem_univ, true_and]
    cases x i <;> rfl
  right_inv A := by
    ext i
    simp [cubeSupp]

private theorem cubeWeight_le {n : ℕ} (x : Fin n → Bool) : cubeWeight x ≤ n := by
  unfold cubeWeight
  simpa only [Finset.card_univ, Fintype.card_fin] using
    Finset.card_le_univ (Finset.univ.filter fun i : Fin n => x i = true)

private theorem cubeZeroSupp_eq_compl {n : ℕ} (x : Fin n → Bool) :
    cubeZeroSupp x = (cubeSupp x)ᶜ := by
  ext i
  simp only [cubeZeroSupp, cubeSupp, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
    true_and]
  cases x i <;> simp

private theorem card_cubeZeroSupp {n : ℕ} (x : Fin n → Bool) :
    (cubeZeroSupp x).card = n - cubeWeight x := by
  rw [cubeZeroSupp_eq_compl, Finset.card_compl, Fintype.card_fin]
  rfl

private theorem toColex_compl_lt_toColex_compl_iff {n : ℕ} (A B : Finset (Fin n)) :
    toColex Aᶜ < toColex Bᶜ ↔ toColex B < toColex A := by
  have hsd : Aᶜ ∆ Bᶜ = B ∆ A := by
    ext i
    simp only [Finset.mem_symmDiff, Finset.mem_compl]
    tauto
  rw [Finset.Colex.toColex_lt_toColex_iff_max'_mem, Finset.Colex.toColex_lt_toColex_iff_max'_mem]
  constructor
  · rintro ⟨hne, hmem⟩
    have hne' : B ≠ A := fun h => hne (by rw [h])
    refine ⟨hne', ?_⟩
    have hmem' : (B ∆ A).max' (Finset.symmDiff_nonempty.mpr hne') ∈ Bᶜ := by
      have heq : (Aᶜ ∆ Bᶜ).max' (Finset.symmDiff_nonempty.mpr hne) =
          (B ∆ A).max' (Finset.symmDiff_nonempty.mpr hne') := by congr 1
      exact heq ▸ hmem
    have hmsd := Finset.max'_mem (B ∆ A) (Finset.symmDiff_nonempty.mpr hne')
    rw [Finset.mem_compl] at hmem'
    rcases Finset.mem_symmDiff.mp hmsd with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact absurd h1 hmem'
    · exact h1
  · rintro ⟨hne, hmem⟩
    have hne' : Aᶜ ≠ Bᶜ := fun h => hne (compl_injective h).symm
    refine ⟨hne', ?_⟩
    have hmsd := Finset.max'_mem (B ∆ A) (Finset.symmDiff_nonempty.mpr hne)
    have hnotB : (B ∆ A).max' (Finset.symmDiff_nonempty.mpr hne) ∉ B := by
      rcases Finset.mem_symmDiff.mp hmsd with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact absurd hmem h2
      · exact h2
    have heq : (Aᶜ ∆ Bᶜ).max' (Finset.symmDiff_nonempty.mpr hne') =
        (B ∆ A).max' (Finset.symmDiff_nonempty.mpr hne) := by congr 1
    rw [heq, Finset.mem_compl]
    exact hnotB

private theorem harperLT_irrefl {n : ℕ} (x : Fin n → Bool) : ¬ HarperLT x x := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

private theorem harperLT_trans {n : ℕ} (x y z : Fin n → Bool)
    (hxy : HarperLT x y) (hyz : HarperLT y z) : HarperLT x z := by
  rcases hxy with h1 | ⟨he1, hc1⟩ <;> rcases hyz with h2 | ⟨he2, hc2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (he2 ▸ h1)
  · exact Or.inl (he1.symm ▸ h2)
  · exact Or.inr ⟨he1.trans he2, lt_trans hc1 hc2⟩

private theorem harperLT_total {n : ℕ} (x y : Fin n → Bool) (hne : x ≠ y) :
    HarperLT x y ∨ HarperLT y x := by
  rcases lt_trichotomy (cubeWeight x) (cubeWeight y) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · have hz_ne : cubeZeroSupp x ≠ cubeZeroSupp y := by
      intro h
      rw [cubeZeroSupp_eq_compl, cubeZeroSupp_eq_compl] at h
      exact hne ((cubeEquivFinset n).injective (compl_injective h))
    rcases lt_or_gt_of_ne (fun h => hz_ne (toColex_inj.mp h)) with hc | hc
    · exact Or.inl (Or.inr ⟨heq, hc⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, hc⟩)
  · exact Or.inr (Or.inl hgt)

private theorem card_harperVertexSeg (n m : ℕ) :
    (harperVertexSeg n m).card = min m (2 ^ n) := by
  have h := card_filter_rank_lt (Finset.univ : Finset (Fin n → Bool)) (@HarperLT n)
    harperLT_irrefl harperLT_trans harperLT_total m
  simpa only [harperVertexSeg, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] using h

private theorem cubeHammingDist_eq_card_symmDiff {n : ℕ} (x y : Fin n → Bool) :
    cubeHammingDist x y = (cubeSupp x ∆ cubeSupp y).card := by
  unfold cubeHammingDist
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_symmDiff, cubeSupp]
  cases x i <;> cases y i <;> simp

private theorem cubeHammingDist_le_one_iff {n : ℕ} (x y : Fin n → Bool) :
    cubeHammingDist x y ≤ 1 ↔
      cubeZeroSupp y = cubeZeroSupp x ∨
      (∃ i ∈ cubeZeroSupp x, cubeZeroSupp y = (cubeZeroSupp x).erase i) ∨
      (∃ i ∉ cubeZeroSupp x, cubeZeroSupp y = insert i (cubeZeroSupp x)) := by
  rw [cubeHammingDist_eq_card_symmDiff]
  have hsd : cubeSupp x ∆ cubeSupp y = cubeZeroSupp x ∆ cubeZeroSupp y := by
    rw [cubeZeroSupp_eq_compl, cubeZeroSupp_eq_compl]
    ext i; simp only [Finset.mem_symmDiff, Finset.mem_compl]; tauto
  rw [hsd]
  constructor
  · intro hle
    rcases Nat.eq_zero_or_pos (cubeZeroSupp x ∆ cubeZeroSupp y).card with h0 | hpos
    · left
      exact (Finset.symmDiff_eq_empty.mp (Finset.card_eq_zero.mp h0)).symm
    · have h1 : (cubeZeroSupp x ∆ cubeZeroSupp y).card = 1 := by omega
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
      have him : i ∈ cubeZeroSupp x ∆ cubeZeroSupp y := hi ▸ Finset.mem_singleton_self i
      rcases Finset.mem_symmDiff.mp him with ⟨hix, hiy⟩ | ⟨hiy, hix⟩
      · right; left
        refine ⟨i, hix, ?_⟩
        ext j
        by_cases hji : j = i
        · subst hji; simp [hiy]
        · have hjnot : j ∉ cubeZeroSupp x ∆ cubeZeroSupp y := by
            rw [hi, Finset.mem_singleton]; exact hji
          rw [Finset.mem_symmDiff] at hjnot
          simp only [Finset.mem_erase, hji, ne_eq, not_false_eq_true, true_and]
          tauto
      · right; right
        refine ⟨i, hix, ?_⟩
        ext j
        by_cases hji : j = i
        · subst hji; simp [hiy]
        · have hjnot : j ∉ cubeZeroSupp x ∆ cubeZeroSupp y := by
            rw [hi, Finset.mem_singleton]; exact hji
          rw [Finset.mem_symmDiff] at hjnot
          simp only [Finset.mem_insert, hji, false_or]
          tauto
  · rintro (h | ⟨i, hix, h⟩ | ⟨i, hix, h⟩)
    · rw [h]; simp
    · rw [h]
      have hsd1 : cubeZeroSupp x ∆ (cubeZeroSupp x).erase i = {i} := by
        ext j; simp only [Finset.mem_symmDiff, Finset.mem_erase, Finset.mem_singleton]
        by_cases hji : j = i
        · subst hji; simp [hix]
        · simp [hji]
      rw [hsd1]; simp
    · rw [h]
      have hsd1 : cubeZeroSupp x ∆ insert i (cubeZeroSupp x) = {i} := by
        ext j; simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
        by_cases hji : j = i
        · subst hji; simp [hix]
        · simp [hji]
      rw [hsd1]; simp

private theorem card_filter_cubeWeight_eq (n j : ℕ) :
    (Finset.univ.filter fun x : Fin n → Bool => cubeWeight x = j).card = n.choose j := by
  have hbij : (Finset.univ.filter fun x : Fin n → Bool => cubeWeight x = j).card =
      ((Finset.univ : Finset (Fin n)).powersetCard j).card := by
    refine Finset.card_bij (fun x _ => cubeSupp x)
      (fun x hx =>
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hx).right⟩)
      (fun _ _ _ _ h => (cubeEquivFinset n).injective h)
      (fun A hA => ⟨(cubeEquivFinset n).symm A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change ((cubeEquivFinset n) ((cubeEquivFinset n).symm A)).card = j
        rw [(cubeEquivFinset n).apply_symm_apply]
        exact (Finset.mem_powersetCard.mp hA).right⟩, (cubeEquivFinset n).apply_symm_apply A⟩)
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private theorem card_filter_cubeWeight_lt (n r : ℕ) :
    (Finset.univ.filter fun x : Fin n → Bool => cubeWeight x < r).card =
      ∑ j ∈ Finset.range r, n.choose j := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ← ih, ← card_filter_cubeWeight_eq n r,
      ← Finset.card_union_of_disjoint]
    · congr 1; ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · rw [Finset.disjoint_left]
      intro x h1 h2
      have := (Finset.mem_filter.mp h1).right
      have := (Finset.mem_filter.mp h2).right
      omega

private theorem harperRank_eq (n : ℕ) (x : Fin n → Bool) :
    (Finset.univ.filter fun y : Fin n → Bool => HarperLT y x).card =
      (∑ j ∈ Finset.range (cubeWeight x), n.choose j) +
      (((Finset.univ : Finset (Fin n)).powersetCard (n - cubeWeight x)).filter
        fun B => toColex B < toColex (cubeZeroSupp x)).card := by
  have hsplit : (Finset.univ.filter fun y : Fin n → Bool => HarperLT y x) =
      (Finset.univ.filter fun y : Fin n → Bool => cubeWeight y < cubeWeight x) ∪
      (Finset.univ.filter fun y : Fin n → Bool => cubeWeight y = cubeWeight x ∧
        toColex (cubeZeroSupp y) < toColex (cubeZeroSupp x)) := by
    ext y
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have hdisj : Disjoint
      (Finset.univ.filter fun y : Fin n → Bool => cubeWeight y < cubeWeight x)
      (Finset.univ.filter fun y : Fin n → Bool => cubeWeight y = cubeWeight x ∧
        toColex (cubeZeroSupp y) < toColex (cubeZeroSupp x)) := by
    rw [Finset.disjoint_left]
    intro y h1 h2
    have := (Finset.mem_filter.mp h1).right
    have := (Finset.mem_filter.mp h2).right.left
    omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj, card_filter_cubeWeight_lt]
  congr 1
  refine Finset.card_bij (fun y _ => cubeZeroSupp y) ?_ ?_ ?_
  · intro y hy
    obtain ⟨hwy, hc⟩ := (Finset.mem_filter.mp hy).right
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, hc⟩
    rw [card_cubeZeroSupp, hwy]
  · intro y₁ _ y₂ _ h
    rw [cubeZeroSupp_eq_compl, cubeZeroSupp_eq_compl] at h
    exact (cubeEquivFinset n).injective (compl_injective h)
  · intro B hB
    obtain ⟨hBp, hBc⟩ := Finset.mem_filter.mp hB
    have hBcard : B.card = n - cubeWeight x := (Finset.mem_powersetCard.mp hBp).right
    have hwx_le : cubeWeight x ≤ n := cubeWeight_le x
    let y := (cubeEquivFinset n).symm Bᶜ
    have hyz : cubeZeroSupp y = B := by
      rw [cubeZeroSupp_eq_compl]
      change ((cubeEquivFinset n) ((cubeEquivFinset n).symm Bᶜ))ᶜ = B
      rw [(cubeEquivFinset n).apply_symm_apply, compl_compl]
    have hyw : cubeWeight y = cubeWeight x := by
      have h1 : (cubeZeroSupp y).card = n - cubeWeight y := card_cubeZeroSupp y
      have hwy_le : cubeWeight y ≤ n := cubeWeight_le y
      rw [hyz, hBcard] at h1
      omega
    exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyw, hyz.symm ▸ hBc⟩, hyz⟩

private theorem mem_harperVertexSeg_layer_iff {n r t : ℕ} (hr : r ≤ n) (ht : t ≤ n.choose r)
    (x : Fin n → Bool) :
    x ∈ harperVertexSeg n ((∑ j ∈ Finset.range r, n.choose j) + t) ↔
      cubeWeight x < r ∨
        (cubeWeight x = r ∧ cubeZeroSupp x ∈ colexInitSeg n (n - r) t) := by
  simp only [harperVertexSeg, Finset.mem_filter, Finset.mem_univ, true_and, harperRank_eq]
  constructor
  · intro hlt
    rcases lt_trichotomy (cubeWeight x) r with h1 | h2 | h3
    · exact Or.inl h1
    · right
      refine ⟨h2, Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩⟩
      · rw [card_cubeZeroSupp, h2]
      · rw [h2] at hlt; omega
    · exfalso
      have hge : (∑ j ∈ Finset.range r, n.choose j) + n.choose r ≤
          ∑ j ∈ Finset.range (cubeWeight x), n.choose j := by
        rw [← Finset.sum_range_succ]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h3)
          fun _ _ _ => Nat.zero_le _
      omega
  · rintro (h1 | ⟨h2, h3⟩)
    · have hle_sum : (∑ j ∈ Finset.range (cubeWeight x), n.choose j) +
          n.choose (cubeWeight x) ≤ ∑ j ∈ Finset.range r, n.choose j := by
        rw [← Finset.sum_range_succ]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h1)
          fun _ _ _ => Nat.zero_le _
      have hrank_lt : (((Finset.univ : Finset (Fin n)).powersetCard (n - cubeWeight x)).filter
          fun B => toColex B < toColex (cubeZeroSupp x)).card < n.choose (cubeWeight x) := by
        have hlt1 : (((Finset.univ : Finset (Fin n)).powersetCard (n - cubeWeight x)).filter
            fun B => toColex B < toColex (cubeZeroSupp x)).card <
            ((Finset.univ : Finset (Fin n)).powersetCard (n - cubeWeight x)).card := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.filter_subset _ _, fun h => ?_⟩)
          have hmem : cubeZeroSupp x ∈ (Finset.univ : Finset (Fin n)).powersetCard
              (n - cubeWeight x) :=
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_cubeZeroSupp x⟩
          rw [← h, Finset.mem_filter] at hmem
          exact lt_irrefl _ hmem.right
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          Nat.choose_symm (by omega : cubeWeight x ≤ n)] at hlt1
        exact hlt1
      omega
    · rw [h2]
      have hlt_t := (Finset.mem_filter.mp h3).right
      omega

private theorem sum_range_choose_le_two_pow (n r : ℕ) (hr : r ≤ n + 1) :
    ∑ j ∈ Finset.range r, n.choose j ≤ 2 ^ n := by
  calc ∑ j ∈ Finset.range r, n.choose j
      ≤ ∑ j ∈ Finset.range (n + 1), n.choose j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr) fun _ _ _ => Nat.zero_le _
    _ = 2 ^ n := Nat.sum_range_choose n

private theorem cascadeShadow_sub_le_choose_succ {n r t : ℕ} (hr : r < n) (ht2 : t ≤ n.choose r) :
    cascadeShadow (n - r) t ≤ n.choose (r + 1) := by
  have ht2' : t ≤ n.choose (n - r) := by rwa [Nat.choose_symm hr.le]
  have hsh := shadow_colexInitSeg_eq (n := n) (k := n - r) (m := t) (by omega) ht2'
  rw [← hsh.right.left]
  calc (∂ (colexInitSeg n (n - r) t)).card
      ≤ ((Finset.univ : Finset (Fin n)).powersetCard (n - r - 1)).card := by
        refine Finset.card_le_card fun B hB => ?_
        obtain ⟨A, hA, i, hi, rfl⟩ := Finset.mem_shadow_iff.mp hB
        refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_erase_of_mem hi, (isInitSeg_colexInitSeg n (n - r) t).left hA]
    _ = n.choose (n - r - 1) := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    _ = n.choose (r + 1) := by
        have : n - (r + 1) = n - r - 1 := by omega
        rw [← this, Nat.choose_symm (by omega : r + 1 ≤ n)]

private theorem cubeClosedBall1_harperVertexSeg_layer {n r t : ℕ} (hr : r < n)
    (ht1 : 1 ≤ t) (ht2 : t ≤ n.choose r) :
    cubeClosedBall 1 (harperVertexSeg n ((∑ j ∈ Finset.range r, n.choose j) + t)) =
      harperVertexSeg n ((∑ j ∈ Finset.range (r + 1), n.choose j) + cascadeShadow (n - r) t) := by
  have ht2' : t ≤ n.choose (n - r) := by rwa [Nat.choose_symm hr.le]
  have hsh := shadow_colexInitSeg_eq (n := n) (k := n - r) (m := t) (by omega) ht2'
  have hcs_le : cascadeShadow (n - r) t ≤ n.choose (r + 1) :=
    cascadeShadow_sub_le_choose_succ hr ht2
  ext y
  rw [mem_harperVertexSeg_layer_iff (by omega : r + 1 ≤ n) hcs_le]
  simp only [cubeClosedBall, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, hdist⟩
    have hx_layer := (mem_harperVertexSeg_layer_iff hr.le ht2 x).mp hx
    have hwx_le : cubeWeight x ≤ r := by rcases hx_layer with h | ⟨h, _⟩ <;> omega
    have hwy_le : cubeWeight y ≤ cubeWeight x + 1 := by
      have h3 : cubeWeight y ≤ n := cubeWeight_le y
      rcases (cubeHammingDist_le_one_iff x y).mp hdist with h | ⟨i, hix, h⟩ | ⟨i, hix, h⟩
      · have h1 := card_cubeZeroSupp y; have h2 := card_cubeZeroSupp x
        rw [h] at h1; omega
      · have h1 := card_cubeZeroSupp y; have h2 := card_cubeZeroSupp x
        rw [h, Finset.card_erase_of_mem hix, h2] at h1; omega
      · have h1 := card_cubeZeroSupp y; have h2 := card_cubeZeroSupp x
        rw [h, Finset.card_insert_of_notMem hix, h2] at h1; omega
    rcases (by omega : cubeWeight y ≤ r + 1).eq_or_lt with hwy_eq | hwy_lt
    · right
      refine ⟨hwy_eq, ?_⟩
      have hwx_eq : cubeWeight x = r := by omega
      have hxz : cubeZeroSupp x ∈ colexInitSeg n (n - r) t := by
        rcases hx_layer with h | ⟨_, h⟩
        · omega
        · exact h
      have hzy_card : (cubeZeroSupp y).card = n - r - 1 := by
        rw [card_cubeZeroSupp, hwy_eq]; omega
      have hzx_card : (cubeZeroSupp x).card = n - r := by
        rw [card_cubeZeroSupp, hwx_eq]
      have hmem_sh : cubeZeroSupp y ∈ ∂ (colexInitSeg n (n - r) t) := by
        rcases (cubeHammingDist_le_one_iff x y).mp hdist with h | ⟨i, hix, h⟩ | ⟨i, hix, h⟩
        · rw [h] at hzy_card; omega
        · rw [Finset.mem_shadow_iff]
          exact ⟨cubeZeroSupp x, hxz, i, hix, h.symm⟩
        · rw [h, Finset.card_insert_of_notMem hix] at hzy_card; omega
      rw [hsh.left] at hmem_sh
      have hsub : n - (r + 1) = n - r - 1 := by omega
      rwa [hsub]
    · exact Or.inl hwy_lt
  · rintro (hwy_lt | ⟨hwy_eq, hyz⟩)
    · rcases (by omega : cubeWeight y ≤ r).eq_or_lt with hwy_eq | hwy_lt'
      · cases r with
        | zero =>
          refine ⟨y, (mem_harperVertexSeg_layer_iff (by omega) ht2 y).mpr (Or.inr ⟨hwy_eq, ?_⟩), by
            simp [cubeHammingDist]⟩
          have h1 : t = 1 := by simp at ht2; omega
          subst h1
          rw [Nat.sub_zero, colexInitSeg_eq_powersetCard (by simp)]
          exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
            rw [card_cubeZeroSupp, hwy_eq, Nat.sub_zero]⟩
        | succ r' =>
          have hne : (cubeSupp y).Nonempty := Finset.card_pos.mp (by change 0 < cubeWeight y; omega)
          obtain ⟨i, hi⟩ := hne
          let x := flipCubeBit y i
          have hxy : cubeHammingDist x y ≤ 1 := by
            rw [cubeHammingDist_eq_card_symmDiff]
            have hsd : cubeSupp x ∆ cubeSupp y = {i} := by
              ext j
              simp only [Finset.mem_symmDiff, cubeSupp, Finset.mem_filter, Finset.mem_univ,
                true_and, Finset.mem_singleton]
              by_cases hji : j = i
              · subst hji
                have hyi : y j = true := (Finset.mem_filter.mp hi).right
                simp [x, flipCubeBit_self, hyi]
              · simp [x, flipCubeBit_of_ne y hji, hji]
            rw [hsd]; simp
          have hwx : cubeWeight x < r' + 1 := by
            have hsup : cubeSupp x = (cubeSupp y).erase i := by
              ext j
              simp only [cubeSupp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
              by_cases hji : j = i
              · subst hji
                have hyi : y j = true := (Finset.mem_filter.mp hi).right
                simp [x, flipCubeBit_self, hyi]
              · simp [x, flipCubeBit_of_ne y hji, hji]
            change (cubeSupp x).card < r' + 1
            rw [hsup, Finset.card_erase_of_mem hi]
            change cubeWeight y - 1 < r' + 1
            omega
          exact ⟨x, (mem_harperVertexSeg_layer_iff hr.le ht2 x).mpr (Or.inl hwx), hxy⟩
      · exact ⟨y, (mem_harperVertexSeg_layer_iff hr.le ht2 y).mpr (Or.inl hwy_lt'), by
          simp [cubeHammingDist]⟩
    · have hsub : n - (r + 1) = n - r - 1 := by omega
      rw [hsub, ← hsh.left, Finset.mem_shadow_iff] at hyz
      obtain ⟨Z, hZ, i, hiZ, hZy⟩ := hyz
      let x := (cubeEquivFinset n).symm Zᶜ
      have hxz : cubeZeroSupp x = Z := by
        rw [cubeZeroSupp_eq_compl]
        change ((cubeEquivFinset n) ((cubeEquivFinset n).symm Zᶜ))ᶜ = Z
        rw [(cubeEquivFinset n).apply_symm_apply, compl_compl]
      have hwx : cubeWeight x = r := by
        have hZc : Z.card = n - r := (isInitSeg_colexInitSeg n (n - r) t).left hZ
        have h1 := card_cubeZeroSupp x
        have hle : cubeWeight x ≤ n := cubeWeight_le x
        rw [hxz, hZc] at h1
        omega
      refine ⟨x, (mem_harperVertexSeg_layer_iff hr.le ht2 x).mpr (Or.inr ⟨hwx, hxz.symm ▸ hZ⟩), ?_⟩
      rw [cubeHammingDist_le_one_iff]
      right; left
      exact ⟨i, hxz.symm ▸ hiZ, by rw [hxz, hZy]⟩

/-- Cardinality of `harperVertexSeg n m`, preservation of initial segments under `cubeClosedBall 1`,
and exact cascade formula for `cubeClosedBall 1 (harperVertexSeg n m)`. -/
theorem harperVertexSeg_card_and_ball1_formula (n : ℕ) :
    (∀ m : ℕ, (harperVertexSeg n m).card = min m (2 ^ n)) ∧
      (∀ m : ℕ,
        cubeClosedBall 1 (harperVertexSeg n m) =
          harperVertexSeg n (cubeClosedBall 1 (harperVertexSeg n m)).card) ∧
      ∀ r t : ℕ, r < n → 1 ≤ t → t ≤ n.choose r →
        (cubeClosedBall 1 (harperVertexSeg n ((∑ j ∈ Finset.range r, n.choose j) + t))).card =
          (∑ j ∈ Finset.range (r + 1), n.choose j) + cascadeShadow (n - r) t := by
  have hformula : ∀ r t : ℕ, r < n → 1 ≤ t → t ≤ n.choose r →
      (cubeClosedBall 1 (harperVertexSeg n ((∑ j ∈ Finset.range r, n.choose j) + t))).card =
        (∑ j ∈ Finset.range (r + 1), n.choose j) + cascadeShadow (n - r) t := by
    intro r t hr ht1 ht2
    rw [cubeClosedBall1_harperVertexSeg_layer hr ht1 ht2, card_harperVertexSeg]
    have hcs_le : cascadeShadow (n - r) t ≤ n.choose (r + 1) :=
      cascadeShadow_sub_le_choose_succ hr ht2
    have htot_le : (∑ j ∈ Finset.range (r + 1), n.choose j) + cascadeShadow (n - r) t ≤ 2 ^ n := by
      calc (∑ j ∈ Finset.range (r + 1), n.choose j) + cascadeShadow (n - r) t
          ≤ (∑ j ∈ Finset.range (r + 1), n.choose j) + n.choose (r + 1) :=
            Nat.add_le_add_left hcs_le _
        _ = ∑ j ∈ Finset.range (r + 2), n.choose j := (Finset.sum_range_succ _ _).symm
        _ ≤ 2 ^ n := sum_range_choose_le_two_pow n (r + 2) (by omega)
    exact min_eq_left htot_le
  refine ⟨card_harperVertexSeg n, ?_, hformula⟩
  intro m
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · have he : harperVertexSeg n 0 = ∅ := by simp [harperVertexSeg]
    have hb : cubeClosedBall 1 (∅ : Finset (Fin n → Bool)) = ∅ := by simp [cubeClosedBall]
    rw [he, hb, Finset.card_empty, he]
  · rcases le_or_gt (2 ^ n) m with hbig | hlt
    · have hu : harperVertexSeg n m = Finset.univ := by
        refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
        rw [card_harperVertexSeg, min_eq_right hbig, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin]
      have hbu : cubeClosedBall 1 (Finset.univ : Finset (Fin n → Bool)) = Finset.univ := by
        ext y; simp only [cubeClosedBall, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact ⟨y, by simp [cubeHammingDist]⟩
      have hu2 : harperVertexSeg n (2 ^ n) = Finset.univ := by
        refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
        rw [card_harperVertexSeg, min_self, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin]
      rw [hu, hbu, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hu2]
    · have hex_r : ∃ r < n, (∑ j ∈ Finset.range r, n.choose j) < m ∧
          m ≤ ∑ j ∈ Finset.range (r + 1), n.choose j := by
        have hset_ne : ((Finset.range n).filter fun r =>
            ∑ j ∈ Finset.range r, n.choose j < m).Nonempty := by
          refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, by simp; omega⟩⟩
          cases n with
          | zero => simp at hlt; omega
          | succ n' => exact Nat.zero_lt_succ n'
        let r := ((Finset.range n).filter fun r =>
          ∑ j ∈ Finset.range r, n.choose j < m).max' hset_ne
        have hr_mem := Finset.max'_mem _ hset_ne
        have hr_lt : r < n := Finset.mem_range.mp (Finset.mem_filter.mp hr_mem).left
        have hr_sum : ∑ j ∈ Finset.range r, n.choose j < m := (Finset.mem_filter.mp hr_mem).right
        refine ⟨r, hr_lt, hr_sum, ?_⟩
        by_contra hgt
        push Not at hgt
        rcases (Nat.succ_le_of_lt hr_lt).eq_or_lt with hrn | hr1_lt
        · have hfull : ∑ j ∈ Finset.range (r + 1), n.choose j = 2 ^ n - 1 := by
            have h1 := Nat.sum_range_choose n
            rw [Finset.sum_range_succ, Nat.choose_self] at h1
            rw [show r + 1 = n from hrn]
            omega
          omega
        · have hmem1 : r + 1 ∈ (Finset.range n).filter fun r =>
              ∑ j ∈ Finset.range r, n.choose j < m :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr1_lt, hgt⟩
          have hle1 : r + 1 ≤ r := Finset.le_max' _ (r + 1) hmem1
          omega
      obtain ⟨r, hr, hlo, hhi⟩ := hex_r
      let t := m - ∑ j ∈ Finset.range r, n.choose j
      have hm_eq : m = (∑ j ∈ Finset.range r, n.choose j) + t := by omega
      have ht1 : 1 ≤ t := by omega
      have ht2 : t ≤ n.choose r := by rw [Finset.sum_range_succ] at hhi; omega
      rw [hm_eq, hformula r t hr ht1 ht2]
      exact cubeClosedBall1_harperVertexSeg_layer hr ht1 ht2

/-! #### Zero-Exception `(U, V)`-Compression Proof of Harper Vertex Isoperimetry -/

private def HSetLT {n : ℕ} (A B : Finset (Fin n)) : Prop :=
  A.card < B.card ∨ (A.card = B.card ∧ toColex B < toColex A)

private instance instDecidableRelHSetLT (n : ℕ) : DecidableRel (@HSetLT n) :=
  fun A B => by unfold HSetLT; infer_instance

private theorem harperLT_iff_hSetLT {n : ℕ} (x y : Fin n → Bool) :
    HarperLT x y ↔ HSetLT (cubeSupp x) (cubeSupp y) := by
  have h1 : (Finset.univ.filter fun i : Fin n => x i = false) = (cubeSupp x)ᶜ :=
    cubeZeroSupp_eq_compl x
  have h2 : (Finset.univ.filter fun i : Fin n => y i = false) = (cubeSupp y)ᶜ :=
    cubeZeroSupp_eq_compl y
  unfold HarperLT HSetLT
  rw [h1, h2, toColex_compl_lt_toColex_compl_iff]
  rfl

private theorem hSetLT_irrefl {n : ℕ} (A : Finset (Fin n)) : ¬ HSetLT A A := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

private theorem hSetLT_trans {n : ℕ} (A B C : Finset (Fin n))
    (hAB : HSetLT A B) (hBC : HSetLT B C) : HSetLT A C := by
  rcases hAB with h1 | ⟨he1, hc1⟩ <;> rcases hBC with h2 | ⟨he2, hc2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (he2 ▸ h1)
  · exact Or.inl (he1.symm ▸ h2)
  · exact Or.inr ⟨he1.trans he2, lt_trans hc2 hc1⟩

private theorem hSetLT_total {n : ℕ} (A B : Finset (Fin n)) (hne : A ≠ B) :
    HSetLT A B ∨ HSetLT B A := by
  have hne' : (cubeEquivFinset n).symm A ≠ (cubeEquivFinset n).symm B :=
    fun h => hne ((cubeEquivFinset n).symm.injective h)
  have hA : cubeSupp ((cubeEquivFinset n).symm A) = A := (cubeEquivFinset n).apply_symm_apply A
  have hB : cubeSupp ((cubeEquivFinset n).symm B) = B := (cubeEquivFinset n).apply_symm_apply B
  rcases harperLT_total _ _ hne' with h | h
  · rw [harperLT_iff_hSetLT, hA, hB] at h; exact Or.inl h
  · rw [harperLT_iff_hSetLT, hA, hB] at h; exact Or.inr h

private def hSetRank {n : ℕ} (A : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter fun B : Finset (Fin n) => HSetLT B A).card

private theorem hSetRank_lt_of_hSetLT {n : ℕ} {A B : Finset (Fin n)} (h : HSetLT A B) :
    hSetRank A < hSetRank B := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro C hC
    rw [Finset.mem_filter] at hC ⊢
    exact ⟨Finset.mem_univ _, hSetLT_trans C A B hC.right h⟩
  · intro heq
    have hA : A ∈ Finset.univ.filter fun C => HSetLT C B :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    rw [← heq, Finset.mem_filter] at hA
    exact hSetLT_irrefl A hA.right

private def setBall1 {n : ℕ} (ℱ : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun B => ∃ A ∈ ℱ, (A ∆ B).card ≤ 1

private theorem card_setBall1_image {n : ℕ} (S : Finset (Fin n → Bool)) :
    (setBall1 (S.image cubeSupp)).card = (cubeClosedBall 1 S).card := by
  refine Finset.card_bij (fun B _ => (cubeEquivFinset n).symm B) ?_ ?_ ?_
  · intro B hB
    obtain ⟨A, hA, hdist⟩ := (Finset.mem_filter.mp hB).right
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hA
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxS, ?_⟩
    rw [cubeHammingDist_eq_card_symmDiff]
    change (cubeSupp x ∆ (cubeEquivFinset n) ((cubeEquivFinset n).symm B)).card ≤ 1
    rwa [(cubeEquivFinset n).apply_symm_apply]
  · intro _ _ _ _ h; exact (cubeEquivFinset n).symm.injective h
  · intro y hy
    obtain ⟨x, hxS, hdist⟩ := (Finset.mem_filter.mp hy).right
    refine ⟨cubeSupp y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, cubeSupp x,
      Finset.mem_image_of_mem _ hxS, by rwa [← cubeHammingDist_eq_card_symmDiff]⟩,
      (cubeEquivFinset n).symm_apply_apply y⟩

private theorem symmDiff_card_le_one_iff {n : ℕ} (A B : Finset (Fin n)) :
    (A ∆ B).card ≤ 1 ↔ B = A ∨ (∃ i ∉ A, B = insert i A) ∨ (∃ i ∈ A, B = A.erase i) := by
  constructor
  · intro hle
    rcases Nat.eq_zero_or_pos (A ∆ B).card with h0 | hpos
    · left; exact (Finset.symmDiff_eq_empty.mp (Finset.card_eq_zero.mp h0)).symm
    · have h1 : (A ∆ B).card = 1 := by omega
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
      have him : i ∈ A ∆ B := hi ▸ Finset.mem_singleton_self i
      rcases Finset.mem_symmDiff.mp him with ⟨hiA, hiB⟩ | ⟨hiB, hiA⟩
      · right; right
        refine ⟨i, hiA, ?_⟩
        ext j
        by_cases hji : j = i
        · subst hji; simp [hiB]
        · have hjnot : j ∉ A ∆ B := by rw [hi, Finset.mem_singleton]; exact hji
          rw [Finset.mem_symmDiff] at hjnot
          simp only [Finset.mem_erase, hji, ne_eq, not_false_eq_true, true_and]
          tauto
      · right; left
        refine ⟨i, hiA, ?_⟩
        ext j
        by_cases hji : j = i
        · subst hji; simp [hiB]
        · have hjnot : j ∉ A ∆ B := by rw [hi, Finset.mem_singleton]; exact hji
          rw [Finset.mem_symmDiff] at hjnot
          simp only [Finset.mem_insert, hji, false_or]
          tauto
  · rintro (rfl | ⟨i, hiA, rfl⟩ | ⟨i, hiA, rfl⟩)
    · simp
    · have hsd : A ∆ insert i A = {i} := by
        ext j; simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
        by_cases hji : j = i
        · subst hji; simp [hiA]
        · simp [hji]
      rw [hsd]; simp
    · have hsd : A ∆ A.erase i = {i} := by
        ext j; simp only [Finset.mem_symmDiff, Finset.mem_erase, Finset.mem_singleton]
        by_cases hji : j = i
        · subst hji; simp [hiA]
        · simp [hji]
      rw [hsd]; simp

private def cUVStep {n : ℕ} (U V : Finset (Fin n)) (ℱ : Finset (Finset (Fin n)))
    (A : Finset (Fin n)) : Finset (Fin n) :=
  if V ⊆ A ∧ Disjoint U A ∧ (A \ V) ∪ U ∉ ℱ then (A \ V) ∪ U else A

private def cUV {n : ℕ} (U V : Finset (Fin n)) (ℱ : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) :=
  ℱ.image (cUVStep U V ℱ)

private theorem cUV_swap_inv {n : ℕ} {U V A : Finset (Fin n)}
    (hdisj : Disjoint U V) (hVA : V ⊆ A) (hUA : Disjoint U A) :
    (((A \ V) ∪ U) \ U) ∪ V = A := by
  ext x
  simp only [Finset.mem_union, Finset.mem_sdiff]
  have h1 : x ∈ U → x ∉ A := fun hx => Finset.disjoint_left.mp hUA hx
  have h2 : x ∈ V → x ∈ A := fun hx => hVA hx
  have h3 : x ∈ U → x ∉ V := fun hx => Finset.disjoint_left.mp hdisj hx
  tauto

private theorem hSetLT_of_swap {n : ℕ} {U V A : Finset (Fin n)}
    (hdisj : Disjoint U V) (hUV : HSetLT U V) (hVA : V ⊆ A) (hUA : Disjoint U A) :
    HSetLT ((A \ V) ∪ U) A := by
  have hdisj' : Disjoint (A \ V) U :=
    Disjoint.mono_left Finset.sdiff_subset hUA.symm
  have hcard : ((A \ V) ∪ U).card = A.card - V.card + U.card := by
    rw [Finset.card_union_of_disjoint hdisj', Finset.card_sdiff_of_subset hVA]
  have hVle : V.card ≤ A.card := Finset.card_le_card hVA
  rcases hUV with hlt | ⟨heq, hcol⟩
  · exact Or.inl (by omega)
  · right
    refine ⟨by omega, ?_⟩
    have hsd : A ∆ ((A \ V) ∪ U) = V ∆ U := by
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_union, Finset.mem_sdiff]
      have h1 : x ∈ U → x ∉ A := fun hx => Finset.disjoint_left.mp hUA hx
      have h2 : x ∈ V → x ∈ A := fun hx => hVA hx
      have h3 : x ∈ U → x ∉ V := fun hx => Finset.disjoint_left.mp hdisj hx
      tauto
    rw [Finset.Colex.toColex_lt_toColex_iff_max'_mem] at hcol ⊢
    obtain ⟨hneVU, hmaxU⟩ := hcol
    have hneAA : A ≠ (A \ V) ∪ U := fun h =>
      hneVU (Finset.symmDiff_eq_empty.mp (hsd.symm.trans (by rw [← h, symmDiff_self]; rfl)))
    refine ⟨hneAA, ?_⟩
    have hmax_eq : (A ∆ ((A \ V) ∪ U)).max' (Finset.symmDiff_nonempty.mpr hneAA) =
        (V ∆ U).max' (Finset.symmDiff_nonempty.mpr hneVU) := by congr 1
    rw [hmax_eq]
    exact Finset.mem_union_right _ hmaxU

private theorem cUVStep_injOn {n : ℕ} {U V : Finset (Fin n)} (hdisj : Disjoint U V)
    (ℱ : Finset (Finset (Fin n))) : Set.InjOn (cUVStep U V ℱ) ℱ := by
  intro A₁ hA₁ A₂ hA₂ hEq
  unfold cUVStep at hEq
  split_ifs at hEq with h1 h2 h2
  · have h := congrArg (fun S => (S \ U) ∪ V) hEq
    rw [cUV_swap_inv hdisj h1.left h1.right.left, cUV_swap_inv hdisj h2.left h2.right.left] at h
    exact h
  · exact absurd (hEq ▸ hA₂) h1.right.right
  · exact absurd (hEq.symm ▸ hA₁) h2.right.right
  · exact hEq

private theorem card_cUV {n : ℕ} {U V : Finset (Fin n)} (hdisj : Disjoint U V)
    (ℱ : Finset (Finset (Fin n))) : (cUV U V ℱ).card = ℱ.card :=
  Finset.card_image_of_injOn (cUVStep_injOn hdisj ℱ)

private theorem cUV_rank_sum_lt {n : ℕ} {U V : Finset (Fin n)} (hdisj : Disjoint U V)
    (hUV : HSetLT U V) (ℱ : Finset (Finset (Fin n))) (hne : cUV U V ℱ ≠ ℱ) :
    ∑ A ∈ cUV U V ℱ, hSetRank A < ∑ A ∈ ℱ, hSetRank A := by
  rw [cUV, Finset.sum_image (cUVStep_injOn hdisj ℱ)]
  refine Finset.sum_lt_sum ?_ ?_
  · intro A _
    unfold cUVStep
    split_ifs with h
    · exact le_of_lt (hSetRank_lt_of_hSetLT (hSetLT_of_swap hdisj hUV h.left h.right.left))
    · exact le_rfl
  · have hex : ∃ A ∈ ℱ, cUVStep U V ℱ A ≠ A := by
      by_contra hall
      push Not at hall
      apply hne
      rw [cUV, Finset.image_congr hall, Finset.image_id']
    obtain ⟨A, hA, hAne⟩ := hex
    refine ⟨A, hA, ?_⟩
    unfold cUVStep at hAne ⊢
    by_cases h : V ⊆ A ∧ Disjoint U A ∧ (A \ V) ∪ U ∉ ℱ
    · rw [ite_eq_left h]
      exact hSetRank_lt_of_hSetLT (hSetLT_of_swap hdisj hUV h.left h.right.left)
    · rw [ite_eq_right h] at hAne
      exact absurd rfl hAne

private theorem hSetLT_subpair_selector {n : ℕ} {U V : Finset (Fin n)}
    (hdisj : Disjoint U V) (hUV : HSetLT U V) {i : Fin n} (hi : i ∈ V) :
    (U = ∅ ∧ V = {i}) ∨
    (U = ∅ ∧ HSetLT ∅ (V.erase i)) ∨
    (∃ u ∈ U, (U = {u} ∧ V = {i}) ∨ HSetLT (U.erase u) (V.erase i)) := by
  by_cases hU0 : U = ∅
  · subst hU0
    by_cases hV1 : V = {i}
    · exact Or.inl ⟨rfl, hV1⟩
    · right; left
      refine ⟨rfl, Or.inl ?_⟩
      have hne : (V.erase i).Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        intro he
        apply hV1
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hx
          by_contra hxi
          have : x ∈ V.erase i := Finset.mem_erase.mpr ⟨hxi, hx⟩
          rw [he] at this
          exact Finset.notMem_empty x this
        · rintro rfl; exact hi
      simpa using Finset.card_pos.mpr hne
  · right; right
    have hUne : U.Nonempty := Finset.ne_empty_iff_nonempty.mp hU0
    rcases hUV with hlt | ⟨heq, hcol⟩
    · obtain ⟨u, hu⟩ := hUne
      refine ⟨u, hu, Or.inr (Or.inl ?_)⟩
      have h1 := Finset.card_pos.mpr ⟨u, hu⟩
      have h2 := Finset.card_pos.mpr ⟨i, hi⟩
      rw [Finset.card_erase_of_mem hu, Finset.card_erase_of_mem hi]
      omega
    · by_cases hU1 : U.card = 1
      · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hU1
        have hV1 : V.card = 1 := by omega
        obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hV1
        have hvi : v = i := (Finset.mem_singleton.mp (hv ▸ hi)).symm
        exact ⟨u, hu ▸ Finset.mem_singleton_self u, Or.inl ⟨hu, by rw [hv, hvi]⟩⟩
      · have hUge2 : 2 ≤ U.card := by
          have := Finset.card_pos.mpr hUne; omega
        rw [Finset.Colex.toColex_lt_toColex_iff_max'_mem] at hcol
        obtain ⟨hneVU, hmaxU⟩ := hcol
        let m := (V ∆ U).max' (Finset.symmDiff_nonempty.mpr hneVU)
        have hmU : m ∈ U := hmaxU
        have hne_Um : (U.erase m).Nonempty := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem hmU]; omega)
        obtain ⟨u, hu⟩ := hne_Um
        have hum : u ≠ m := (Finset.mem_erase.mp hu).left
        have huU : u ∈ U := (Finset.mem_erase.mp hu).right
        refine ⟨u, huU, Or.inr (Or.inr ⟨?_, ?_⟩)⟩
        · rw [Finset.card_erase_of_mem huU, Finset.card_erase_of_mem hi, heq]
        · rw [Finset.Colex.toColex_lt_toColex_iff_max'_mem]
          have hm_in_sd : m ∈ V.erase i ∆ U.erase u := by
            rw [Finset.mem_symmDiff]
            right
            have hmV : m ∉ V := Finset.disjoint_left.mp hdisj hmU
            exact ⟨Finset.mem_erase.mpr ⟨hum.symm, hmU⟩, fun h => hmV (Finset.mem_of_mem_erase h)⟩
          have hne' : V.erase i ≠ U.erase u := fun h => by
            rw [h, symmDiff_self] at hm_in_sd
            exact Finset.notMem_empty m hm_in_sd
          refine ⟨hne', ?_⟩
          have hsub : V.erase i ∆ U.erase u ⊆ V ∆ U := by
            intro x hx
            rw [Finset.mem_symmDiff] at hx ⊢
            rcases hx with ⟨hxV, hxU⟩ | ⟨hxU, hxV⟩
            · left
              have hxV' := Finset.mem_of_mem_erase hxV
              exact ⟨hxV', Finset.disjoint_right.mp hdisj hxV'⟩
            · right
              have hxU' := Finset.mem_of_mem_erase hxU
              exact ⟨hxU', Finset.disjoint_left.mp hdisj hxU'⟩
          have hmax_eq : (V.erase i ∆ U.erase u).max' (Finset.symmDiff_nonempty.mpr hne') = m := by
            refine le_antisymm ?_ (Finset.le_max' _ m hm_in_sd)
            exact Finset.le_max' (V ∆ U) _ (hsub (Finset.max'_mem _ _))
          rw [hmax_eq]
          exact Finset.mem_erase.mpr ⟨hum.symm, hmU⟩

private theorem setBall1_cUV_subset {n : ℕ} {U V : Finset (Fin n)} (hdisj : Disjoint U V)
    (hUV : HSetLT U V) (ℱ : Finset (Finset (Fin n)))
    (hcomp : ∀ U' V' : Finset (Fin n), Disjoint U' V' → HSetLT U' V' →
      U'.card + V'.card < U.card + V.card →
      ∀ A ∈ ℱ, V' ⊆ A → Disjoint U' A → (A \ V') ∪ U' ∈ ℱ) :
    setBall1 (cUV U V ℱ) ⊆ cUV U V (setBall1 ℱ) := by
  have hmem_cUV : ∀ 𝒢 : Finset (Finset (Fin n)), ∀ B : Finset (Fin n),
      B ∈ cUV U V 𝒢 ↔
        (B ∈ 𝒢 ∧ ¬ (V ⊆ B ∧ Disjoint U B ∧ (B \ V) ∪ U ∉ 𝒢)) ∨
        (U ⊆ B ∧ Disjoint V B ∧ (B \ U) ∪ V ∈ 𝒢 ∧ B ∉ 𝒢) := by
    intro 𝒢 B
    simp only [cUV, Finset.mem_image, cUVStep]
    constructor
    · rintro ⟨A, hA, hEq⟩
      split_ifs at hEq with h
      · right
        have hdisj' : Disjoint V ((A \ V) ∪ U) :=
          Finset.disjoint_union_right.mpr ⟨Finset.disjoint_sdiff, hdisj.symm⟩
        rw [← hEq]
        refine ⟨Finset.subset_union_right, hdisj', ?_, h.right.right⟩
        rw [cUV_swap_inv hdisj h.left h.right.left]
        exact hA
      · left
        subst hEq
        exact ⟨hA, h⟩
    · rintro (⟨hB, hnot⟩ | ⟨hUB, hVB, hmem, hBnot⟩)
      · exact ⟨B, hB, ite_eq_right hnot⟩
      · refine ⟨(B \ U) ∪ V, hmem, ?_⟩
        have h1 : V ⊆ (B \ U) ∪ V := Finset.subset_union_right
        have h2 : Disjoint U ((B \ U) ∪ V) :=
          Finset.disjoint_union_right.mpr ⟨Finset.disjoint_sdiff, hdisj⟩
        have h3 : (((B \ U) ∪ V) \ V) ∪ U = B := cUV_swap_inv hdisj.symm hUB hVB
        rw [ite_eq_left ⟨h1, h2, h3.symm ▸ hBnot⟩, h3]
  have hball_of_mem : ∀ A ∈ ℱ, ∀ B : Finset (Fin n), (A ∆ B).card ≤ 1 → B ∈ setBall1 ℱ :=
    fun A hA B h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, A, hA, h⟩
  have hswap_dist : ∀ A B : Finset (Fin n),
      V ⊆ A → Disjoint U A → V ⊆ B → Disjoint U B → (A ∆ B).card ≤ 1 →
      (((A \ V) ∪ U) ∆ ((B \ V) ∪ U)).card ≤ 1 := by
    intro A B hVA hUA hVB hUB h
    have hsd : ((A \ V) ∪ U) ∆ ((B \ V) ∪ U) = A ∆ B := by
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_union, Finset.mem_sdiff]
      have h1 : x ∈ U → x ∉ A := fun hx => Finset.disjoint_left.mp hUA hx
      have h2 : x ∈ U → x ∉ B := fun hx => Finset.disjoint_left.mp hUB hx
      have h3 : x ∈ V → x ∈ A := fun hx => hVA hx
      have h4 : x ∈ V → x ∈ B := fun hx => hVB hx
      tauto
    rwa [hsd]
  have hcomp_erase_u : ∀ {i : Fin n} (hiU : i ∈ U) {A : Finset (Fin n)} (hA : A ∈ ℱ)
      (hVA : V ⊆ A) (hUA : Disjoint (U.erase i) A),
      (A \ V) ∪ U.erase i ∈ ℱ := fun {i} hiU {A} hA hVA hUA => by
    have hdisj' : Disjoint (U.erase i) V := Disjoint.mono_left (Finset.erase_subset i U) hdisj
    have hlt' : HSetLT (U.erase i) V := Or.inl (by
      have := Finset.card_pos.mpr ⟨i, hiU⟩
      rw [Finset.card_erase_of_mem hiU]
      rcases hUV with h | ⟨h, _⟩ <;> omega)
    have hsum' : (U.erase i).card + V.card < U.card + V.card := by
      rw [Finset.card_erase_of_mem hiU]
      have := Finset.card_pos.mpr ⟨i, hiU⟩; omega
    exact hcomp (U.erase i) V hdisj' hlt' hsum' A hA hVA hUA
  have hcomp_erase_v : ∀ {i : Fin n} (hiV : i ∈ V) (hlt' : HSetLT ∅ (V.erase i))
      {A : Finset (Fin n)} (hA : A ∈ ℱ) (hVA : V.erase i ⊆ A),
      (A \ V.erase i) ∪ ∅ ∈ ℱ := fun {i} hiV hlt' {A} hA hVA => by
    have hsum' : (∅ : Finset (Fin n)).card + (V.erase i).card < U.card + V.card := by
      rw [Finset.card_empty, Finset.card_erase_of_mem hiV]
      have := Finset.card_pos.mpr ⟨i, hiV⟩; omega
    exact hcomp ∅ (V.erase i) (Finset.disjoint_empty_left _) hlt' hsum' A hA hVA
      (Finset.disjoint_empty_left _)
  have hcomp_erase_uv : ∀ {u i : Fin n} (huU : u ∈ U) (hiV : i ∈ V)
      (hlt' : HSetLT (U.erase u) (V.erase i)) {A : Finset (Fin n)} (hA : A ∈ ℱ)
      (hVA : V.erase i ⊆ A) (hUA : Disjoint (U.erase u) A),
      (A \ V.erase i) ∪ U.erase u ∈ ℱ := fun {u i} huU hiV hlt' {A} hA hVA hUA => by
    have hdisj' : Disjoint (U.erase u) (V.erase i) :=
      Disjoint.mono (Finset.erase_subset u U) (Finset.erase_subset i V) hdisj
    have hsum' : (U.erase u).card + (V.erase i).card < U.card + V.card := by
      rw [Finset.card_erase_of_mem huU, Finset.card_erase_of_mem hiV]
      have := Finset.card_pos.mpr ⟨u, huU⟩; have := Finset.card_pos.mpr ⟨i, hiV⟩; omega
    exact hcomp (U.erase u) (V.erase i) hdisj' hlt' hsum' A hA hVA hUA
  intro y hy
  obtain ⟨x', hx', hdist⟩ := (Finset.mem_filter.mp hy).right
  rw [hmem_cUV]
  by_cases hyCond : V ⊆ y ∧ Disjoint U y
  · -- Case 2: `V ⊆ y ∧ Disjoint U y`. We must show `y ∈ setBall1 ℱ ∧ (y \ V) ∪ U ∈ setBall1 ℱ`.
    obtain ⟨hVy, hUy⟩ := hyCond
    have hy_in_and_star : y ∈ setBall1 ℱ ∧ (y \ V) ∪ U ∈ setBall1 ℱ := by
      rcases (hmem_cUV ℱ x').mp hx' with ⟨hx'ℱ, hx'not⟩ | ⟨hUx', hVx', hxℱ, hx'notℱ⟩
      · refine ⟨hball_of_mem x' hx'ℱ y hdist, ?_⟩
        rcases (symmDiff_card_le_one_iff y x').mp (by rwa [symmDiff_comm]) with
          rfl | ⟨i, hiy, rfl⟩ | ⟨i, hiy, rfl⟩
        · have hx'_in : (x' \ V) ∪ U ∈ ℱ := by
            by_contra hnot; exact hx'not ⟨hVy, hUy, hnot⟩
          exact hball_of_mem _ hx'_in _ (by simp)
        · by_cases hiU : i ∈ U
          · have hVi : V ⊆ insert i y := hVy.trans (Finset.subset_insert i y)
            have hUi : Disjoint (U.erase i) (insert i y) :=
              Finset.disjoint_insert_right.mpr
                ⟨Finset.notMem_erase i U, Disjoint.mono_left (Finset.erase_subset i U) hUy⟩
            have hmem := hcomp_erase_u hiU hx'ℱ hVi hUi
            have heq : (insert i y \ V) ∪ U.erase i = (y \ V) ∪ U := by
              ext z
              simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
              have hiV : i ∉ V := Finset.disjoint_left.mp hdisj hiU
              by_cases hzi : z = i
              · subst hzi; simp [hiU, hiV]
              · simp [hzi]
            rw [heq] at hmem
            exact hball_of_mem _ hmem _ (by simp)
          · have hVi : V ⊆ insert i y := hVy.trans (Finset.subset_insert i y)
            have hUi : Disjoint U (insert i y) := Finset.disjoint_insert_right.mpr ⟨hiU, hUy⟩
            have hx'_in : (insert i y \ V) ∪ U ∈ ℱ := by
              by_contra hnot; exact hx'not ⟨hVi, hUi, hnot⟩
            exact hball_of_mem _ hx'_in _ (hswap_dist _ _ hVi hUi hVy hUy hdist)
        · by_cases hiV : i ∈ V
          · rcases hSetLT_subpair_selector hdisj hUV hiV with
              ⟨rfl, rfl⟩ | ⟨rfl, hlt'⟩ | ⟨u, huU, ⟨rfl, rfl⟩ | hlt'⟩
            · have heq : (y \ {i}) ∪ ∅ = y.erase i := by
                ext z; simp [Finset.mem_sdiff, Finset.mem_erase, and_comm]
              rw [heq]
              exact hball_of_mem _ hx'ℱ _ (by simp)
            · have hmem := hcomp_erase_v hiV hlt' hx'ℱ (Finset.erase_subset_erase i hVy)
              have heq : (y.erase i \ V.erase i) ∪ ∅ = (y \ V) ∪ ∅ := by
                ext z; simp only [Finset.union_empty, Finset.mem_sdiff, Finset.mem_erase]
                by_cases hzi : z = i
                · subst hzi; simp [hiV]
                · simp [hzi]
              rw [heq] at hmem
              exact hball_of_mem _ hmem _ (by simp)
            · refine hball_of_mem (y.erase i) hx'ℱ ((y \ {i}) ∪ {u}) ?_
              have hsd : y.erase i ∆ ((y \ {i}) ∪ {u}) = {u} := by
                ext z
                have huy : u ∉ y := Finset.disjoint_left.mp hUy (Finset.mem_singleton_self u)
                simp only [Finset.mem_symmDiff, Finset.mem_erase, Finset.mem_union,
                  Finset.mem_sdiff, Finset.mem_singleton]
                by_cases hzu : z = u
                · subst hzu; simp [huy]
                · by_cases hzi : z = i
                  · subst hzi; simp [hzu]
                  · simp only [hzu, hzi, not_false_eq_true, iff_false]
                    tauto
              rw [hsd]; simp
            · have hmem := hcomp_erase_uv huU hiV hlt' hx'ℱ (Finset.erase_subset_erase i hVy)
                (Disjoint.mono (Finset.erase_subset u U) (Finset.erase_subset i y) hUy)
              refine hball_of_mem _ hmem _ ?_
              have hsd : ((y.erase i \ V.erase i) ∪ U.erase u) ∆ ((y \ V) ∪ U) = {u} := by
                ext z
                have huy : u ∉ y := Finset.disjoint_left.mp hUy huU
                have huV : u ∉ V := Finset.disjoint_left.mp hdisj huU
                simp only [Finset.mem_symmDiff, Finset.mem_union, Finset.mem_sdiff,
                  Finset.mem_erase, Finset.mem_singleton]
                by_cases hzu : z = u
                · subst hzu; simp [huU, huy]
                · by_cases hzi : z = i
                  · subst hzi; simp [hiV, hzu, Finset.disjoint_right.mp hdisj hiV]
                  · simp only [hzu, hzi, ne_eq, not_false_eq_true, true_and, iff_false]
                    tauto
              rw [hsd]; simp
          · have hVi : V ⊆ y.erase i := Finset.subset_erase.mpr ⟨hVy, hiV⟩
            have hUi : Disjoint U (y.erase i) := Disjoint.mono_right (Finset.erase_subset i y) hUy
            have hx'_in : (y.erase i \ V) ∪ U ∈ ℱ := by
              by_contra hnot; exact hx'not ⟨hVi, hUi, hnot⟩
            exact hball_of_mem _ hx'_in _ (hswap_dist _ _ hVi hUi hVy hUy hdist)
      · -- `x' ∈ cUV U V ℱ \ ℱ`: so `U ⊆ x'`, `Disjoint V x'`, while `V ⊆ y`, `Disjoint U y`!
        have hsub_sd : U ∪ V ⊆ x' ∆ y := by
          intro z hz
          rw [Finset.mem_symmDiff]
          rcases Finset.mem_union.mp hz with hzU | hzV
          · exact Or.inl ⟨hUx' hzU, Finset.disjoint_left.mp hUy hzU⟩
          · exact Or.inr ⟨hVy hzV, Finset.disjoint_left.mp hVx' hzV⟩
        have hcard_UV : (U ∪ V).card ≤ 1 := (Finset.card_le_card hsub_sd).trans hdist
        rw [Finset.card_union_of_disjoint hdisj] at hcard_UV
        have hVpos : 1 ≤ V.card := by
          rcases hUV with h | ⟨heq, hcol⟩
          · omega
          · rw [Finset.Colex.toColex_lt_toColex_iff_max'_mem] at hcol
            obtain ⟨hne, _⟩ := hcol
            by_contra h0
            have hV0 : V = ∅ := Finset.card_eq_zero.mp (by omega)
            have hU0 : U = ∅ := Finset.card_eq_zero.mp (by omega)
            exact hne (hV0.trans hU0.symm)
        have hU0 : U = ∅ := Finset.card_eq_zero.mp (by omega)
        have hV1 : V.card = 1 := by omega
        obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hV1
        subst hU0
        have hsd_eq : x' ∆ y = {v} := by
          refine Finset.eq_of_subset_of_card_le ?_ (by simpa using hdist) |>.symm
          simpa using hsub_sd
        have hy_eq : (x' \ ∅) ∪ {v} = y := by
          ext z
          simp only [Finset.sdiff_empty, Finset.mem_union, Finset.mem_singleton]
          by_cases hzv : z = v
          · subst hzv
            have hv : z ∈ y := hVy (Finset.mem_singleton_self z)
            simp [hv]
          · have hznot : z ∉ x' ∆ y := by rw [hsd_eq, Finset.mem_singleton]; exact hzv
            rw [Finset.mem_symmDiff] at hznot
            simp only [hzv, or_false]
            tauto
        rw [hy_eq] at hxℱ
        have hx'_eq : (y \ {v}) ∪ ∅ = x' := by
          rw [← hy_eq]
          have hvx' : v ∉ x' := Finset.disjoint_left.mp hVx' (Finset.mem_singleton_self v)
          ext z; simp only [Finset.sdiff_empty, Finset.union_empty, Finset.mem_sdiff,
            Finset.mem_union, Finset.mem_singleton]
          by_cases hzv : z = v
          · subst hzv; simp [hvx']
          · simp [hzv]
        rw [hx'_eq]
        exact ⟨hball_of_mem y hxℱ y (by simp), hball_of_mem y hxℱ x' (by rwa [symmDiff_comm])⟩
    left
    refine ⟨hy_in_and_star.left, fun h => h.right.right hy_in_and_star.right⟩
  · -- Case 1: `¬ (V ⊆ y ∧ Disjoint U y)`.
    by_cases hyB : y ∈ setBall1 ℱ
    · left
      exact ⟨hyB, fun h => hyCond ⟨h.left, h.right.left⟩⟩
    · -- `y ∉ setBall1 ℱ`, so `x' ∉ ℱ` (`x' ∈ cUV U V ℱ \ ℱ`, hence `x = (x' \ U) ∪ V ∈ ℱ`)
      rcases (hmem_cUV ℱ x').mp hx' with ⟨hx'ℱ, _⟩ | ⟨hUx', hVx', hxℱ, _⟩
      · exact absurd (hball_of_mem x' hx'ℱ y hdist) hyB
      · let x := (x' \ U) ∪ V
        have hVx : V ⊆ x := Finset.subset_union_right
        have hUx : Disjoint U x := Finset.disjoint_union_right.mpr ⟨Finset.disjoint_sdiff, hdisj⟩
        have hx_swap : (x \ V) ∪ U = x' := cUV_swap_inv hdisj.symm hUx' hVx'
        rcases (symmDiff_card_le_one_iff x' y).mp hdist with rfl | ⟨i, hix', rfl⟩ | ⟨i, hix', rfl⟩
        · right
          exact ⟨hUx', hVx', hball_of_mem x hxℱ x (by simp), hyB⟩
        · by_cases hiV : i ∈ V
          · -- `y = insert i x'`, `i ∈ V`: sub-pair selector contradicts `y ∉ setBall1 ℱ`!
            exfalso
            apply hyB
            rcases hSetLT_subpair_selector hdisj hUV hiV with
              ⟨rfl, rfl⟩ | ⟨rfl, hlt'⟩ | ⟨u, huU, ⟨rfl, rfl⟩ | hlt'⟩
            · have heq : insert i x' = x := by
                ext z; simp [x, Finset.mem_insert]
              rw [heq]; exact hball_of_mem x hxℱ x (by simp)
            · have hmem := hcomp_erase_v hiV hlt' hxℱ ((Finset.erase_subset i V).trans hVx)
              have heq : (x \ V.erase i) ∪ ∅ = insert i x' := by
                ext z
                have hzV' : z ∈ V → z ∉ x' := fun h => Finset.disjoint_left.mp hVx' h
                simp only [x, Finset.union_empty, Finset.sdiff_empty, Finset.mem_sdiff,
                  Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
                by_cases hzi : z = i
                · subst hzi; simp [hiV]
                · simp [hzi]; tauto
              rw [heq] at hmem
              exact hball_of_mem _ hmem _ (by simp)
            · refine hball_of_mem x hxℱ (insert i x') ?_
              have hsd : x ∆ insert i x' = {u} := by
                ext z
                have hux' : u ∈ x' := hUx' (Finset.mem_singleton_self u)
                have hix'V : i ∉ x' := hix'
                have hui : u ≠ i := fun h => hix' (h ▸ hux')
                simp only [x, Finset.mem_symmDiff, Finset.mem_union, Finset.mem_sdiff,
                  Finset.mem_singleton, Finset.mem_insert]
                by_cases hzu : z = u
                · subst hzu; simp [hux', hui]
                · by_cases hzi : z = i
                  · subst hzi; simp [hzu]
                  · simp only [hzu, hzi, not_false_eq_true, iff_false]
                    tauto
              rw [hsd]; simp
            · have hmem := hcomp_erase_uv huU hiV hlt' hxℱ ((Finset.erase_subset i V).trans hVx)
                (Disjoint.mono_left (Finset.erase_subset u U) hUx)
              refine hball_of_mem _ hmem _ ?_
              have hsd : ((x \ V.erase i) ∪ U.erase u) ∆ insert i x' = {u} := by
                ext z
                have huV : u ∉ V := Finset.disjoint_left.mp hdisj huU
                have hux' : u ∈ x' := hUx' huU
                have hui : u ≠ i := fun h => hix' (h ▸ hux')
                simp only [x, Finset.mem_symmDiff, Finset.mem_union, Finset.mem_sdiff,
                  Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
                by_cases hzu : z = u
                · subst hzu; simp [huU, hux', hui]
                · by_cases hzi : z = i
                  · subst hzi; simp [hiV, hzu]
                  · have hzV : z ∈ V → z ∉ x' := fun h => Finset.disjoint_left.mp hVx' h
                    have hzU : z ∈ U → z ∈ x' := fun h => hUx' h
                    simp only [hzu, hzi, false_or, ne_eq, not_false_eq_true, true_and, iff_false]
                    by_cases hzx' : z ∈ x'
                    · by_cases hzU' : z ∈ U
                      · simp [hzx', hzU', Finset.disjoint_left.mp hdisj hzU']
                      · have hzV' : z ∉ V := fun h => hzV h hzx'
                        simp [hzx', hzU', hzV']
                    · have hzU' : z ∉ U := fun h => hzx' (hzU h)
                      simp [hzx', hzU']
              rw [hsd]; simp
          · -- `i ∉ V` (and `i ∉ x'`, hence `i ∉ U`): `z = insert i x` compresses to `insert i x'`!
            right
            have hiU : i ∉ U := fun h => hix' (hUx' h)
            refine ⟨hUx'.trans (Finset.subset_insert i x'),
              Finset.disjoint_insert_right.mpr ⟨hiV, hVx'⟩, ?_, hyB⟩
            have hz_eq : (insert i x' \ U) ∪ V = insert i x := by
              ext z
              simp only [x, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert]
              by_cases hzi : z = i
              · subst hzi; simp [hiU]
              · simp [hzi]
            rw [hz_eq]
            exact hball_of_mem x hxℱ (insert i x) (by
              rw [symmDiff_card_le_one_iff]
              have hix : i ∉ x := by
                simp only [x, Finset.mem_union, Finset.mem_sdiff, not_or, not_and]
                exact ⟨fun h => absurd h hix', hiV⟩
              exact Or.inr (Or.inl ⟨i, hix, rfl⟩))
        · by_cases hiU : i ∈ U
          · -- `y = x'.erase i`, `i ∈ U`: `(U.erase i, V)`-compression gives `y ∈ ℱ`, contradiction!
            exfalso
            apply hyB
            have hmem := hcomp_erase_u hiU hxℱ hVx
              (Disjoint.mono_left (Finset.erase_subset i U) hUx)
            have heq : (x \ V) ∪ U.erase i = x'.erase i := by
              ext z
              simp only [x, Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase]
              have hzV : z ∈ V → z ∉ x' := fun h => Finset.disjoint_left.mp hVx' h
              have hzU : z ∈ U → z ∈ x' := fun h => hUx' h
              by_cases hzi : z = i
              · subst hzi; simp [hiU]
              · simp only [hzi, ne_eq, not_false_eq_true, true_and]
                by_cases hzx' : z ∈ x'
                · by_cases hzU' : z ∈ U
                  · simp [hzx', hzU']
                  · have hzV' : z ∉ V := fun h => hzV h hzx'
                    simp [hzx', hzU', hzV']
                · have hzU' : z ∉ U := fun h => hzx' (hzU h)
                  simp [hzx', hzU']
            rw [heq] at hmem
            exact hball_of_mem _ hmem _ (by simp)
          · -- `i ∉ U` (and `i ∈ x'`, hence `i ∉ V`): `z = x.erase i` compresses to `x'.erase i`!
            right
            have hiV : i ∉ V := Finset.disjoint_right.mp hVx' hix'
            refine ⟨Finset.subset_erase.mpr ⟨hUx', hiU⟩,
              Disjoint.mono_right (Finset.erase_subset i x') hVx', ?_, hyB⟩
            have hz_eq : (x'.erase i \ U) ∪ V = x.erase i := by
              ext z
              simp only [x, Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase]
              by_cases hzi : z = i
              · subst hzi; simp [hiV]
              · simp [hzi]
            rw [hz_eq]
            exact hball_of_mem x hxℱ (x.erase i) (by
              rw [symmDiff_card_le_one_iff]
              have hix : i ∈ x := Finset.mem_union_left V (Finset.mem_sdiff.mpr ⟨hix', hiU⟩)
              exact Or.inr (Or.inr ⟨i, hix, rfl⟩))

private theorem harper_setBall1_le : ∀ w n : ℕ, ∀ ℱ : Finset (Finset (Fin n)),
    (∑ A ∈ ℱ, hSetRank A) = w →
    (setBall1 ((harperVertexSeg n ℱ.card).image cubeSupp)).card ≤ (setBall1 ℱ).card := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro n ℱ hw
    let P : Finset (Finset (Fin n) × Finset (Fin n)) :=
      Finset.univ.filter fun p => Disjoint p.fst p.snd ∧ HSetLT p.fst p.snd ∧ cUV p.fst p.snd ℱ ≠ ℱ
    by_cases hP : P.Nonempty
    · obtain ⟨⟨U, V⟩, hUVP, hUVmin⟩ :=
        Finset.exists_min_image P (fun p => p.fst.card + p.snd.card) hP
      obtain ⟨hdisj, hUV, hne⟩ := (Finset.mem_filter.mp hUVP).right
      have hcomp : ∀ U' V' : Finset (Fin n), Disjoint U' V' → HSetLT U' V' →
          U'.card + V'.card < U.card + V.card →
          ∀ A ∈ ℱ, V' ⊆ A → Disjoint U' A → (A \ V') ∪ U' ∈ ℱ := by
        intro U' V' hdisj' hlt' hsum' A hA hV'A hU'A
        by_contra hnot
        have hne' : cUV U' V' ℱ ≠ ℱ := by
          intro heq
          have hmem : (A \ V') ∪ U' ∈ cUV U' V' ℱ := by
            rw [cUV, Finset.mem_image]
            exact ⟨A, hA, ite_eq_left ⟨hV'A, hU'A, hnot⟩⟩
          rw [heq] at hmem
          exact hnot hmem
        have hmemP : (U', V') ∈ P :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdisj', hlt', hne'⟩
        have hle := hUVmin (U', V') hmemP
        dsimp only at hle
        omega
      have hball_le : (setBall1 (cUV U V ℱ)).card ≤ (setBall1 ℱ).card := by
        calc (setBall1 (cUV U V ℱ)).card
            ≤ (cUV U V (setBall1 ℱ)).card :=
              Finset.card_le_card (setBall1_cUV_subset hdisj hUV ℱ hcomp)
          _ = (setBall1 ℱ).card := card_cUV hdisj (setBall1 ℱ)
      have hrk_lt : ∑ A ∈ cUV U V ℱ, hSetRank A < w := hw ▸ cUV_rank_sum_lt hdisj hUV ℱ hne
      have hih := ih _ hrk_lt n (cUV U V ℱ) rfl
      rw [card_cUV hdisj ℱ] at hih
      exact hih.trans hball_le
    · rw [Finset.not_nonempty_iff_eq_empty] at hP
      have hdown : ∀ A ∈ ℱ, ∀ B : Finset (Fin n), HSetLT B A → B ∈ ℱ := by
        intro A hA B hBA
        by_contra hBnot
        let U := B \ A
        let V := A \ B
        have hdisj : Disjoint U V := disjoint_sdiff_sdiff
        have hUV : HSetLT U V := by
          have hcard1 := Finset.card_sdiff_add_card_inter B A
          have hcard2 := Finset.card_sdiff_add_card_inter A B
          rw [Finset.inter_comm] at hcard2
          rcases hBA with hlt | ⟨heq, hcol⟩
          · exact Or.inl (by dsimp only [U, V]; omega)
          · right
            refine ⟨by dsimp only [U, V]; omega, ?_⟩
            have hsd : V ∆ U = A ∆ B := by
              ext x; simp only [U, V, Finset.mem_symmDiff, Finset.mem_sdiff]; tauto
            rw [Finset.Colex.toColex_lt_toColex_iff_max'_mem] at hcol ⊢
            obtain ⟨hneAB, hmaxB⟩ := hcol
            have hneVU : V ≠ U := fun h =>
              hneAB (Finset.symmDiff_eq_empty.mp (hsd.symm.trans (by rw [h, symmDiff_self]; rfl)))
            refine ⟨hneVU, ?_⟩
            have hmax_eq : (V ∆ U).max' (Finset.symmDiff_nonempty.mpr hneVU) =
                (A ∆ B).max' (Finset.symmDiff_nonempty.mpr hneAB) := by congr 1
            rw [hmax_eq]
            have hmsd := Finset.max'_mem (A ∆ B) (Finset.symmDiff_nonempty.mpr hneAB)
            rcases Finset.mem_symmDiff.mp hmsd with ⟨_, h2⟩ | ⟨h1, h2⟩
            · exact absurd hmaxB h2
            · exact Finset.mem_sdiff.mpr ⟨h1, h2⟩
        have hne : cUV U V ℱ ≠ ℱ := by
          intro heq
          have hmem : (A \ V) ∪ U ∈ cUV U V ℱ := by
            rw [cUV, Finset.mem_image]
            refine ⟨A, hA, ite_eq_left ⟨Finset.sdiff_subset, Finset.sdiff_disjoint, ?_⟩⟩
            have hB_eq : (A \ V) ∪ U = B := by
              ext x; simp only [U, V, Finset.mem_union, Finset.mem_sdiff]; tauto
            rwa [hB_eq]
          have hB_eq : (A \ V) ∪ U = B := by
            ext x; simp only [U, V, Finset.mem_union, Finset.mem_sdiff]; tauto
          rw [heq, hB_eq] at hmem
          exact hBnot hmem
        have hmemP : (U, V) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdisj, hUV, hne⟩
        rw [hP] at hmemP
        exact Finset.notMem_empty _ hmemP
      have hℱ_eq : ℱ = (harperVertexSeg n ℱ.card).image cubeSupp := by
        have hseg_down : ∀ A ∈ (harperVertexSeg n ℱ.card).image cubeSupp,
            ∀ B : Finset (Fin n), HSetLT B A → B ∈ (harperVertexSeg n ℱ.card).image cubeSupp := by
          intro A hA B hBA
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hA
          let y := (cubeEquivFinset n).symm B
          have hyB : cubeSupp y = B := (cubeEquivFinset n).apply_symm_apply B
          have hyx : HarperLT y x := by rw [harperLT_iff_hSetLT, hyB]; exact hBA
          refine Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            lt_of_le_of_lt ?_ (Finset.mem_filter.mp hx).right⟩, hyB⟩
          refine Finset.card_le_card fun z hz => ?_
          rw [Finset.mem_filter] at hz ⊢
          exact ⟨Finset.mem_univ _, harperLT_trans z y x hz.right hyx⟩
        have htot : ℱ ⊆ (harperVertexSeg n ℱ.card).image cubeSupp ∨
            (harperVertexSeg n ℱ.card).image cubeSupp ⊆ ℱ := by
          by_contra hnot
          rw [not_or, Finset.not_subset, Finset.not_subset] at hnot
          obtain ⟨⟨A, hA1, hA2⟩, ⟨B, hB1, hB2⟩⟩ := hnot
          have hneAB : A ≠ B := fun h => hA2 (h ▸ hB1)
          rcases hSetLT_total A B hneAB with hAB | hBA
          · exact hA2 (hseg_down B hB1 A hAB)
          · exact hB2 (hdown A hA1 B hBA)
        have hcard_seg : ((harperVertexSeg n ℱ.card).image cubeSupp).card = ℱ.card := by
          have hcard_img : ((harperVertexSeg n ℱ.card).image cubeSupp).card =
              (harperVertexSeg n ℱ.card).card :=
            Finset.card_image_of_injective _ (cubeEquivFinset n).injective
          rw [hcard_img, card_harperVertexSeg, min_eq_left]
          calc ℱ.card ≤ (Finset.univ : Finset (Finset (Fin n))).card := Finset.card_le_univ ℱ
            _ = 2 ^ n := by rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
        rcases htot with h1 | h2
        · exact Finset.eq_of_subset_of_card_le h1 (by omega)
        · exact (Finset.eq_of_subset_of_card_le h2 (by omega)).symm
      rw [← hℱ_eq]

/-- **Harper's discrete hypercube vertex isoperimetric theorem (radius `1`).** -/
theorem harper_cube_vertex_isoperimetry {n : ℕ} (S : Finset (Fin n → Bool)) :
    (cubeClosedBall 1 (harperVertexSeg n S.card)).card ≤ (cubeClosedBall 1 S).card := by
  have h1 := harper_setBall1_le (∑ A ∈ S.image cubeSupp, hSetRank A) n (S.image cubeSupp) rfl
  have hcard : (S.image cubeSupp).card = S.card :=
    Finset.card_image_of_injective S (cubeEquivFinset n).injective
  rw [hcard, card_setBall1_image, card_setBall1_image] at h1
  exact h1

private theorem cubeClosedBall_zero {n : ℕ} (S : Finset (Fin n → Bool)) :
    cubeClosedBall 0 S = S := by
  ext y
  simp only [cubeClosedBall, Finset.mem_filter, Finset.mem_univ, true_and, Nat.le_zero]
  constructor
  · rintro ⟨x, hxS, h0⟩
    have hxy : x = y := by
      funext i
      by_contra hne
      have hpos : 0 < cubeHammingDist x y :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩⟩
      omega
    exact hxy ▸ hxS
  · intro hyS
    exact ⟨y, hyS, by simp [cubeHammingDist]⟩

private theorem cubeHammingDist_triangle {n : ℕ} (x y z : Fin n → Bool) :
    cubeHammingDist x z ≤ cubeHammingDist x y + cubeHammingDist y z := by
  unfold cubeHammingDist
  calc (Finset.univ.filter fun i : Fin n => x i ≠ z i).card
      ≤ ((Finset.univ.filter fun i : Fin n => x i ≠ y i) ∪
          (Finset.univ.filter fun i : Fin n => y i ≠ z i)).card := by
        refine Finset.card_le_card fun i hi => ?_
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        have hxz := (Finset.mem_filter.mp hi).right
        by_cases hxy : x i = y i
        · exact Or.inr ⟨Finset.mem_univ _, hxy ▸ hxz⟩
        · exact Or.inl ⟨Finset.mem_univ _, hxy⟩
    _ ≤ (Finset.univ.filter fun i : Fin n => x i ≠ y i).card +
          (Finset.univ.filter fun i : Fin n => y i ≠ z i).card :=
        Finset.card_union_le _ _

private theorem cubeClosedBall_succ {n : ℕ} (d : ℕ) (S : Finset (Fin n → Bool)) :
    cubeClosedBall (d + 1) S = cubeClosedBall 1 (cubeClosedBall d S) := by
  ext y
  simp only [cubeClosedBall, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hxS, hle⟩
    rcases Nat.eq_zero_or_pos (cubeHammingDist x y) with h0 | hpos
    · exact ⟨y, ⟨x, hxS, by omega⟩, by simp [cubeHammingDist]⟩
    · obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
      have hne : x i ≠ y i := (Finset.mem_filter.mp hi).right
      let z := flipCubeBit y i
      have hxz : cubeHammingDist x z ≤ d := by
        have hsub : (Finset.univ.filter fun j : Fin n => x j ≠ z j) =
            (Finset.univ.filter fun j : Fin n => x j ≠ y j).erase i := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          by_cases hji : j = i
          · subst hji
            have hxeq : x j = z j := by
              simp only [z, flipCubeBit_self]
              cases hx : x j <;> cases hy : y j <;> simp_all
            simp [hxeq]
          · simp [z, flipCubeBit_of_ne y hji, hji]
        unfold cubeHammingDist at hle ⊢
        rw [hsub, Finset.card_erase_of_mem hi]
        omega
      have hzy : cubeHammingDist z y ≤ 1 := by
        have hsub : (Finset.univ.filter fun j : Fin n => z j ≠ y j) = {i} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          by_cases hji : j = i
          · subst hji; simp [z, flipCubeBit_self]
          · simp [z, flipCubeBit_of_ne y hji, hji]
        unfold cubeHammingDist
        rw [hsub]; simp
      exact ⟨z, ⟨x, hxS, hxz⟩, hzy⟩
  · rintro ⟨z, ⟨x, hxS, hxz⟩, hzy⟩
    exact ⟨x, hxS, (cubeHammingDist_triangle x z y).trans (by omega)⟩

private theorem cubeClosedBall_mono {n : ℕ} {d : ℕ} {S T : Finset (Fin n → Bool)} (h : S ⊆ T) :
    cubeClosedBall d S ⊆ cubeClosedBall d T := fun _ hy => by
  obtain ⟨x, hxS, hd⟩ := (Finset.mem_filter.mp hy).right
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, h hxS, hd⟩

private theorem harperVertexSeg_mono {n m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    harperVertexSeg n m₁ ⊆ harperVertexSeg n m₂ := fun _ hx =>
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hx).right h⟩

private theorem card_hammingBall (n r : ℕ) :
    (hammingBall n r).card = ∑ j ∈ Finset.range (min n r + 1), n.choose j := by
  have heq : hammingBall n r = Finset.univ.filter fun x : Fin n → Bool =>
      cubeWeight x < min n r + 1 := by
    ext x
    simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and]
    have hle : cubeWeight x ≤ n := cubeWeight_le x
    omega
  rw [heq, card_filter_cubeWeight_lt]

private theorem cubeClosedBall_hammingBall (n d r : ℕ) :
    cubeClosedBall d (hammingBall n r) = hammingBall n (r + d) := by
  ext y
  simp only [cubeClosedBall, hammingBall, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hwx, hdist⟩
    have htri : cubeWeight y ≤ cubeWeight x + cubeHammingDist x y := by
      have hsub : cubeSupp y ⊆ cubeSupp x ∪ (Finset.univ.filter fun i : Fin n => x i ≠ y i) := by
        intro i hi
        rw [Finset.mem_union, cubeSupp, Finset.mem_filter, Finset.mem_filter]
        have hyi : y i = true := (Finset.mem_filter.mp hi).right
        by_cases hxi : x i = true
        · exact Or.inl ⟨Finset.mem_univ _, hxi⟩
        · exact Or.inr ⟨Finset.mem_univ _, fun h => hxi (h.trans hyi)⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  · intro hwy
    rcases le_or_gt (cubeWeight y) r with hle | hgt
    · exact ⟨y, hle, by simp [cubeHammingDist]⟩
    · obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq (s := cubeSupp y) (n := r)
        (by change r ≤ cubeWeight y; omega)
      let x := (cubeEquivFinset n).symm A
      have hxA : cubeSupp x = A := (cubeEquivFinset n).apply_symm_apply A
      have hwx : cubeWeight x ≤ r := by change (cubeSupp x).card ≤ r; rw [hxA, hAcard]
      have hdist : cubeHammingDist x y ≤ d := by
        rw [cubeHammingDist_eq_card_symmDiff, hxA]
        have hsd : A ∆ cubeSupp y = cubeSupp y \ A := by
          ext i
          simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
          have : i ∈ A → i ∈ cubeSupp y := fun h => hAsub h
          tauto
        rw [hsd, Finset.card_sdiff_of_subset hAsub, hAcard]
        change cubeWeight y - r ≤ d
        omega
      exact ⟨x, hwx, hdist⟩

/-- **Radius-`d` Harper vertex isoperimetry and exact Hamming-ball attainment.** -/
theorem harper_cubeClosedBall_and_hammingBall (n d r : ℕ) :
    (∀ S : Finset (Fin n → Bool),
      (cubeClosedBall d (harperVertexSeg n S.card)).card ≤ (cubeClosedBall d S).card) ∧
      hammingBall n r = harperVertexSeg n (hammingBall n r).card ∧
      (cubeClosedBall 1 (hammingBall n r)).card =
        ∑ j ∈ Finset.range (min n (r + 1) + 1), n.choose j ∧
      (cubeClosedBall d (hammingBall n r)).card =
        ∑ j ∈ Finset.range (min n (r + d) + 1), n.choose j ∧
      ∀ S : Finset (Fin n → Bool),
        (∑ j ∈ Finset.range (min n r + 1), n.choose j) ≤ S.card →
          (∑ j ∈ Finset.range (min n (r + d) + 1), n.choose j) ≤ (cubeClosedBall d S).card := by
  have hrad : ∀ k : ℕ, ∀ S : Finset (Fin n → Bool),
      (cubeClosedBall k (harperVertexSeg n S.card)).card ≤ (cubeClosedBall k S).card ∧
      cubeClosedBall k (harperVertexSeg n S.card) =
        harperVertexSeg n (cubeClosedBall k (harperVertexSeg n S.card)).card := by
    intro k
    induction k with
    | zero =>
      intro S
      rw [cubeClosedBall_zero, cubeClosedBall_zero]
      have hSle : S.card ≤ 2 ^ n := by
        calc S.card ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_le_univ S
          _ = 2 ^ n := by
            rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      rw [card_harperVertexSeg, min_eq_left hSle]
      exact ⟨le_rfl, rfl⟩
    | succ k ih =>
      intro S
      obtain ⟨ih_le, ih_seg⟩ := ih S
      rw [cubeClosedBall_succ k (harperVertexSeg n S.card), cubeClosedBall_succ k S]
      have hseg_next := (harperVertexSeg_card_and_ball1_formula n).right.left
        (cubeClosedBall k (harperVertexSeg n S.card)).card
      refine ⟨?_, ?_⟩
      · calc (cubeClosedBall 1 (cubeClosedBall k (harperVertexSeg n S.card))).card
            = (cubeClosedBall 1 (harperVertexSeg n
                (cubeClosedBall k (harperVertexSeg n S.card)).card)).card := by rw [← ih_seg]
          _ ≤ (cubeClosedBall 1 (harperVertexSeg n (cubeClosedBall k S).card)).card :=
              Finset.card_le_card (cubeClosedBall_mono (harperVertexSeg_mono ih_le))
          _ ≤ (cubeClosedBall 1 (cubeClosedBall k S)).card := harper_cube_vertex_isoperimetry _
      · conv_lhs => rw [ih_seg]
        rw [hseg_next, ← ih_seg]
  have hham_seg : hammingBall n r = harperVertexSeg n (hammingBall n r).card := by
    have hdown : ∀ x ∈ hammingBall n r, ∀ y : Fin n → Bool, HarperLT y x → y ∈ hammingBall n r := by
      intro x hx y hyx
      have hwx : cubeWeight x ≤ r := (Finset.mem_filter.mp hx).right
      have hwy : cubeWeight y ≤ cubeWeight x := by rcases hyx with h | ⟨h, _⟩ <;> omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwy.trans hwx⟩
    have hseg_down : ∀ x ∈ harperVertexSeg n (hammingBall n r).card,
        ∀ y : Fin n → Bool, HarperLT y x → y ∈ harperVertexSeg n (hammingBall n r).card := by
      intro x hx y hyx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_le_of_lt ?_ (Finset.mem_filter.mp hx).right⟩
      refine Finset.card_le_card fun z hz => ?_
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨Finset.mem_univ _, harperLT_trans z y x hz.right hyx⟩
    have htot : hammingBall n r ⊆ harperVertexSeg n (hammingBall n r).card ∨
        harperVertexSeg n (hammingBall n r).card ⊆ hammingBall n r := by
      by_contra hnot
      rw [not_or, Finset.not_subset, Finset.not_subset] at hnot
      obtain ⟨⟨x, hx1, hx2⟩, ⟨y, hy1, hy2⟩⟩ := hnot
      have hne : x ≠ y := fun h => hx2 (h ▸ hy1)
      rcases harperLT_total x y hne with hxy | hyx
      · exact hx2 (hseg_down y hy1 x hxy)
      · exact hy2 (hdown x hx1 y hyx)
    have hcard_eq : (harperVertexSeg n (hammingBall n r).card).card = (hammingBall n r).card := by
      rw [card_harperVertexSeg, min_eq_left]
      calc (hammingBall n r).card ≤ (Finset.univ : Finset (Fin n → Bool)).card :=
            Finset.card_le_univ _
        _ = 2 ^ n := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rcases htot with h1 | h2
    · exact Finset.eq_of_subset_of_card_le h1 (by omega)
    · exact (Finset.eq_of_subset_of_card_le h2 (by omega)).symm
  refine ⟨fun S => (hrad d S).left, hham_seg, by rw [cubeClosedBall_hammingBall, card_hammingBall],
    by rw [cubeClosedBall_hammingBall, card_hammingBall], fun S hS => ?_⟩
  have hsub : hammingBall n r ⊆ harperVertexSeg n S.card := by
    rw [hham_seg]
    exact harperVertexSeg_mono (by rw [card_hammingBall]; exact hS)
  calc ∑ j ∈ Finset.range (min n (r + d) + 1), n.choose j
      = (cubeClosedBall d (hammingBall n r)).card := by
        rw [cubeClosedBall_hammingBall, card_hammingBall]
    _ ≤ (cubeClosedBall d (harperVertexSeg n S.card)).card :=
        Finset.card_le_card (cubeClosedBall_mono hsub)
    _ ≤ (cubeClosedBall d S).card := (hrad d S).left

end Cslib.Combinatorics.KruskalKatonaAndHarper
