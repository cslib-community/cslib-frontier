/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Additive.DiffRep
public import CslibFrontier.Foundations.Combinatorics.Design.BruckRyserChowlaAndDeBruijnErdos
public import CslibFrontier.Init
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs

import CslibFrontier.Foundations.Data.Fin.CardFilter
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.Tactic.TypeStar

/-!
# Singer Difference Sets, Hall–Bruck Multipliers, and Lovász–Frankl Subspace Bollobás

Strictly zero-`Real` and zero-`Complex` formalization of three classical results in algebraic
design theory and linear-algebraic extremal combinatorics:

1. **Abelian `(v, k, λ)`-difference sets, R. E. A. C. Paley (1933), and J. Singer (1938):**
   Exact equivalence with canonical `Cslib.Combinatorics.Design.IsSymmetricDesign`
   (`isAbelianDiffSet_iff_isSymmetricDesign`), parameter identity `k * (k - 1) = λ * (v - 1)`,
   truncation-safe complement `(v, v - k, v + λ - 2 * k)`, induced regular translation symmetric
   block design, Paley quadratic-residue cyclic difference sets in `ZMod p` for every prime
   `p ≡ 3 (mod 4)` (including `p = 3`, bridged directly to `paleyDesignInc` and derived from
   `isSymmetricDesign_paleyDesignInc` in `BruckRyserChowlaAndDeBruijnErdos`), and J. Singer's
   (1938) projective hyperplane cyclic difference sets in `ZMod (∑_{i ≤ d} q^i)` over every finite
   field `F` and every projective dimension `d ≥ 2`, specializing at `d = 2` to
   `(q^2 + q + 1, q + 1, 1)` cyclic projective planes.
2. **M. Hall Jr. (1947), M. Hall Jr. & H. J. Ryser (1951), and R. H. Bruck's (1955) abelian
   multiplier theorem:** Purely integral group-convolution proof on `G → ℤ` without characters or
   `Complex`, existence of a simultaneously multiplier-fixed translate when `Nat.Coprime k v`, and
   multiplier orbit exclusions of cyclic projective planes of orders `n = 6` (`ZMod 43`), `n = 10`
   (`ZMod 111`), `n = 12` (`ZMod 157`), and `n = 18` (`ZMod 343`) — the last three surviving the
   Bruck–Ryser–Chowla criterion in
   `CslibFrontier/Foundations/Combinatorics/Design/BruckRyserChowlaAndDeBruijnErdos.lean`.
3. **L. Lovász (1977) & P. Frankl's (1982) all-field exterior-algebra skew subspace Bollobás
   theorem:** Over every field `K` (including `ZMod 2` and arbitrary positive characteristic) and
   any finite linearly ordered index type `ι`, any family of finite-dimensional subspace pairs
   `(U_i, W_i)` of dimensions at most `a` and `b` with `U_i ⊓ W_i = ⊥` and `U_i ⊓ W_j ≠ ⊥` for all
   `i < j` satisfies `Fintype.card ι ≤ (a + b).choose a`. Proved by padding to exact dimensions
   `(a, b)`, passing to the fraction field of multivariate polynomials
   `FractionRing (MvPolynomial (Fin (a + b) × Fin N) K)` to project via a generic `(a + b) × N`
   matrix, and pairing `ExteriorAlgebra` / `exteriorPower` wedge products via the determinant
   alternating form. Paired with universal sharpness over every field and an existential genuinely
   non-coordinate strictly skew extremal family of length `6` in `Fin 4 → ZMod 2` (complementing
   the set-pair theorem `Fintype.card_le_choose_of_lt_not_disjoint` in
   `CslibFrontier/Foundations/Combinatorics/SetFamily/Bollobas.lean`).

## Main definitions

* `Cslib.Combinatorics.SingerAndSubspaceExtremal.IsAbelianDiffSet`: abelian
  `(v, k, λ)`-difference sets (defined via `Cslib.diffRep`).
* `Cslib.Combinatorics.SingerAndSubspaceExtremal.paleyQRSet`: computable set of nonzero quadratic
  residues in `ZMod p` (excluding `0` for every modulus `p`).
* `Cslib.Combinatorics.SingerAndSubspaceExtremal.projGeomSum`: projective point count
  `∑_{i ≤ m} q^i`.
* `Cslib.Combinatorics.SingerAndSubspaceExtremal.IsNumericalMultiplier`: numerical multiplier of a
  subset of an additive abelian group.

## Main results

* `isAbelianDiffSet_iff_isSymmetricDesign`, `IsAbelianDiffSet.params_compl_and_design`: exact
  equivalence with `Cslib.Combinatorics.Design.IsSymmetricDesign`, parameter law, complement,
  translate/automorphism invariance, and translation block design properties.
* `paleyDesignInc_eq_true_iff_mem_paleyQRSet`, `paley_qr_isAbelianDiffSet`: incidence bridge to
  `paleyDesignInc` and Paley quadratic-residue cyclic difference sets.
* `singer_exists_cyclic_diffSet`, `singer_exists_cyclic_projective_plane`: Singer's projective
  hyperplane cyclic difference sets and planar specialization.
* `hall_bruck_abelian_multiplier`, `exists_translate_fixed_by_all_multipliers`,
  `hall_planar_diffSet_fixed_by_prime_divisors`,
  `not_exists_cyclic_projective_plane_orders_6_10_12_18`: Hall–Ryser–Bruck first abelian multiplier
  theorem, simultaneously multiplier-fixed translate, and non-existence of cyclic projective planes
  of orders `6, 10, 12, 18`.
* `lovasz_skew_subspace_bollobas`, `lovasz_subspace_bollobas_sharp`,
  `f2NonCoord_extremal_strictSkew_and_not_coordinate`: all-field Lovász–Frankl skew subspace
  Bollobás theorem, universal sharpness, and non-coordinate strictly skew extremal `𝔽₂⁴` family.

## References

* R. E. A. C. Paley, *On orthogonal matrices*, J. Math. Phys. 12 (1933), 311–320 [Paley1933].
* J. Singer, *A theorem in finite projective geometry and some applications to number theory*,
  Trans. Amer. Math. Soc. 43 (1938), 377–385 [Singer1938].
* M. Hall Jr., *Cyclic projective planes*, Duke Math. J. 14 (1947), 1079–1090 [Hall1947].
* M. Hall Jr. and H. J. Ryser, *Cyclic incidence matrices*, Canad. J. Math. 3 (1951), 495–502
  [HallRyser1951].
* R. H. Bruck, *Difference sets in a finite group*, Trans. Amer. Math. Soc. 78 (1955), 464–481
  [Bruck1955].
* L. Lovász, *Flats in matroids and geometric graphs*, in *Combinatorial Surveys* (Proc. 6th
  British Combinatorial Conf.), Academic Press (1977), 45–86 [Lovasz1977].
* P. Frankl, *An extremal problem for two families of sets*, European J. Combin. 3 (1982),
  125–127 [Frankl1982].
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.SingerAndSubspaceExtremal

open scoped BigOperators

universe u v

/-! ### 1. Abelian `(v, k, λ)`-difference sets, Paley (1933), and J. Singer (1938) -/

/-- `D : Finset G` is an abelian `(v, k, λ)`-difference set in an additive abelian group `G`
if `D.card = k` and every nonzero `g : G` has exactly `lam` representations as `x - y` with
`x, y ∈ D`. -/
@[expose] def IsAbelianDiffSet {G : Type u} [AddCommGroup G] [DecidableEq G]
    (D : Finset G) (k lam : ℕ) : Prop :=
  D.card = k ∧ ∀ g : G, g ≠ 0 → Cslib.diffRep D g = lam

private theorem diffRep_eq_card_filter {G : Type u} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (D : Finset G) (g : G) :
    Cslib.diffRep D g = (Finset.univ.filter fun y : G => y ∈ D ∧ g + y ∈ D).card := by
  unfold Cslib.diffRep
  refine Finset.card_bij (fun p _ => p.snd) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
    refine ⟨hp.left.right, ?_⟩
    have hfst : g + p.snd = p.fst := by rw [← hp.right, sub_add_cancel]
    rw [hfst]
    exact hp.left.left
  · intro p₁ hp₁ p₂ hp₂ h
    simp only [Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
    ext
    · have h1 : p₁.fst = g + p₁.snd := eq_add_of_sub_eq hp₁.right
      have h2 : p₂.fst = g + p₂.snd := eq_add_of_sub_eq hp₂.right
      rw [h1, h2, h]
    · exact h
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨(g + y, y), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hy.right, hy.left⟩, add_sub_cancel_right g y⟩

private theorem sum_diffRep {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (D : Finset G) : ∑ g : G, Cslib.diffRep D g = D.card * D.card := by
  have h := Finset.card_eq_sum_card_fiberwise
    (s := D ×ˢ D) (t := (Finset.univ : Finset G)) (f := fun p : G × G => p.fst - p.snd)
    (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_product] at h
  exact h.symm

private theorem diffRep_image_equiv {G H : Type u} [AddCommGroup G] [DecidableEq G]
    [AddCommGroup H] [DecidableEq H] (D : Finset G) (e : G ≃ H) (g : H) (g' : G)
    (hsub : ∀ x y : G, e x - e y = g ↔ x - y = g') :
    Cslib.diffRep (D.image e) g = Cslib.diffRep D g' := by
  unfold Cslib.diffRep
  refine Finset.card_bij (fun p _ => (e.symm p.fst, e.symm p.snd)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hp ⊢
    rcases hp.left.left with ⟨x, hx, hxe⟩
    rcases hp.left.right with ⟨y, hy, hye⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [← hxe, e.symm_apply_apply]; exact hx
    · rw [← hye, e.symm_apply_apply]; exact hy
    · rw [← hxe, ← hye, e.symm_apply_apply, e.symm_apply_apply]
      exact (hsub x y).mp (by rw [hxe, hye]; exact hp.right)
  · intro p₁ _ p₂ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (e.symm.injective h.left) (e.symm.injective h.right)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    refine ⟨(e p.fst, e p.snd), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image]
    exact ⟨⟨⟨p.fst, hp.left.left, rfl⟩, ⟨p.snd, hp.left.right, rfl⟩⟩,
      (hsub p.fst p.snd).mpr hp.right⟩

private theorem diffRep_image_add {G : Type u} [AddCommGroup G] [DecidableEq G]
    (D : Finset G) (a g : G) :
    Cslib.diffRep (D.image fun x => a + x) g = Cslib.diffRep D g :=
  diffRep_image_equiv D (Equiv.addLeft a) g g fun x y => by
    change a + x - (a + y) = g ↔ x - y = g
    rw [add_sub_add_left_eq_sub]

private theorem diffRep_image_addEquiv {G H : Type u} [AddCommGroup G] [DecidableEq G]
    [AddCommGroup H] [DecidableEq H] (D : Finset G) (σ : G ≃+ H) (g : H) :
    Cslib.diffRep (D.image σ) g = Cslib.diffRep D (σ.symm g) :=
  diffRep_image_equiv D σ.toEquiv g (σ.symm g) fun x y => by
    change σ x - σ y = g ↔ x - y = σ.symm g
    rw [← map_sub, ← σ.eq_symm_apply]

private theorem card_inter_translate {G : Type u} [AddCommGroup G] [DecidableEq G]
    (D : Finset G) (a b : G) :
    ((D.image fun x => a + x) ∩ (D.image fun x => b + x)).card = Cslib.diffRep D (b - a) := by
  unfold Cslib.diffRep
  refine Finset.card_bij (fun z _ => (z - a, z - b)) ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_product] at hz ⊢
    rcases hz.left with ⟨x, hx, hax⟩
    rcases hz.right with ⟨y, hy, hby⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [← hax, add_sub_cancel_left]; exact hx
    · rw [← hby, add_sub_cancel_left]; exact hy
    · abel
  · intro z₁ _ z₂ _ h
    simp only [Prod.mk.injEq] at h
    exact sub_left_inj.mp h.left
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    refine ⟨a + p.fst, ?_, ?_⟩
    · simp only [Finset.mem_inter, Finset.mem_image]
      refine ⟨⟨p.fst, hp.left.left, rfl⟩, ⟨p.snd, hp.left.right, ?_⟩⟩
      have hsub : p.fst - p.snd = b - a := hp.right
      have h1 : a + p.fst = b + p.snd := by
        rw [← sub_eq_zero]
        calc (a + p.fst) - (b + p.snd) = (p.fst - p.snd) - (b - a) := by abel
          _ = 0 := sub_eq_zero.mpr hsub
      exact h1.symm
    · refine Prod.ext (add_sub_cancel_left a p.fst) ?_
      have hsub : p.fst - p.snd = b - a := hp.right
      calc a + p.fst - b = p.fst - (b - a) := by abel
        _ = p.fst - (p.fst - p.snd) := by rw [hsub]
        _ = p.snd := by abel

/-- Exact equivalence between abelian `(v, k, λ)`-difference sets and canonical symmetric
`(v, k, λ)` designs (`Cslib.Combinatorics.Design.IsSymmetricDesign`) under the translation
incidence `(x, a) ↦ decide (x - a ∈ D)`. -/
theorem isAbelianDiffSet_iff_isSymmetricDesign {G : Type u}
    [AddCommGroup G] [Fintype G] [DecidableEq G] (D : Finset G) (k lam : ℕ) :
    IsAbelianDiffSet D k lam ↔
      Cslib.Combinatorics.Design.IsSymmetricDesign (fun x a : G => decide (x - a ∈ D))
        (Fintype.card G) k lam := by
  have hmem_block : ∀ (a x : G), x - a ∈ D ↔ x ∈ D.image fun y => a + y := by
    intro a x
    simp only [Finset.mem_image]
    constructor
    · intro hx
      exact ⟨x - a, hx, add_sub_cancel a x⟩
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
  have hfilter_eq : ∀ a : G,
      (Finset.univ.filter fun x : G => decide (x - a ∈ D) = true) =
        D.image fun y => a + y := by
    intro a
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, hmem_block]
  have hinter_eq : ∀ a b : G,
      (Finset.univ.filter fun x : G => decide (x - a ∈ D) = true ∧ decide (x - b ∈ D) = true) =
        (D.image fun y => a + y) ∩ (D.image fun y => b + y) := by
    intro a b
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, Finset.mem_inter,
      hmem_block]
  constructor
  · intro hD
    refine
      { card_points := rfl
        card_blocks := rfl
        card_block := fun a => by
          rw [hfilter_eq, Finset.card_image_of_injective _ (add_right_injective a), hD.left]
        card_inter := fun a b hab => by
          rw [hinter_eq, card_inter_translate]
          exact hD.right (b - a) (sub_ne_zero.mpr hab.symm) }
  · intro hSD
    refine ⟨?_, ?_⟩
    · have h0 := hSD.card_block 0
      rw [hfilter_eq] at h0
      simpa using h0
    · intro g hg
      have h0g := hSD.card_inter 0 g hg.symm
      rw [hinter_eq, card_inter_translate, sub_zero] at h0g
      exact h0g

private theorem IsAbelianDiffSet.param_eq {G : Type u}
    [AddCommGroup G] [Fintype G] [DecidableEq G] {D : Finset G} {k lam : ℕ}
    (hD : IsAbelianDiffSet D k lam) :
    k * (k - 1) = lam * (Fintype.card G - 1) := by
  let v := Fintype.card G
  have hsum : ∑ g : G, Cslib.diffRep D g = k * k := by
    rw [sum_diffRep, hD.left]
  have hsplit : ∑ g : G, Cslib.diffRep D g =
      Cslib.diffRep D 0 + ∑ g ∈ Finset.univ.erase (0 : G), Cslib.diffRep D g := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ (0 : G))]
  have hrest : ∑ g ∈ Finset.univ.erase (0 : G), Cslib.diffRep D g = (v - 1) * lam := by
    calc ∑ g ∈ Finset.univ.erase (0 : G), Cslib.diffRep D g
        = ∑ _g ∈ Finset.univ.erase (0 : G), lam :=
          Finset.sum_congr rfl fun g hg => hD.right g (Finset.mem_erase.mp hg).left
      _ = (Finset.univ.erase (0 : G)).card * lam := by simp
      _ = (v - 1) * lam := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  rw [hsplit, Cslib.diffRep_zero, hD.left, hrest] at hsum
  rcases k with _ | k'
  · simp only [zero_mul, zero_add] at hsum ⊢
    rw [mul_comm]
    exact hsum.symm
  · have hk : (k' + 1) * (k' + 1) = (k' + 1) * k' + (k' + 1) := by ring
    have hsub : k' + 1 - 1 = k' := by omega
    rw [hsub]
    rw [mul_comm (v - 1) lam, hk] at hsum
    dsimp only [v] at hsum
    omega

private theorem IsAbelianDiffSet.compl_diffRep {G : Type u}
    [AddCommGroup G] [Fintype G] [DecidableEq G] {D : Finset G} {k lam : ℕ}
    (hD : IsAbelianDiffSet D k lam) {g : G} (hg : g ≠ 0) :
    2 * k ≤ Fintype.card G + lam ∧
      Cslib.diffRep (Finset.univ \ D) g = Fintype.card G + lam - 2 * k := by
  let v := Fintype.card G
  let B : Finset G := D.image fun x => x - g
  have hB_card : B.card = k := by
    rw [Finset.card_image_of_injective _ sub_left_injective, hD.left]
  have hB_mem : ∀ y : G, y ∈ B ↔ g + y ∈ D := fun y => by
    simp only [B, Finset.mem_image]
    constructor
    · rintro ⟨x, hx, hxy⟩
      have hx' : g + y = x := by rw [← hxy]; abel
      exact hx' ▸ hx
    · intro hgy
      exact ⟨g + y, hgy, by abel⟩
  have hinter : (D ∩ B).card = lam := by
    have hEq : D ∩ B = Finset.univ.filter fun y : G => y ∈ D ∧ g + y ∈ D := by
      ext y
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, hB_mem]
    rw [hEq, ← diffRep_eq_card_filter, hD.right g hg]
  have hunion : (D ∪ B).card + lam = 2 * k := by
    have h := Finset.card_union_add_card_inter D B
    rw [hD.left, hB_card, hinter] at h
    omega
  have hunion_le : (D ∪ B).card ≤ v := by simpa [v] using Finset.card_le_univ (D ∪ B)
  have hdiff : Cslib.diffRep (Finset.univ \ D) g = (Finset.univ \ (D ∪ B)).card := by
    rw [diffRep_eq_card_filter]
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_union,
      hB_mem, not_or]
  have hsdiff : (Finset.univ \ (D ∪ B)).card = v - (D ∪ B).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  exact ⟨by omega, by rw [hdiff, hsdiff]; omega⟩

private theorem card_filter_mem_translate_pair {G : Type u}
    [AddCommGroup G] [Fintype G] [DecidableEq G] (D : Finset G) (x y : G) :
    (Finset.univ.filter fun a : G =>
      x ∈ (D.image fun u => a + u) ∧ y ∈ (D.image fun u => a + u)).card =
      Cslib.diffRep D (x - y) := by
  unfold Cslib.diffRep
  refine Finset.card_bij (fun a _ => (x - a, y - a)) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_product] at ha ⊢
    rcases ha.left with ⟨u, hu, hau⟩
    rcases ha.right with ⟨w, hw, haw⟩
    refine ⟨⟨?_, ?_⟩, by abel⟩
    · rw [← hau, add_sub_cancel_left]; exact hu
    · rw [← haw, add_sub_cancel_left]; exact hw
  · intro a₁ _ a₂ _ h
    simp only [Prod.mk.injEq] at h
    exact sub_right_injective h.left
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    refine ⟨x - p.fst, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨⟨p.fst, hp.left.left, by abel⟩, ⟨p.snd, hp.left.right, ?_⟩⟩
      have hsub : p.fst - p.snd = x - y := hp.right
      calc x - p.fst + p.snd = x - (p.fst - p.snd) := by abel
        _ = x - (x - y) := by rw [hsub]
        _ = y := by abel
    · refine Prod.ext (sub_sub_cancel x p.fst) ?_
      have hsub : p.fst - p.snd = x - y := hp.right
      calc y - (x - p.fst) = p.fst - (x - y) := by abel
        _ = p.fst - (p.fst - p.snd) := by rw [hsub]
        _ = p.snd := by abel

/-- Exact parameter identity `k * (k - 1) = lam * (v - 1)`, truncation-safe complement law
`(v, v - k, v + lam - 2 * k)` (valid for ALL `G`, `D`, `k`, `lam`, including `|G| = 1`, `D = ∅`,
and `D = univ`), translate/automorphism invariance, induced regular translation block design, and
canonical `Cslib.Combinatorics.Design.IsSymmetricDesign`. -/
theorem IsAbelianDiffSet.params_compl_and_design {G : Type u}
    [AddCommGroup G] [Fintype G] [DecidableEq G] {D : Finset G} {k lam : ℕ}
    (hD : IsAbelianDiffSet D k lam) :
    let v := Fintype.card G
    let block := fun a : G => D.image fun x => a + x
    k * (k - 1) = lam * (v - 1) ∧
    (2 ≤ v → 2 * k ≤ v + lam) ∧
    IsAbelianDiffSet (Finset.univ \ D) (v - k) (v + lam - 2 * k) ∧
    (∀ a : G, IsAbelianDiffSet (block a) k lam) ∧
    (∀ σ : G ≃+ G, IsAbelianDiffSet (D.image σ) k lam) ∧
    (∀ a : G, (block a).card = k) ∧
    (∀ a b : G, a ≠ b → (block a ∩ block b).card = lam) ∧
    (∀ x y : G, x ≠ y → (Finset.univ.filter fun a : G => x ∈ block a ∧ y ∈ block a).card = lam) ∧
    (∀ g a x : G, x ∈ block a ↔ g + x ∈ block (g + a)) ∧
    Cslib.Combinatorics.Design.IsSymmetricDesign (fun x a : G => decide (x - a ∈ D)) v k lam := by
  intro v block
  have h2k_of_v : 2 ≤ v → 2 * k ≤ v + lam := fun hv => by
    obtain ⟨g, hg⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : G)), Finset.card_univ]; omega)
    exact (hD.compl_diffRep (Finset.mem_erase.mp hg).left).left
  have hcompl : IsAbelianDiffSet (Finset.univ \ D) (v - k) (v + lam - 2 * k) :=
    ⟨by rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hD.left],
      fun g hg => (hD.compl_diffRep hg).right⟩
  have hblock_card : ∀ a : G, (block a).card = k := fun a => by
    rw [Finset.card_image_of_injective _ (add_right_injective a), hD.left]
  have hblock_ds : ∀ a : G, IsAbelianDiffSet (block a) k lam := fun a =>
    ⟨hblock_card a, fun g hg => by rw [diffRep_image_add]; exact hD.right g hg⟩
  have haut_ds : ∀ σ : G ≃+ G, IsAbelianDiffSet (D.image σ) k lam := fun σ =>
    ⟨by rw [Finset.card_image_of_injective _ σ.injective, hD.left], fun g hg => by
      rw [diffRep_image_addEquiv]
      exact hD.right (σ.symm g) (fun h0 => hg (by simpa using congrArg σ h0))⟩
  have hinter_blocks : ∀ a b : G, a ≠ b → (block a ∩ block b).card = lam := fun a b hab => by
    rw [card_inter_translate]
    exact hD.right (b - a) (sub_ne_zero.mpr hab.symm)
  have hdual : ∀ x y : G, x ≠ y →
      (Finset.univ.filter fun a : G => x ∈ block a ∧ y ∈ block a).card = lam := fun x y hxy => by
    rw [card_filter_mem_translate_pair]
    exact hD.right (x - y) (sub_ne_zero.mpr hxy)
  have hequiv : ∀ g a x : G, x ∈ block a ↔ g + x ∈ block (g + a) := fun g a x => by
    simp only [block, Finset.mem_image]
    exact ⟨fun ⟨u, hu, hax⟩ => ⟨u, hu, by rw [add_assoc, hax]⟩,
      fun ⟨u, hu, hga⟩ => ⟨u, hu, add_left_cancel (by rw [← add_assoc, hga])⟩⟩
  exact ⟨hD.param_eq, h2k_of_v, hcompl, hblock_ds, haut_ds, hblock_card, hinter_blocks, hdual,
    hequiv, (isAbelianDiffSet_iff_isSymmetricDesign D k lam).mp hD⟩

/-- Computable set of nonzero quadratic residues in `ZMod p` (`0 ∉ paleyQRSet p` for all `p`). -/
@[expose] def paleyQRSet (p : ℕ) [NeZero p] : Finset (ZMod p) :=
  ((Finset.univ : Finset (ZMod p)).image fun x => x ^ 2).erase 0

/-- Exact incidence bridge between `Cslib.Combinatorics.Design.paleyDesignInc` and `paleyQRSet`
for every modulus `p` (`[NeZero p]`). -/
theorem paleyDesignInc_eq_true_iff_mem_paleyQRSet (p : ℕ) [NeZero p] (x b : ZMod p) :
    Cslib.Combinatorics.Design.paleyDesignInc p x b = true ↔ x - b ∈ paleyQRSet p := by
  simp only [Cslib.Combinatorics.Design.paleyDesignInc, paleyQRSet, decide_eq_true_eq,
    Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and, sub_ne_zero, sq]
  exact and_congr_right fun _ => exists_congr fun _ => eq_comm

/-- Paley's quadratic-residue difference-set theorem [Paley1933]: for every prime `p ≡ 3 (mod 4)`
(including `p = 3` yielding `(3, 1, 0)`, `p = 7` yielding Fano `(7, 3, 1)`, and `p = 11` yielding
`(11, 5, 2)`), `paleyQRSet p` is a cyclic `(p, (p - 1) / 2, (p - 3) / 4)` difference set in
`ZMod p`, derived directly from `isSymmetricDesign_paleyDesignInc`. -/
theorem paley_qr_isAbelianDiffSet (p : ℕ) (hp : p.Prime) (hmod : p % 4 = 3) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    IsAbelianDiffSet (paleyQRSet p) ((p - 1) / 2) ((p - 3) / 4) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have hSD := (Cslib.Combinatorics.Design.isSymmetricDesign_paleyDesignInc (p := p) hmod).left
  have hinc : Cslib.Combinatorics.Design.paleyDesignInc p =
      fun x a : ZMod p => decide (x - a ∈ paleyQRSet p) := by
    funext x a
    apply Bool.eq_iff_iff.mpr
    rw [paleyDesignInc_eq_true_iff_mem_paleyQRSet, decide_eq_true_eq]
  rw [hinc] at hSD
  exact (isAbelianDiffSet_iff_isSymmetricDesign (paleyQRSet p) ((p - 1) / 2) ((p - 3) / 4)).mpr
    ⟨rfl, rfl, hSD.card_block, hSD.card_inter⟩

/-- Projective-space point count `projGeomSum q m = ∑_{i = 0}^m q^i = |PG(m, 𝔽_q)|`. -/
@[expose] def projGeomSum (q m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (m + 1), q ^ i

/-- Positivity pinning `instNeZeroProjGeomSum`: `1 ≤ projGeomSum q m` for all `q, m : ℕ`. -/
theorem one_le_projGeomSum (q m : ℕ) : 1 ≤ projGeomSum q m := by
  unfold projGeomSum
  calc 1 = q ^ 0 := (pow_zero q).symm
    _ ≤ ∑ i ∈ Finset.range (m + 1), q ^ i :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos m))

/-- `projGeomSum q m` is always positive (hence `ZMod (projGeomSum q m)` is always finite). -/
instance instNeZeroProjGeomSum (q m : ℕ) : NeZero (projGeomSum q m) :=
  ⟨Nat.ne_of_gt (one_le_projGeomSum q m)⟩

private theorem mul_projGeomSum_eq_pow_sub_one {q : ℕ} (hq : 1 ≤ q) (m : ℕ) :
    (q - 1) * projGeomSum q m = q ^ (m + 1) - 1 := by
  have h := geom_sum_mul_add (q - 1) (m + 1)
  rw [Nat.sub_add_cancel hq, mul_comm] at h
  unfold projGeomSum
  omega

private theorem projGeomSum_eq_two (q : ℕ) : projGeomSum q 2 = q ^ 2 + q + 1 := by
  simp [projGeomSum, Finset.sum_range_succ]
  ring

private theorem projGeomSum_eq_one (q : ℕ) : projGeomSum q 1 = q + 1 := by
  simp [projGeomSum, Finset.sum_range_succ]
  ring

private theorem projGeomSum_eq_zero (q : ℕ) : projGeomSum q 0 = 1 := by
  simp [projGeomSum]

section SingerHelpers

private theorem card_units_filter_eq_sub_one {L : Type u} [Field L] [Fintype L] [DecidableEq L]
    (P : L → Prop) [DecidablePred P] (inst : Fintype {x : L // P x}) (h0 : P 0) :
    (Finset.univ.filter fun u : Lˣ => P (u : L)).card =
      @Fintype.card {x : L // P x} inst - 1 := by
  have h1 : ((Finset.univ.filter P).erase (0 : L)).card =
      (Finset.univ.filter fun u : Lˣ => P (u : L)).card := by
    refine Finset.card_bij (fun x hx => Units.mk0 x (Finset.mem_erase.mp hx).left) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Units.val_mk0]
      exact (Finset.mem_filter.mp (Finset.mem_erase.mp hx).right).right
    · intro x₁ _ x₂ _ h
      simpa using congrArg Units.val h
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact ⟨(u : L), Finset.mem_erase.mpr ⟨u.ne_zero,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩, by ext; rfl⟩
  have hinst : Subtype.fintype P = inst := Subsingleton.elim _ _
  rw [← h1, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩),
    ← hinst, Fintype.card_subtype]

private theorem singer_exists_pow_of_generator {L : Type u} [Field L] [Finite L]
    {g : Lˣ} (hg : ∀ u : Lˣ, u ∈ Subgroup.zpowers g) (u : Lˣ) :
    ∃ m : ℕ, m < orderOf g ∧ g ^ m = u := by
  let : Fintype L := Fintype.ofFinite L
  have hmem := hg u
  rw [Subgroup.mem_zpowers_iff] at hmem
  rcases hmem with ⟨z, rfl⟩
  let r : ℕ := (z % (orderOf g : ℤ)).toNat
  have hord_pos_int : (0 : ℤ) < (orderOf g : ℤ) := by exact_mod_cast orderOf_pos g
  have hr_nonneg : 0 ≤ z % (orderOf g : ℤ) := Int.emod_nonneg z hord_pos_int.ne'
  have hr_lt : r < orderOf g := by
    have := Int.emod_lt_of_pos z hord_pos_int
    omega
  refine ⟨r, hr_lt, ?_⟩
  rw [← zpow_natCast, Int.toNat_of_nonneg hr_nonneg, zpow_mod_orderOf]

private theorem singer_mem_frobenius_iff_pow {L : Type u} [Field L] [Finite L]
    {q v : ℕ} (hq2 : 2 ≤ q) (hv_pos : 0 < v) (E₀ : Subfield L)
    (hE₀_def : ∀ x : L, x ∈ E₀ ↔ x ^ q = x)
    {g : Lˣ} (hg : ∀ u : Lˣ, u ∈ Subgroup.zpowers g) (hord_g : orderOf g = v * (q - 1)) :
    (∀ u : Lˣ, (u : L) ∈ E₀ ↔ ∃ j : ℕ, u = (g ^ v) ^ j) ∧
      (∀ (inst : Fintype E₀), @Fintype.card E₀ inst = q) := by
  classical
  let : Fintype L := Fintype.ofFinite L
  have hq1 : 1 ≤ q := by omega
  have hmem_iff : ∀ u : Lˣ, (u : L) ∈ E₀ ↔ ∃ j : ℕ, u = (g ^ v) ^ j := fun u => by
    constructor
    · intro hu
      have hpow_q : (u : L) ^ q = (u : L) := (hE₀_def u).mp hu
      have hpow_pred : u ^ (q - 1) = 1 := Units.ext <| mul_right_cancel₀ u.ne_zero <| by
        simpa [← pow_succ, Nat.sub_add_cancel hq1, one_mul] using hpow_q
      rcases singer_exists_pow_of_generator hg u with ⟨m, _, rfl⟩
      rw [← pow_mul] at hpow_pred
      have hdvd : v * (q - 1) ∣ m * (q - 1) := hord_g ▸ orderOf_dvd_of_pow_eq_one hpow_pred
      rcases (Nat.mul_dvd_mul_iff_right (by omega : 0 < q - 1)).mp hdvd with ⟨j, rfl⟩
      exact ⟨j, by rw [pow_mul]⟩
    · rintro ⟨j, rfl⟩
      rw [hE₀_def]
      have hunit : ((g ^ v) ^ j) ^ (q - 1) = 1 := by
        rw [← pow_mul, ← pow_mul, show v * (j * (q - 1)) = (v * (q - 1)) * j by ring,
          pow_mul, ← hord_g, pow_orderOf_eq_one, one_pow]
      have hval : (((g ^ v) ^ j : Lˣ) : L) ^ (q - 1) = 1 := by simpa using congrArg Units.val hunit
      calc (((g ^ v) ^ j : Lˣ) : L) ^ q
          = (((g ^ v) ^ j : Lˣ) : L) ^ (q - 1) * (((g ^ v) ^ j : Lˣ) : L) := by
            rw [← pow_succ, Nat.sub_add_cancel hq1]
        _ = (((g ^ v) ^ j : Lˣ) : L) := by rw [hval, one_mul]
  refine ⟨hmem_iff, fun inst => ?_⟩
  have hE₀_units : (Finset.univ.filter fun u : Lˣ => (u : L) ∈ E₀).card = q - 1 := by
    symm
    rw [← Fintype.card_fin (q - 1), ← Finset.card_univ]
    refine Finset.card_bij (fun j _ => (g ^ v) ^ j.val)
      (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem_iff _).mpr ⟨j.val, rfl⟩⟩) ?_ ?_
    · intro j₁ _ j₂ _ heq
      rw [← pow_mul, ← pow_mul] at heq
      have hlt₁ : v * j₁.val < orderOf g := hord_g.symm ▸ Nat.mul_lt_mul_of_pos_left j₁.isLt hv_pos
      have hlt₂ : v * j₂.val < orderOf g := hord_g.symm ▸ Nat.mul_lt_mul_of_pos_left j₂.isLt hv_pos
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left hv_pos (pow_injOn_Iio_orderOf hlt₁ hlt₂ heq))
    · intro u hu
      rcases (hmem_iff u).mp (Finset.mem_filter.mp hu).right with ⟨j, rfl⟩
      refine ⟨⟨j % (q - 1), Nat.mod_lt j (by omega)⟩, Finset.mem_univ _, ?_⟩
      have hgv_pow : (g ^ v) ^ (q - 1) = 1 := by rw [← pow_mul, ← hord_g, pow_orderOf_eq_one]
      calc (g ^ v) ^ (j % (q - 1))
          = ((g ^ v) ^ (q - 1)) ^ (j / (q - 1)) * (g ^ v) ^ (j % (q - 1)) := by
            rw [hgv_pow, one_pow, one_mul]
        _ = (g ^ v) ^ ((q - 1) * (j / (q - 1)) + j % (q - 1)) := by rw [← pow_mul, ← pow_add]
        _ = (g ^ v) ^ j := by rw [Nat.div_add_mod]
  have h1 := card_units_filter_eq_sub_one (fun x => x ∈ E₀) inst E₀.zero_mem
  rw [hE₀_units] at h1
  have hpos : 0 < @Fintype.card E₀ inst := @Fintype.card_pos_iff E₀ inst |>.mpr ⟨0⟩
  omega

private theorem singer_proj_card {L : Type u} [Field L] [Finite L]
    {q v : ℕ} [NeZero v] (hq2 : 2 ≤ q) (hv_pos : 0 < v)
    (E₀ : Subfield L) [Fintype E₀] (hE₀_card : Fintype.card E₀ = q)
    {g : Lˣ} (hg : ∀ u : Lˣ, u ∈ Subgroup.zpowers g) (hord_g : orderOf g = v * (q - 1))
    (hmem_E₀_iff : ∀ u : Lˣ, (u : L) ∈ E₀ ↔ ∃ j : ℕ, u = (g ^ v) ^ j)
    (W : Submodule E₀ L) (hW_pos : 1 ≤ Module.finrank E₀ W) :
    letI := Classical.decPred (fun i : ZMod v => ((g ^ i.val : Lˣ) : L) ∈ W)
    (Finset.univ.filter fun i : ZMod v => ((g ^ i.val : Lˣ) : L) ∈ W).card =
      projGeomSum q (Module.finrank E₀ W - 1) := by
  classical
  let : Fintype L := Fintype.ofFinite L
  let : Fintype W := Fintype.ofFinite W
  let SW : Finset (ZMod v) := Finset.univ.filter fun i : ZMod v => ((g ^ i.val : Lˣ) : L) ∈ W
  have hmul_eq : SW.card * (q - 1) = (Finset.univ.filter fun u : Lˣ => (u : L) ∈ W).card := by
    have hprod : (SW ×ˢ (Finset.univ : Finset (Fin (q - 1)))).card = SW.card * (q - 1) := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    rw [← hprod]
    refine Finset.card_bij (fun p _ => g ^ (p.fst.val + v * p.snd.val)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, SW, Finset.mem_filter, Finset.mem_univ, true_and,
        and_true] at hp ⊢
      have hsplit : ((g ^ (p.fst.val + v * p.snd.val) : Lˣ) : L) =
          (((g ^ v) ^ p.snd.val : Lˣ) : L) * ((g ^ p.fst.val : Lˣ) : L) := by
        rw [pow_add, pow_mul, mul_comm]
        simp
      rw [hsplit]
      exact W.smul_mem ⟨_, (hmem_E₀_iff ((g ^ v) ^ p.snd.val)).mpr ⟨p.snd.val, rfl⟩⟩ hp
    · intro p₁ _ p₂ _ heq
      have hlt_prod : ∀ p : ZMod v × Fin (q - 1),
          p.fst.val + v * p.snd.val < orderOf g := fun p => by
        rw [hord_g]
        have hi : p.fst.val < v := p.fst.val_lt
        have hj : p.snd.val + 1 ≤ q - 1 := p.snd.isLt
        calc p.fst.val + v * p.snd.val < v + v * p.snd.val := by omega
          _ = v * (p.snd.val + 1) := by ring
          _ ≤ v * (q - 1) := Nat.mul_le_mul_left v hj
      have hm := pow_injOn_Iio_orderOf (hlt_prod p₁) (hlt_prod p₂) heq
      have hfst_val : p₁.fst.val = p₂.fst.val := by
        have h1 : (p₁.fst.val + v * p₁.snd.val) % v = p₁.fst.val := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p₁.fst.val_lt]
        have h2 : (p₂.fst.val + v * p₂.snd.val) % v = p₂.fst.val := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p₂.fst.val_lt]
        rw [← h1, ← h2, hm]
      exact Prod.ext (ZMod.val_injective v hfst_val)
        (Fin.ext (Nat.eq_of_mul_eq_mul_left hv_pos (by omega)))
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rcases singer_exists_pow_of_generator hg u with ⟨m, hm_lt, rfl⟩
      rw [hord_g] at hm_lt
      let i : ZMod v := (m % v : ℕ)
      have hi_val : i.val = m % v := by rw [ZMod.val_natCast, Nat.mod_mod]
      let j : Fin (q - 1) := ⟨m / v, by rw [Nat.div_lt_iff_lt_mul hv_pos, mul_comm]; exact hm_lt⟩
      have hm_eq : i.val + v * j.val = m := by rw [hi_val]; exact Nat.mod_add_div m v
      refine ⟨(i, j), ?_, by rw [hm_eq]⟩
      simp only [Finset.mem_product, SW, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      have hc_inv : ((((g ^ v) ^ j.val : Lˣ) : L))⁻¹ ∈ E₀ :=
        E₀.inv_mem ((hmem_E₀_iff ((g ^ v) ^ j.val)).mpr ⟨j.val, rfl⟩)
      have hstep : ((g ^ i.val : Lˣ) : L) =
          ((((g ^ v) ^ j.val : Lˣ) : L))⁻¹ * ((g ^ m : Lˣ) : L) := by
        have hmul : (((g ^ v) ^ j.val : Lˣ) : L) * ((g ^ i.val : Lˣ) : L) =
            ((g ^ m : Lˣ) : L) := by
          rw [← hm_eq, pow_add, pow_mul, mul_comm]
          simp
        rw [← hmul, ← mul_assoc, inv_mul_cancel₀ ((g ^ v) ^ j.val).ne_zero, one_mul]
      rw [hstep]
      exact W.smul_mem ⟨_, hc_inv⟩ hu
  have hW_units : (Finset.univ.filter fun u : Lˣ => (u : L) ∈ W).card = Fintype.card W - 1 :=
    card_units_filter_eq_sub_one (fun x => x ∈ W) inferInstance W.zero_mem
  have hW_card : Fintype.card W = q ^ Module.finrank E₀ W := by
    rw [Module.card_eq_pow_finrank (K := E₀) (V := W), hE₀_card]
  have hgeom : (q - 1) * projGeomSum q (Module.finrank E₀ W - 1) =
      q ^ Module.finrank E₀ W - 1 := by
    simpa [Nat.sub_add_cancel hW_pos] using
      mul_projGeomSum_eq_pow_sub_one (by omega) (Module.finrank E₀ W - 1)
  have heq : (q - 1) * SW.card = (q - 1) * projGeomSum q (Module.finrank E₀ W - 1) := by
    rw [mul_comm, hmul_eq, hW_units, hW_card, hgeom]
  convert Nat.eq_of_mul_eq_mul_left (by omega : 0 < q - 1) heq

private theorem singer_hyperplane_stab_le {L : Type u} [Field L] [Fintype L]
    {q d : ℕ} (hq2 : 2 ≤ q) (E₀ : Subfield L) [Fintype E₀] (hE₀_card : Fintype.card E₀ = q)
    (hL_card : Fintype.card L = q ^ (d + 1)) (H : Submodule E₀ L)
    (hH_finrank : Module.finrank E₀ H = d) {α : L} (hα_stab : ∀ x ∈ H, α * x ∈ H) :
    α ∈ E₀ := by
  classical
  let : Fintype H := Fintype.ofFinite H
  let S : Subfield L :=
    { carrier := {β : L | ∀ x ∈ H, β * x ∈ H}
      zero_mem' := fun x _ => by simp
      one_mem' := fun x hx => by simpa using hx
      add_mem' := fun h₁ h₂ x hx => by
        change (_ + _) * x ∈ H
        rw [add_mul]
        exact H.add_mem (h₁ x hx) (h₂ x hx)
      neg_mem' := fun hβ x hx => by
        change (-_) * x ∈ H
        rw [neg_mul]
        exact H.neg_mem (hβ x hx)
      mul_mem' := fun h₁ h₂ x hx => by
        change (_ * _) * x ∈ H
        rw [mul_assoc]
        exact h₁ _ (h₂ x hx)
      inv_mem' := fun {β} hβ => by
        by_cases hβ0 : β = 0
        · subst hβ0
          intro x _
          simp
        · let f : H → H := fun x => ⟨β * x.val, hβ x.val x.property⟩
          have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.mp
            fun _ _ hx => Subtype.ext (mul_left_cancel₀ hβ0 (congrArg Subtype.val hx))
          intro y hy
          rcases hf_surj ⟨y, hy⟩ with ⟨x, hx⟩
          have hinv : β⁻¹ * y = x.val := by
            have hfx : β * x.val = y := congrArg Subtype.val hx
            rw [← hfx, ← mul_assoc, inv_mul_cancel₀ hβ0, one_mul]
          exact hinv ▸ x.property }
  let : Fintype S := Fintype.ofFinite S
  have hE₀_le_S : ∀ c : E₀, (c : L) ∈ S := fun c x hx => H.smul_mem c hx
  let : Module E₀ S :=
    { smul := fun c β => ⟨(c : L) * β.val, S.mul_mem (hE₀_le_S c) β.property⟩
      one_smul := fun _ => Subtype.ext (one_mul _)
      mul_smul := fun _ _ _ => Subtype.ext (mul_assoc _ _ _)
      smul_zero := fun _ => Subtype.ext (mul_zero _)
      smul_add := fun _ _ _ => Subtype.ext (mul_add _ _ _)
      add_smul := fun _ _ _ => Subtype.ext (add_mul _ _ _)
      zero_smul := fun _ => Subtype.ext (zero_mul _) }
  let : Module S H :=
    { smul := fun β x => ⟨β.val * x.val, β.property x.val x.property⟩
      one_smul := fun _ => Subtype.ext (one_mul _)
      mul_smul := fun _ _ _ => Subtype.ext (mul_assoc _ _ _)
      smul_zero := fun _ => Subtype.ext (mul_zero _)
      smul_add := fun _ _ _ => Subtype.ext (mul_add _ _ _)
      add_smul := fun _ _ _ => Subtype.ext (add_mul _ _ _)
      zero_smul := fun _ => Subtype.ext (zero_mul _) }
  let r : ℕ := Module.finrank E₀ S
  have hS_card : Fintype.card S = q ^ r := by
    rw [Module.card_eq_pow_finrank (K := E₀) (V := S), hE₀_card]
  have hH_card_E₀ : Fintype.card H = q ^ d := by
    rw [Module.card_eq_pow_finrank (K := E₀) (V := H), hE₀_card, hH_finrank]
  have hd_eq : d = r * Module.finrank S H := Nat.pow_right_injective hq2
    (hH_card_E₀.symm.trans
      (by rw [Module.card_eq_pow_finrank (K := S) (V := H), hS_card, ← pow_mul]))
  have hd1_eq : d + 1 = r * Module.finrank S L := Nat.pow_right_injective hq2
    (hL_card.symm.trans (by rw [Module.card_eq_pow_finrank (K := S) (V := L), hS_card, ← pow_mul]))
  have hr1 : r = 1 :=
    Nat.dvd_one.mp ((Nat.dvd_add_right ⟨Module.finrank S H, hd_eq⟩).mp ⟨Module.finrank S L, hd1_eq⟩)
  have hS_eq_q : Fintype.card S = Fintype.card E₀ := by rw [hS_card, hr1, pow_one, hE₀_card]
  let emb : E₀ ↪ S := ⟨fun c => ⟨c.val, hE₀_le_S c⟩, fun _ _ h =>
    Subtype.ext (congrArg (fun x : S => x.val) h)⟩
  have hsurj : Function.Surjective emb :=
    (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hS_eq_q.symm)).mp emb.injective
  rcases hsurj ⟨α, hα_stab⟩ with ⟨c, hc⟩
  have hval : c.val = α := congrArg (fun x : S => x.val) hc
  exact hval ▸ c.property

private theorem singer_not_mem_base_of_zmod_ne_zero {L : Type u} [Field L]
    {q v : ℕ} [NeZero v] (hq2 : 2 ≤ q) (hv_pos : 0 < v) (E₀ : Subfield L)
    {g : Lˣ} (hord_g : orderOf g = v * (q - 1))
    (hmem_E₀_iff : ∀ u : Lˣ, (u : L) ∈ E₀ ↔ ∃ j : ℕ, u = (g ^ v) ^ j)
    {t : ZMod v} (ht : t ≠ 0) :
    ((g ^ t.val : Lˣ) : L) ∉ E₀ := by
  intro hα_in
  rcases (hmem_E₀_iff (g ^ t.val)).mp hα_in with ⟨j, hj⟩
  have hlt_t : t.val < orderOf g := by
    rw [hord_g]
    have h1 : t.val < v := t.val_lt
    have h2 : v ≤ v * (q - 1) := Nat.le_mul_of_pos_right v (by omega)
    omega
  have hgv_pow : (g ^ v) ^ (q - 1) = 1 := by rw [← pow_mul, ← hord_g, pow_orderOf_eq_one]
  have hj_mod : g ^ t.val = g ^ (v * (j % (q - 1))) := by
    rw [hj, pow_mul]
    calc (g ^ v) ^ j = (g ^ v) ^ ((q - 1) * (j / (q - 1)) + j % (q - 1)) := by rw [Nat.div_add_mod]
      _ = ((g ^ v) ^ (q - 1)) ^ (j / (q - 1)) * (g ^ v) ^ (j % (q - 1)) := by rw [pow_add, pow_mul]
      _ = (g ^ v) ^ (j % (q - 1)) := by rw [hgv_pow, one_pow, one_mul]
  have hlt_j : v * (j % (q - 1)) < orderOf g :=
    hord_g.symm ▸ Nat.mul_lt_mul_of_pos_left (Nat.mod_lt j (by omega)) hv_pos
  have htv := pow_injOn_Iio_orderOf hlt_t hlt_j hj_mod
  have ht0 : t.val = 0 := by
    have ht_lt : t.val < v := t.val_lt
    rcases eq_or_ne (j % (q - 1)) 0 with h0 | hpos
    · rw [h0, mul_zero] at htv
      exact htv
    · have : v ≤ v * (j % (q - 1)) := Nat.le_mul_of_pos_right v (Nat.pos_of_ne_zero hpos)
      omega
  exact ht ((ZMod.val_eq_zero t).mp ht0)

private theorem singer_translate_filter_eq {L : Type u} [Field L]
    {v : ℕ} [NeZero v] (E₀ : Subfield L) (H : Submodule E₀ L)
    {g : Lˣ} (hmem_E₀_iff : ∀ u : Lˣ, (u : L) ∈ E₀ ↔ ∃ j : ℕ, u = (g ^ v) ^ j)
    (t : ZMod v) :
    letI := Classical.decPred (fun i : ZMod v => ((g ^ i.val : Lˣ) : L) ∈ H)
    let D : Finset (ZMod v) := Finset.univ.filter fun i : ZMod v => ((g ^ i.val : Lˣ) : L) ∈ H
    let Ht : Submodule E₀ L :=
      LinearMap.ker (H.mkQ.comp (LinearMap.mulLeft E₀ ((g ^ t.val : Lˣ) : L)))
    letI := Classical.decPred (fun i : ZMod v => ((g ^ i.val : Lˣ) : L) ∈ H ⊓ Ht)
    (Finset.univ.filter fun i : ZMod v => i ∈ D ∧ t + i ∈ D) =
      (Finset.univ.filter fun i : ZMod v => ((g ^ i.val : Lˣ) : L) ∈ H ⊓ Ht) := by
  classical
  intro D Ht
  ext i
  have hHt_mem : ∀ x : L, x ∈ Ht ↔ ((g ^ t.val : Lˣ) : L) * x ∈ H := fun x => by
    simp only [Ht, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, D, Submodule.mem_inf, hHt_mem]
  refine and_congr_right fun _ => ?_
  have hpow_rel : ((g ^ (t.val + i.val) : Lˣ) : L) =
      (((g ^ v) ^ ((t.val + i.val) / v) : Lˣ) : L) * ((g ^ (t + i).val : Lˣ) : L) := by
    rw [ZMod.val_add]
    conv_lhs => rw [← Nat.div_add_mod (t.val + i.val) v, pow_add, pow_mul]
    simp
  have hαi : ((g ^ t.val : Lˣ) : L) * ((g ^ i.val : Lˣ) : L) =
      ((g ^ (t.val + i.val) : Lˣ) : L) := by
    simp [pow_add]
  have hc_mem : (((g ^ v) ^ ((t.val + i.val) / v) : Lˣ) : L) ∈ E₀ :=
    (hmem_E₀_iff _).mpr ⟨_, rfl⟩
  rw [hαi, hpow_rel]
  refine ⟨fun h => H.smul_mem ⟨_, hc_mem⟩ h, fun h => ?_⟩
  have h1 := H.smul_mem ⟨_, E₀.inv_mem hc_mem⟩ h
  have h2 : ((((g ^ v) ^ ((t.val + i.val) / v) : Lˣ) : L))⁻¹ *
      ((((g ^ v) ^ ((t.val + i.val) / v) : Lˣ) : L) * ((g ^ (t + i).val : Lˣ) : L)) =
      ((g ^ (t + i).val : Lˣ) : L) := by
    rw [← mul_assoc, inv_mul_cancel₀ ((g ^ v) ^ ((t.val + i.val) / v)).ne_zero, one_mul]
  exact h2 ▸ h1

private def frobeniusFixedSubfield (L : Type u) [Field L] {p : ℕ} [Fact p.Prime] [CharP L p]
    {q : ℕ} (e : ℕ+) (hq_eq : q = p ^ (e : ℕ)) (hq_pos : 0 < q) : Subfield L where
  carrier := {x : L | x ^ q = x}
  zero_mem' := zero_pow (by omega)
  one_mem' := one_pow q
  add_mem' := fun hx hy => by
    change (_ + _) ^ q = _ + _
    rw [hq_eq, add_pow_char_pow, ← hq_eq, hx, hy]
  neg_mem' := fun {x} hx => by
    change (-x) ^ q = -x
    have h0 : (x + (-x)) ^ q = 0 := by rw [add_neg_cancel, zero_pow (by omega)]
    rw [hq_eq, add_pow_char_pow, ← hq_eq, hx] at h0
    exact eq_neg_of_add_eq_zero_right h0
  mul_mem' := fun hx hy => by
    change (_ * _) ^ q = _ * _
    rw [mul_pow, hx, hy]
  inv_mem' := fun {x} hx => by
    change x⁻¹ ^ q = x⁻¹
    rw [inv_pow, hx]

end SingerHelpers

/-- Singer's projective cyclic difference-set theorem [Singer1938]: for every finite field `F` of
cardinality `q = Fintype.card F` and every projective dimension `d ≥ 2`, `ZMod (projGeomSum q d)`
contains a cyclic `(projGeomSum q d, projGeomSum q (d - 1), projGeomSum q (d - 2))`-difference
set. -/
theorem singer_exists_cyclic_diffSet (F : Type u) [Field F] [Fintype F]
    {d : ℕ} (hd : 2 ≤ d) :
    let q := Fintype.card F
    ∃ D : Finset (ZMod (projGeomSum q d)),
      IsAbelianDiffSet D (projGeomSum q (d - 1)) (projGeomSum q (d - 2)) := by
  classical
  intro q
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  let p := ringChar F
  have : CharP F p := ringChar.charP F
  obtain ⟨e, hp, hq_eq⟩ := FiniteField.card F p
  have : Fact p.Prime := ⟨hp⟩
  let n : ℕ := (e : ℕ) * (d + 1)
  have hn0 : n ≠ 0 := Nat.mul_ne_zero e.ne_zero (Nat.succ_ne_zero d)
  let L := GaloisField p n
  let : Fintype L := Fintype.ofFinite L
  have hL_card : Fintype.card L = q ^ (d + 1) := by
    dsimp only [q, n]
    rw [← Nat.card_eq_fintype_card, GaloisField.card p _ hn0, hq_eq, ← pow_mul]
  let v : ℕ := projGeomSum q d
  have hv_pos : 0 < v := one_le_projGeomSum q d
  have hv_mul : (q - 1) * v = q ^ (d + 1) - 1 := mul_projGeomSum_eq_pow_sub_one (by omega) d
  let E₀ : Subfield L := frobeniusFixedSubfield L e hq_eq (by omega)
  let : Fintype E₀ := Fintype.ofFinite E₀
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Lˣ)
  have hord_g : orderOf g = v * (q - 1) := by
    have hord_nat : orderOf g = Nat.card Lˣ := orderOf_eq_card_of_forall_mem_zpowers hg
    rw [hord_nat, Nat.card_eq_fintype_card, Fintype.card_units, hL_card, mul_comm, hv_mul]
  obtain ⟨hmem_E₀_iff, hE₀_card_all⟩ :=
    singer_mem_frobenius_iff_pow hq2 hv_pos E₀ (fun _ => Iff.rfl) hg hord_g
  have hE₀_card : Fintype.card E₀ = q := hE₀_card_all inferInstance
  have hL_finrank : Module.finrank E₀ L = d + 1 := by
    have hcard := Module.card_eq_pow_finrank (K := E₀) (V := L)
    rw [hL_card, hE₀_card] at hcard
    exact (Nat.pow_right_injective hq2 hcard).symm
  let b : Module.Basis (Fin (d + 1)) E₀ L := Module.finBasisOfFinrankEq E₀ L hL_finrank
  let φ : L →ₗ[E₀] E₀ := b.coord 0
  let H : Submodule E₀ L := LinearMap.ker φ
  have hH_finrank : Module.finrank E₀ H = d := by
    have hsurj : LinearMap.range φ = ⊤ := Submodule.eq_top_iff'.mpr fun c =>
      ⟨c • b 0, by simp [φ, map_smul, b.coord_apply]⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hsurj, finrank_top, Module.finrank_self, hL_finrank] at hrn
    change Module.finrank E₀ ↥(LinearMap.ker φ) = d
    omega
  let D : Finset (ZMod v) := Finset.univ.filter fun i : ZMod v => ((g ^ i.val : Lˣ) : L) ∈ H
  have hD_card : D.card = projGeomSum q (d - 1) := by
    simpa [D, hH_finrank] using
      singer_proj_card hq2 hv_pos E₀ hE₀_card hg hord_g hmem_E₀_iff H (by omega)
  refine ⟨D, hD_card, fun t ht => ?_⟩
  let α : L := ((g ^ t.val : Lˣ) : L)
  let Ht : Submodule E₀ L := LinearMap.ker (H.mkQ.comp (LinearMap.mulLeft E₀ α))
  have hHt_mem : ∀ x : L, x ∈ Ht ↔ α * x ∈ H := fun x => by
    simp only [Ht, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hHt_finrank : Module.finrank E₀ Ht = d := by
    have hφt : Ht = LinearMap.ker (φ.comp (LinearMap.mulLeft E₀ α)) := by
      ext x
      simp only [hHt_mem, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulLeft_apply, H]
    rw [hφt]
    have hsurj : LinearMap.range (φ.comp (LinearMap.mulLeft E₀ α)) = ⊤ :=
      Submodule.eq_top_iff'.mpr fun c => ⟨α⁻¹ * (c • b 0), by
        change φ (α * (α⁻¹ * (c • b 0))) = c
        rw [← mul_assoc, mul_inv_cancel₀ (g ^ t.val).ne_zero, one_mul]
        simp [φ, map_smul, b.coord_apply]⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker (φ.comp (LinearMap.mulLeft E₀ α))
    rw [hsurj, finrank_top, Module.finrank_self, hL_finrank] at hrn
    change Module.finrank E₀ ↥(LinearMap.ker (φ.comp (LinearMap.mulLeft E₀ α))) = d
    omega
  have hHt_ne_H : Ht ≠ H := fun heq_H =>
    singer_not_mem_base_of_zmod_ne_zero hq2 hv_pos E₀ hord_g hmem_E₀_iff ht
      (singer_hyperplane_stab_le hq2 E₀ hE₀_card hL_card H hH_finrank fun x hx =>
        (hHt_mem x).mp (heq_H.symm ▸ hx))
  have hsup_top : H ⊔ Ht = ⊤ := by
    have hlt : Module.finrank E₀ H < Module.finrank E₀ ↥(H ⊔ Ht) :=
      Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le_sup_left fun hEq =>
        hHt_ne_H (Submodule.eq_of_le_of_finrank_eq (hEq ▸ le_sup_right)
          (hHt_finrank.trans hH_finrank.symm)))
    have hle_top : Module.finrank E₀ ↥(H ⊔ Ht) ≤ d + 1 := hL_finrank ▸ Submodule.finrank_le _
    exact Submodule.eq_top_of_finrank_eq (by omega)
  have hinf_finrank : Module.finrank E₀ ↥(H ⊓ Ht) = d - 1 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq H Ht
    rw [hsup_top, finrank_top, hL_finrank, hH_finrank, hHt_finrank] at hsum
    omega
  rw [diffRep_eq_card_filter, singer_translate_filter_eq E₀ H hmem_E₀_iff t]
  have hres := singer_proj_card hq2 hv_pos E₀ hE₀_card hg hord_g hmem_E₀_iff (H ⊓ Ht) (by omega)
  rw [hinf_finrank, show d - 1 - 1 = d - 2 by omega] at hres
  exact hres

/-- Planar Singer corollary (`d = 2`): for every finite field `F` of cardinality `q`, there exists
a cyclic projective-plane `(q^2 + q + 1, q + 1, 1)`-difference set in `ZMod (q^2 + q + 1)`. -/
theorem singer_exists_cyclic_projective_plane (F : Type u) [Field F] [Fintype F] :
    let q := Fintype.card F
    ∃ D : Finset (ZMod (q ^ 2 + q + 1)), IsAbelianDiffSet D (q + 1) 1 := by
  intro q
  obtain ⟨D, hD⟩ := singer_exists_cyclic_diffSet F (d := 2) (le_refl 2)
  have h2 : projGeomSum q 2 = q ^ 2 + q + 1 := projGeomSum_eq_two q
  have h1 : projGeomSum q 1 = q + 1 := projGeomSum_eq_one q
  have h0 : projGeomSum q 0 = 1 := projGeomSum_eq_zero q
  have hd1 : 2 - 1 = 1 := rfl
  have hd2 : 2 - 2 = 0 := rfl
  rw [hd1, hd2, h1, h0] at hD
  let e : ZMod (projGeomSum q 2) ≃+ ZMod (q ^ 2 + q + 1) :=
    (ZMod.ringEquivCongr h2).toAddEquiv
  refine ⟨D.image e, ?_⟩
  refine ⟨by rw [Finset.card_image_of_injective _ e.injective, hD.left], fun g hg => ?_⟩
  rw [diffRep_image_addEquiv D e g]
  exact hD.right (e.symm g) (fun h0 => hg (by simpa using congrArg e h0))

/-! ### 2. Hall–Bruck (1947/1955) multiplier theorem & non-existence of orders 6, 10, 12, 18 -/

/-- An integer scalar `t : ℕ` is a numerical multiplier of `D ⊆ G` if `x ↦ t • x` maps `D` onto
some translate `a + D`. Note that `Nat.Coprime t (Fintype.card G)` is intentionally omitted from
this predicate: it is automatic for nontrivial difference sets (`2 ≤ k`) and benign for `k ≤ 1`,
while theorems such as `hall_bruck_abelian_multiplier` explicitly require `Nat.Coprime p |G|`. -/
@[expose] def IsNumericalMultiplier {G : Type u} [AddCommGroup G] [DecidableEq G]
    (D : Finset G) (t : ℕ) : Prop :=
  ∃ a : G, (D.image fun x => t • x) = D.image fun x => a + x

section GroupConv

private def gConv {G : Type u} [AddCommGroup G] [Fintype G] (f h : G → ℤ) : G → ℤ :=
  fun x => ∑ y : G, f y * h (x - y)

private def gRev {G : Type u} [AddCommGroup G] (f : G → ℤ) : G → ℤ :=
  fun x => f (-x)

private def gDelta {G : Type u} [DecidableEq G] (a : G) : G → ℤ :=
  fun x => if x = a then 1 else 0

private def gInd {G : Type u} [DecidableEq G] (A : Finset G) : G → ℤ :=
  fun x => if x ∈ A then 1 else 0

private def gConvPow {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f : G → ℤ) : ℕ → G → ℤ
  | 0 => gDelta 0
  | n + 1 => gConv (gConvPow f n) f

private theorem gConv_comm {G : Type u} [AddCommGroup G] [Fintype G] (f h : G → ℤ) :
    gConv f h = gConv h f := by
  funext x
  unfold gConv
  refine Fintype.sum_equiv (Equiv.subLeft x) _ _ fun y => ?_
  simp [mul_comm]

private theorem gConv_assoc {G : Type u} [AddCommGroup G] [Fintype G] (f h k : G → ℤ) :
    gConv (gConv f h) k = gConv f (gConv h k) := by
  funext x
  unfold gConv
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  refine Fintype.sum_equiv (Equiv.addLeft y).symm _ _ fun z => ?_
  have h1 : x - z = x - y - (z - y) := by abel
  have h2 : ((Equiv.addLeft y).symm z) = z - y := sub_eq_neg_add z y |>.symm
  rw [h2, h1, mul_assoc]

private theorem gConv_add_left {G : Type u} [AddCommGroup G] [Fintype G] (f₁ f₂ h : G → ℤ) :
    gConv (f₁ + f₂) h = gConv f₁ h + gConv f₂ h := by
  funext x
  simp [gConv, add_mul, Finset.sum_add_distrib]

private theorem gConv_add_right {G : Type u} [AddCommGroup G] [Fintype G] (f h₁ h₂ : G → ℤ) :
    gConv f (h₁ + h₂) = gConv f h₁ + gConv f h₂ := by
  rw [gConv_comm, gConv_add_left, gConv_comm h₁, gConv_comm h₂]

private theorem gConv_sub_left {G : Type u} [AddCommGroup G] [Fintype G] (f₁ f₂ h : G → ℤ) :
    gConv (f₁ - f₂) h = gConv f₁ h - gConv f₂ h := by
  funext x
  simp [gConv, sub_mul, Finset.sum_sub_distrib]

private theorem gConv_sub_right {G : Type u} [AddCommGroup G] [Fintype G] (f h₁ h₂ : G → ℤ) :
    gConv f (h₁ - h₂) = gConv f h₁ - gConv f h₂ := by
  rw [gConv_comm, gConv_sub_left, gConv_comm h₁, gConv_comm h₂]

private theorem gConv_smul_left {G : Type u} [AddCommGroup G] [Fintype G] (c : ℤ) (f h : G → ℤ) :
    gConv (fun x => c * f x) h = fun x => c * gConv f h x := by
  funext x
  simp [gConv, mul_assoc, Finset.mul_sum]

private theorem gConv_smul_right {G : Type u} [AddCommGroup G] [Fintype G] (c : ℤ) (f h : G → ℤ) :
    gConv f (fun x => c * h x) = fun x => c * gConv f h x := by
  rw [gConv_comm, gConv_smul_left, gConv_comm]

private theorem gConv_delta_left {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (a : G) (h : G → ℤ) : gConv (gDelta a) h = fun x => h (x - a) := by
  funext x
  simp [gConv, gDelta]

private theorem gConv_delta0_left {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (h : G → ℤ) : gConv (gDelta 0) h = h := by
  rw [gConv_delta_left]
  funext x
  simp

private theorem gConv_delta0_right {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f : G → ℤ) : gConv f (gDelta 0) = f := by
  rw [gConv_comm, gConv_delta0_left]

private theorem gConv_const_right {G : Type u} [AddCommGroup G] [Fintype G] (f : G → ℤ) (c : ℤ) :
    gConv f (fun _ => c) = fun _ => (∑ y : G, f y) * c := by
  funext x
  simp [gConv, Finset.sum_mul]

private theorem gRev_gConv {G : Type u} [AddCommGroup G] [Fintype G] (f h : G → ℤ) :
    gRev (gConv f h) = gConv (gRev f) (gRev h) := by
  funext x
  unfold gRev gConv
  refine Fintype.sum_equiv (Equiv.neg G) _ _ fun y => ?_
  have hsub : -x - y = -(x - -y) := by abel
  simp [hsub]

private theorem gRev_sub {G : Type u} [AddCommGroup G] (f h : G → ℤ) :
    gRev (f - h) = gRev f - gRev h := by
  funext x; rfl

private theorem gRev_const {G : Type u} [AddCommGroup G] (c : ℤ) :
    gRev (fun _ : G => c) = fun _ => c := rfl

private theorem gRev_gRev {G : Type u} [AddCommGroup G] (f : G → ℤ) :
    gRev (gRev f) = f := by
  funext x; simp [gRev]

private theorem gConvPow_delta {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (a : G) (n : ℕ) : gConvPow (gDelta a) n = gDelta (n • a) := by
  induction n with
  | zero => simp [gConvPow]
  | succ n ih =>
    rw [gConvPow, ih, gConv_comm, gConv_delta_left]
    funext x
    simp only [gDelta, succ_nsmul, sub_eq_iff_eq_add, add_comm]

private theorem gConvPow_add_binom {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f h : G → ℤ) (n : ℕ) (x : G) :
    gConvPow (f + h) n x =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℤ) * gConv (gConvPow f k) (gConvPow h (n - k)) x := by
  induction n generalizing x with
  | zero => simp [gConvPow, gConv_delta0_left]
  | succ n ih =>
    have hstep : gConvPow (f + h) (n + 1) =
        gConv (gConvPow (f + h) n) f + gConv (gConvPow (f + h) n) h := by
      rw [gConvPow, gConv_add_right]
    have hconv_ih : ∀ r : G → ℤ, gConv (gConvPow (f + h) n) r x =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℤ) * gConv (gConv (gConvPow f k) (gConvPow h (n - k))) r x := fun r => by
      conv_lhs => unfold gConv
      simp_rw [ih, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      change ∑ y : G, (n.choose k : ℤ) *
          gConv (gConvPow f k) (gConvPow h (n - k)) y * r (x - y) =
        (n.choose k : ℤ) * ∑ y : G,
          gConv (gConvPow f k) (gConvPow h (n - k)) y * r (x - y)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hfn : gConv (gConvPow (f + h) n) f x =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℤ) * gConv (gConvPow f (k + 1)) (gConvPow h (n - k)) x := by
      rw [hconv_ih f]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [gConv_assoc, gConv_comm (gConvPow h (n - k)) f, ← gConv_assoc, ← gConvPow]
    have hhn : gConv (gConvPow (f + h) n) h x =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℤ) * gConv (gConvPow f k) (gConvPow h (n + 1 - k)) x := by
      rw [hconv_ih h]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [gConv_assoc, show n + 1 - k = (n - k) + 1 by omega, ← gConvPow]
    have hsplit1 : ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℤ) * gConv (gConvPow f (k + 1)) (gConvPow h (n - k)) x =
        (∑ k ∈ Finset.range n,
          (n.choose k : ℤ) * gConv (gConvPow f (k + 1)) (gConvPow h (n - k)) x) +
        (1 : ℤ) * gConv (gConvPow f (n + 1)) (gConvPow h 0) x := by
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self]
      norm_num
    have hsplit2 : ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℤ) * gConv (gConvPow f k) (gConvPow h (n + 1 - k)) x =
        (∑ k ∈ Finset.range n,
          (n.choose (k + 1) : ℤ) * gConv (gConvPow f (k + 1)) (gConvPow h (n - k)) x) +
        (1 : ℤ) * gConv (gConvPow f 0) (gConvPow h (n + 1)) x := by
      rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.sub_zero]
      simp only [Nat.cast_one, add_comm, Nat.succ_sub_succ_eq_sub]
    have hmid : ∑ k ∈ Finset.range n,
        (((n + 1).choose (k + 1) : ℕ) : ℤ) *
          gConv (gConvPow f (k + 1)) (gConvPow h (n + 1 - (k + 1))) x =
        (∑ k ∈ Finset.range n,
          (n.choose k : ℤ) * gConv (gConvPow f (k + 1)) (gConvPow h (n - k)) x) +
        (∑ k ∈ Finset.range n,
          (n.choose (k + 1) : ℤ) * gConv (gConvPow f (k + 1)) (gConvPow h (n - k)) x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ, Nat.cast_add, add_mul]
    rw [congrFun hstep x, Pi.add_apply, hfn, hhn, hsplit1, hsplit2]
    conv_rhs =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ', Nat.choose_self, Nat.sub_self,
        Nat.choose_zero_right, Nat.sub_zero, hmid]
    simp only [Nat.cast_one]
    ring

private theorem gConvPow_add_mod_prime {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {p : ℕ} (hp : p.Prime) (f h : G → ℤ) :
    ∀ x : G, (p : ℤ) ∣ gConvPow (f + h) p x - (gConvPow f p x + gConvPow h p x) := by
  intro x
  rw [gConvPow_add_binom f h p x]
  have hp_pos : 0 < p := hp.pos
  have hsplit : ∑ k ∈ Finset.range (p + 1),
      (p.choose k : ℤ) * gConv (gConvPow f k) (gConvPow h (p - k)) x =
      gConvPow f p x + gConvPow h p x +
      ∑ k ∈ Finset.Ico 1 p,
        (p.choose k : ℤ) * gConv (gConvPow f k) (gConvPow h (p - k)) x := by
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, gConvPow, gConv_delta0_right]
    have hr : Finset.range p = insert 0 (Finset.Ico 1 p) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hr, Finset.sum_insert (by simp), Nat.choose_zero_right, Nat.sub_zero, gConvPow,
      gConv_delta0_left]
    simp only [Nat.cast_one, one_mul]
    ring
  rw [hsplit, add_sub_cancel_left]
  refine Finset.dvd_sum fun k hk => ?_
  have hk_mem := Finset.mem_Ico.mp hk
  exact dvd_mul_of_dvd_left
    (Int.natCast_dvd_natCast.mpr (hp.dvd_choose_self (by omega) hk_mem.right)) _

private theorem gConvPow_gInd_mod_prime {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {p : ℕ} (hp : p.Prime) (A : Finset G) (hinj : Set.InjOn (fun x : G => p • x) (A : Set G)) :
    ∀ x : G, (p : ℤ) ∣ gConvPow (gInd A) p x - gInd (A.image fun y => p • y) x := by
  induction A using Finset.induction_on with
  | empty =>
    intro x
    have h0 : gInd (∅ : Finset G) = 0 := funext fun _ => by simp [gInd]
    have hpow0 : gConvPow (0 : G → ℤ) p = 0 := by
      rcases Nat.exists_eq_succ_of_ne_zero hp.ne_zero with ⟨m, rfl⟩
      funext y
      simp [gConvPow, gConv]
    rw [h0, hpow0]
    simp [gInd]
  | insert a s has ih =>
    intro x
    have hfun : gInd (insert a s) = gDelta a + gInd s := by
      funext y
      by_cases hya : y = a
      · subst hya; simp [gInd, gDelta, has]
      · simp [gInd, gDelta, hya]
    have hstep1 := gConvPow_add_mod_prime hp (gDelta a) (gInd s) x
    rw [gConvPow_delta] at hstep1
    have hinj_s : Set.InjOn (fun y : G => p • y) (s : Set G) :=
      hinj.mono (Finset.coe_subset.mpr (Finset.subset_insert a s))
    have hstep2 := ih hinj_s x
    have hnotmem : p • a ∉ s.image (fun y => p • y) := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨b, hbs, hba⟩
      have heq := hinj (Finset.mem_insert_of_mem hbs) (Finset.mem_insert_self a s) hba
      exact has (heq ▸ hbs)
    have hsum_img : gInd ((insert a s).image fun y => p • y) x =
        gDelta (p • a) x + gInd (s.image fun y => p • y) x := by
      rw [Finset.image_insert]
      by_cases hxa : x = p • a
      · subst hxa; simp [gInd, gDelta, hnotmem]
      · simp [gInd, gDelta, hxa]
    rw [hfun, hsum_img]
    have hcomb : gConvPow (gDelta a + gInd s) p x -
        (gDelta (p • a) x + gInd (s.image fun y => p • y) x) =
        (gConvPow (gDelta a + gInd s) p x - (gDelta (p • a) x + gConvPow (gInd s) p x)) +
        (gConvPow (gInd s) p x - gInd (s.image fun y => p • y) x) := by ring
    rw [hcomb]
    exact dvd_add hstep1 hstep2

private theorem gConv_gInd_gRev {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A B : Finset G) (g : G) :
    gConv (gInd A) (gRev (gInd B)) g = ((A ∩ B.image fun x => g + x).card : ℤ) := by
  unfold gConv gRev gInd
  have h1 : ∀ y : G, (if y ∈ A then (1 : ℤ) else 0) * (if -(g - y) ∈ B then 1 else 0) =
      if y ∈ A ∩ B.image (fun x => g + x) then 1 else 0 := by
    intro y
    have hmem : -(g - y) ∈ B ↔ y ∈ B.image (fun x => g + x) := by
      simp only [Finset.mem_image]
      constructor
      · intro h
        exact ⟨-(g - y), h, by abel⟩
      · rintro ⟨x, hx, hgx⟩
        have hx' : -(g - y) = x := by rw [← hgx]; abel
        rw [hx']; exact hx
    by_cases hyA : y ∈ A <;> by_cases hyB : -(g - y) ∈ B
    · have hyI : y ∈ A ∩ B.image (fun x => g + x) :=
        Finset.mem_inter.mpr ⟨hyA, hmem.mp hyB⟩
      simp only [hyA, hyB, hyI, ↓reduceIte, mul_one]
    · have hyI : y ∉ A ∩ B.image (fun x => g + x) := fun h =>
        hyB (hmem.mpr (Finset.mem_inter.mp h).right)
      simp only [hyA, hyB, hyI, ↓reduceIte, mul_zero]
    · have hyI : y ∉ A ∩ B.image (fun x => g + x) := fun h =>
        hyA (Finset.mem_inter.mp h).left
      simp only [hyA, hyI, ↓reduceIte, zero_mul]
    · have hyI : y ∉ A ∩ B.image (fun x => g + x) := fun h =>
        hyA (Finset.mem_inter.mp h).left
      simp only [hyA, hyI, ↓reduceIte, zero_mul]
  simp_rw [h1]
  simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

private theorem gConv_gInd_gRev_self {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (D : Finset G) (g : G) :
    gConv (gInd D) (gRev (gInd D)) g = (Cslib.diffRep D g : ℤ) := by
  rw [gConv_gInd_gRev]
  congr 1
  have h0 : D = D.image (fun x => (0 : G) + x) := by simp
  have h := card_inter_translate D 0 g
  rw [← h0, sub_zero] at h
  exact h

private theorem nsmul_addEquiv_of_coprime {G : Type u} [AddCommGroup G] [Fintype G]
    {t : ℕ} (hcop : Nat.Coprime t (Fintype.card G)) :
    ∃ σ : G ≃+ G, ∀ x : G, σ x = t • x := by
  let v := Fintype.card G
  have hv_pos : 0 < v := Fintype.card_pos_iff.mpr ⟨0⟩
  have : NeZero v := ⟨Nat.ne_of_gt hv_pos⟩
  let u : ℕ := ((ZMod.unitOfCoprime t hcop)⁻¹ : (ZMod v)ˣ).val.val
  have htu : ((t * u : ℕ) : ZMod v) = 1 := by
    have hval : ((ZMod.unitOfCoprime t hcop * (ZMod.unitOfCoprime t hcop)⁻¹ : (ZMod v)ˣ) :
        ZMod v) = 1 := by
      rw [mul_inv_cancel, Units.val_one]
    rw [Units.val_mul, ZMod.coe_unitOfCoprime] at hval
    have hu_cast : (u : ZMod v) = (((ZMod.unitOfCoprime t hcop)⁻¹ : (ZMod v)ˣ) : ZMod v) :=
      ZMod.natCast_zmod_val _
    rw [Nat.cast_mul, hu_cast]
    exact hval
  have hmul_id : ∀ x : G, (t * u) • x = x := by
    intro x
    have hmod : (t * u) % v = 1 % v := by
      have h2 := congrArg ZMod.val htu
      rw [ZMod.val_natCast, show (1 : ZMod v) = ((1 : ℕ) : ZMod v) from Nat.cast_one.symm,
        ZMod.val_natCast] at h2
      exact h2
    have hdiv := Nat.div_add_mod (t * u) v
    have hcard0 : v • x = 0 := card_nsmul_eq_zero
    by_cases hv1 : v = 1
    · have : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hv1)
      exact Subsingleton.elim _ _
    · have h1mod : 1 % v = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1mod] at hmod
      calc (t * u) • x = (v * (t * u / v) + 1) • x := by rw [← hmod, hdiv]
        _ = (t * u / v) • (v • x) + 1 • x := by rw [add_smul, mul_comm v, mul_smul]
        _ = x := by rw [hcard0, smul_zero, zero_add, one_smul]
  refine ⟨
    { toFun := fun x => t • x
      invFun := fun x => u • x
      left_inv := fun x => by dsimp only; rw [← mul_smul, mul_comm, hmul_id]
      right_inv := fun x => by dsimp only; rw [← mul_smul, hmul_id]
      map_add' := fun x y => smul_add t x y }, fun _ => rfl⟩

private theorem gConv_gInd_gRev_of_diffSet {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {D : Finset G} {k lam : ℕ} (hD : IsAbelianDiffSet D k lam) (hlk : lam ≤ k) :
    gConv (gInd D) (gRev (gInd D)) = fun g => ((k - lam : ℕ) : ℤ) * gDelta 0 g + (lam : ℤ) := by
  funext g
  rw [gConv_gInd_gRev_self]
  by_cases hg : g = 0
  · subst hg
    rw [Cslib.diffRep_zero, hD.left]
    simp only [gDelta, ↓reduceIte, mul_one]
    omega
  · rw [hD.right g hg]
    simp [gDelta, hg]

private theorem hall_bruck_S_dvd_prime {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {D : Finset G} {k lam p : ℕ} (hD : IsAbelianDiffSet D k lam) (hp : p.Prime)
    (hdvd : p ∣ k - lam) (hlk : lam < k)
    (hinj : Set.InjOn (fun x : G => p • x) (D : Set G)) (g : G) :
    (p : ℤ) ∣ gConv (gInd (D.image fun x => p • x)) (gRev (gInd D)) g - (lam : ℤ) := by
  let f : G → ℤ := gInd D
  let fp : G → ℤ := gInd (D.image fun x => p • x)
  let n : ℕ := k - lam
  have hsum_f : ∑ y : G, f y = (k : ℤ) := by simp [f, gInd, hD.left]
  have hf_ds_eq : gConv f (gRev f) = fun x => (n : ℤ) * gDelta 0 x + (lam : ℤ) :=
    gConv_gInd_gRev_of_diffSet hD hlk.le
  have hconst_pow : ∀ m : ℕ, gConv (gConvPow f m) (fun _ => (lam : ℤ)) =
      fun _ => (lam : ℤ) * (k : ℤ) ^ m := fun m => by
    induction m with
    | zero => rw [gConvPow, gConv_delta0_left]; funext _; simp
    | succ m ih =>
      rw [gConvPow, gConv_assoc, gConv_comm f, ← gConv_assoc, ih, gConv_comm,
        gConv_const_right, hsum_f]
      funext _
      ring
  have hpow_conv_rev : gConv (gConvPow f p) (gRev f) g =
      (n : ℤ) * gConvPow f (p - 1) g + (lam : ℤ) * (k : ℤ) ^ (p - 1) := by
    have hEq : gConv (gConvPow f p) (gRev f) =
        (fun x => (n : ℤ) * gConvPow f (p - 1) x) + (fun _ => (lam : ℤ) * (k : ℤ) ^ (p - 1)) := by
      conv_lhs => rw [(Nat.sub_add_cancel hp.one_le).symm, gConvPow, gConv_assoc, hf_ds_eq]
      have hadd : (fun x : G => (n : ℤ) * gDelta 0 x + (lam : ℤ)) =
          (fun x => (n : ℤ) * gDelta 0 x) + (fun _ => (lam : ℤ)) := rfl
      rw [hadd, gConv_add_right, gConv_smul_right, gConv_delta0_right, hconst_pow]
    exact congrFun hEq g
  have hfermat : (p : ℤ) ∣ (lam : ℤ) * (k : ℤ) ^ (p - 1) - (lam : ℤ) := by
    have : Fact p.Prime := ⟨hp⟩
    have hcast : (((lam : ℤ) * (k : ℤ) ^ (p - 1) - (lam : ℤ) : ℤ) : ZMod p) = 0 := by
      have hk_eq_lam : (k : ZMod p) = (lam : ZMod p) := by
        have h1 : ((n : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hdvd
        rw [show k = n + lam by omega, Nat.cast_add, h1, zero_add]
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast, hk_eq_lam,
        ← pow_succ', Nat.sub_add_cancel hp.one_le, ZMod.pow_card, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hcast
  have hdiff1 : (p : ℤ) ∣ gConv (gConvPow f p) (gRev f) g - gConv fp (gRev f) g := by
    have hsub : gConv (gConvPow f p) (gRev f) g - gConv fp (gRev f) g =
        ∑ y : G, (gConvPow f p y - fp y) * gRev f (g - y) := by
      simp [gConv, sub_mul, Finset.sum_sub_distrib]
    rw [hsub]
    exact Finset.dvd_sum fun y _ => dvd_mul_of_dvd_left (gConvPow_gInd_mod_prime hp D hinj y) _
  have hdiff2 : (p : ℤ) ∣ gConv (gConvPow f p) (gRev f) g - (lam : ℤ) := by
    rw [hpow_conv_rev, show (n : ℤ) * gConvPow f (p - 1) g + (lam : ℤ) * (k : ℤ) ^ (p - 1) -
      (lam : ℤ) = (n : ℤ) * gConvPow f (p - 1) g + ((lam : ℤ) * (k : ℤ) ^ (p - 1) - (lam : ℤ))
      by ring]
    exact dvd_add (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hdvd) _) hfermat
  have hcomb : gConv fp (gRev f) g - (lam : ℤ) =
      (gConv (gConvPow f p) (gRev f) g - (lam : ℤ)) -
      (gConv (gConvPow f p) (gRev f) g - gConv fp (gRev f) g) := by ring
  rw [hcomb]
  exact dvd_sub hdiff2 hdiff1

private theorem hall_bruck_S_conv_rev {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {f fp : G → ℤ} {k lam n : ℕ}
    (hk_sq : (k : ℤ) ^ 2 - (lam : ℤ) * (Fintype.card G : ℤ) = (n : ℤ))
    (hsum_f : ∑ y : G, f y = (k : ℤ)) (hsum_fp : ∑ y : G, fp y = (k : ℤ))
    (hf_ds : gConv f (gRev f) = fun g => (n : ℤ) * gDelta 0 g + (lam : ℤ))
    (hfp_ds : gConv fp (gRev fp) = fun g => (n : ℤ) * gDelta 0 g + (lam : ℤ)) :
    let S : G → ℤ := fun g => gConv fp (gRev f) g - (lam : ℤ)
    gConv S (gRev S) = fun g => (n : ℤ) ^ 2 * gDelta 0 g := by
  intro S
  have hsum_f_rev : ∑ y : G, gRev f y = (k : ℤ) :=
    (Fintype.sum_equiv (Equiv.neg G) _ _ fun _ => rfl).trans hsum_f
  have hsum_fp_rev : ∑ y : G, gRev fp y = (k : ℤ) :=
    (Fintype.sum_equiv (Equiv.neg G) _ _ fun _ => rfl).trans hsum_fp
  have hS_eq : S = gConv fp (gRev f) - fun _ => (lam : ℤ) := rfl
  have hSrev_eq : gRev S = gConv (gRev fp) f - fun _ => (lam : ℤ) := by
    rw [hS_eq, gRev_sub, gRev_gConv, gRev_gRev, gRev_const]
  have h1 : gConv (gConv fp (gRev f)) (gConv (gRev fp) f) =
      fun g => (n : ℤ) ^ 2 * gDelta 0 g +
        (2 * (n : ℤ) * (lam : ℤ) + (lam : ℤ) ^ 2 * (Fintype.card G : ℤ)) := by
    have hrearr : gConv (gConv fp (gRev f)) (gConv (gRev fp) f) =
        gConv (gConv fp (gRev fp)) (gConv f (gRev f)) := by
      calc gConv (gConv fp (gRev f)) (gConv (gRev fp) f)
          = gConv fp (gConv (gRev f) (gConv (gRev fp) f)) := gConv_assoc _ _ _
        _ = gConv fp (gConv (gRev fp) (gConv (gRev f) f)) := by
            congr 1
            rw [← gConv_assoc, gConv_comm (gRev f) (gRev fp), gConv_assoc]
        _ = gConv (gConv fp (gRev fp)) (gConv f (gRev f)) := by
            rw [← gConv_assoc, gConv_comm (gRev f) f]
    rw [hrearr, hfp_ds, hf_ds]
    have hsplit : (fun g : G => (n : ℤ) * gDelta 0 g + (lam : ℤ)) =
        (fun g => (n : ℤ) * gDelta 0 g) + (fun _ => (lam : ℤ)) := rfl
    rw [hsplit, gConv_add_left, gConv_add_right, gConv_add_right, gConv_smul_left,
      gConv_smul_right, gConv_delta0_left, gConv_smul_left, gConv_delta0_left,
      gConv_comm (fun _ => (lam : ℤ)), gConv_smul_left, gConv_delta0_left, gConv_const_right]
    funext g
    simp only [Pi.add_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have h2 : gConv (gConv fp (gRev f)) (fun _ => (lam : ℤ)) = fun _ => (k : ℤ) ^ 2 * (lam : ℤ) := by
    rw [gConv_assoc, gConv_const_right, hsum_f_rev, gConv_const_right, hsum_fp]
    funext _; ring
  have h3 : gConv (fun _ => (lam : ℤ)) (gConv (gRev fp) f) = fun _ => (k : ℤ) ^ 2 * (lam : ℤ) := by
    rw [gConv_comm, gConv_assoc, gConv_const_right, hsum_f, gConv_const_right, hsum_fp_rev]
    funext _; ring
  have h4 : gConv (fun _ : G => (lam : ℤ)) (fun _ => (lam : ℤ)) =
      fun _ => (Fintype.card G : ℤ) * (lam : ℤ) ^ 2 := by
    rw [gConv_const_right]
    funext _
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hSrev_eq, hS_eq, gConv_sub_left, gConv_sub_right, gConv_sub_right, h1, h2, h3, h4]
  funext g
  simp only [Pi.sub_apply]
  nlinarith [hk_sq]

private theorem exists_eq_sum_of_sum_sq_eq_sq {G : Type u} [Fintype G]
    (S : G → ℤ) {n : ℤ} (hn_pos : 0 < n) (hS_nn : ∀ g : G, 0 ≤ S g)
    (hsum : ∑ g : G, S g = n) (hsq : ∑ g : G, S g ^ 2 = n ^ 2) :
    ∃ a : G, S a = n := by
  classical
  have hex_pos : ∃ a : G, 0 < S a := by
    by_contra hall
    push Not at hall
    have hzero : ∑ g : G, S g = 0 :=
      Finset.sum_eq_zero fun g _ => le_antisymm (hall g) (hS_nn g)
    linarith
  rcases hex_pos with ⟨a, ha_pos⟩
  have hcross_zero : ∑ g : G, ∑ h ∈ Finset.univ.erase g, S g * S h = 0 := by
    have hsq_exp : (∑ g : G, S g) ^ 2 =
        (∑ g : G, S g ^ 2) + ∑ g : G, ∑ h ∈ Finset.univ.erase g, S g * S h := by
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ g), sq]
    rw [hsum, hsq] at hsq_exp
    linarith
  have hother_zero : ∀ b : G, b ≠ a → S b = 0 := fun b hba => by
    have hsum_a : ∑ h ∈ Finset.univ.erase a, S a * S h = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun g _ =>
        Finset.sum_nonneg fun h _ => mul_nonneg (hS_nn g) (hS_nn h)).mp hcross_zero a
          (Finset.mem_univ a)
    have hmul0 : S a * S b = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun h _ => mul_nonneg (hS_nn a) (hS_nn h)).mp hsum_a b
        (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩)
    exact (mul_eq_zero.mp hmul0).resolve_left (ne_of_gt ha_pos)
  refine ⟨a, ?_⟩
  rwa [Finset.sum_eq_single a (fun b _ hba => hother_zero b hba)
    (fun h => absurd (Finset.mem_univ a) h)] at hsum

end GroupConv

private theorem isNumericalMultiplier_of_le {G : Type u} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {D : Finset G} {k lam t : ℕ} (hD : IsAbelianDiffSet D k lam)
    (hcop : Nat.Coprime t (Fintype.card G)) (hkle : k ≤ lam) :
    IsNumericalMultiplier D t := by
  obtain ⟨σ, hσ⟩ := nsmul_addEquiv_of_coprime (G := G) hcop
  refine ⟨0, ?_⟩
  by_cases hv1 : Fintype.card G ≤ 1
  · have : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp hv1
    exact Finset.image_congr fun x _ => Subsingleton.elim _ _
  · have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨g, hg⟩ := exists_ne (0 : G)
    have hlam_le_k : lam ≤ k := by
      rw [← hD.right g hg, ← hD.left]
      exact Cslib.diffRep_le_card D g
    have hparam := hD.param_eq
    rw [show lam = k by omega] at hparam
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp [Finset.card_eq_zero.mp hD.left]
    · have hk_eq_v : k = Fintype.card G := by
        have hsub : k - 1 = Fintype.card G - 1 := Nat.eq_of_mul_eq_mul_left hkpos hparam
        omega
      rw [Finset.eq_univ_of_card D (hD.left.trans hk_eq_v)]
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, zero_add, exists_eq, iff_true]
      exact ⟨σ.symm y, (hσ _).symm.trans (σ.apply_symm_apply y)⟩

/-- First abelian multiplier theorem [Hall1947], [HallRyser1951], [Bruck1955]: for every abelian
`(v, k, lam)`-difference set `D ⊆ G` of order `n = k - lam` and every prime `p` with `p ∣ n`,
`Nat.Coprime p v`, and `lam < p`, scalar multiplication by `p` is a numerical multiplier
of `D`. -/
theorem hall_bruck_abelian_multiplier {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {D : Finset G} {k lam p : ℕ} (hD : IsAbelianDiffSet D k lam)
    (hp : p.Prime) (hdvd : p ∣ k - lam) (hcop : Nat.Coprime p (Fintype.card G))
    (hlp : lam < p) :
    IsNumericalMultiplier D p := by
  by_cases hlk : lam < k
  · let v := Fintype.card G
    let n : ℕ := k - lam
    have hparam : k * (k - 1) = lam * (v - 1) := hD.param_eq
    have hk_sq : (k : ℤ) ^ 2 - (lam : ℤ) * (v : ℤ) = (n : ℤ) := by
      have hv_pos : 1 ≤ v := Fintype.card_pos_iff.mpr ⟨0⟩
      have h1 : k * (k - 1) + k = k * k := by
        rcases k with _ | k'
        · omega
        · simp only [Nat.add_sub_cancel]; ring
      have h2 : lam * (v - 1) + lam = lam * v := by
        rw [Nat.mul_sub_one]
        have : lam ≤ lam * v := Nat.le_mul_of_pos_right lam hv_pos
        omega
      have hz : (k : ℤ) * (k : ℤ) + (lam : ℤ) = (k : ℤ) + (lam : ℤ) * (v : ℤ) := by
        exact_mod_cast (by omega : k * k + lam = k + lam * v)
      have hn_z : (n : ℤ) = (k : ℤ) - (lam : ℤ) := by omega
      linarith
    obtain ⟨σ, hσ⟩ := nsmul_addEquiv_of_coprime (G := G) hcop
    let pD : Finset G := D.image fun x => p • x
    have hpD_ds : IsAbelianDiffSet pD k lam := by
      rw [show pD = D.image σ from Finset.image_congr fun x _ => (hσ x).symm]
      exact (hD.params_compl_and_design).right.right.right.right.left σ
    let f : G → ℤ := gInd D
    let fp : G → ℤ := gInd pD
    have hsum_f : ∑ y : G, f y = (k : ℤ) := by simp [f, gInd, hD.left]
    have hsum_fp : ∑ y : G, fp y = (k : ℤ) := by simp [fp, gInd, hpD_ds.left]
    let S : G → ℤ := fun g => gConv fp (gRev f) g - (lam : ℤ)
    have hS_nonneg : ∀ g : G, 0 ≤ S g := fun g => by
      have hnonneg : (0 : ℤ) ≤ gConv fp (gRev f) g := by
        rw [gConv_gInd_gRev]
        exact Nat.cast_nonneg _
      have hinj : Set.InjOn (fun x : G => p • x) (D : Set G) := fun x _ y _ h =>
        σ.injective (by simpa [hσ] using h)
      rcases hall_bruck_S_dvd_prime hD hp hdvd hlk hinj g with ⟨q, hq⟩
      have hq' : S g = (p : ℤ) * q := hq
      have hlt : -(p : ℤ) < S g := by dsimp only [S]; omega
      rw [hq'] at hlt ⊢
      exact mul_nonneg (Int.natCast_nonneg p) (by nlinarith [hp.pos])
    have hS_sum : ∑ g : G, S g = (n : ℤ) := by
      have hsum_f_rev : ∑ y : G, gRev f y = (k : ℤ) :=
        (Fintype.sum_equiv (Equiv.neg G) _ _ fun _ => rfl).trans hsum_f
      have h1 : ∑ g : G, gConv fp (gRev f) g = (k : ℤ) ^ 2 := by
        have h2 := congrFun (gConv_const_right (gConv fp (gRev f)) 1) 0
        rw [gConv_assoc, gConv_const_right, hsum_f_rev, gConv_const_right, hsum_fp] at h2
        simpa [sq] using h2.symm
      calc ∑ g : G, S g = (∑ g : G, gConv fp (gRev f) g) - ∑ _g : G, (lam : ℤ) := by
              simp [S, Finset.sum_sub_distrib]
        _ = (k : ℤ) ^ 2 - (v : ℤ) * (lam : ℤ) := by
              rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = (n : ℤ) := by linarith [hk_sq]
    have hS_sq_sum : ∑ g : G, S g ^ 2 = (n : ℤ) ^ 2 := by
      have h0 := congrFun (hall_bruck_S_conv_rev hk_sq hsum_f hsum_fp
        (gConv_gInd_gRev_of_diffSet hD hlk.le) (gConv_gInd_gRev_of_diffSet hpD_ds hlk.le)) 0
      simp only [gConv, gRev, zero_sub, neg_neg, gDelta, ↓reduceIte, mul_one] at h0
      change ∑ g : G, S g * S g = (n : ℤ) ^ 2 at h0
      simpa [sq] using h0
    obtain ⟨a, hSa⟩ := exists_eq_sum_of_sum_sq_eq_sq S (by omega : (0 : ℤ) < (n : ℤ))
      hS_nonneg hS_sum hS_sq_sum
    have hinter_card : (pD ∩ D.image fun x => a + x).card = k := by
      have h1 : gConv fp (gRev f) a = (k : ℤ) := by dsimp only [S] at hSa; omega
      rw [gConv_gInd_gRev] at h1
      exact_mod_cast h1
    have heq_inter : pD ∩ (D.image fun x => a + x) = pD :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hinter_card, hpD_ds.left])
    have hsub : pD ⊆ D.image fun x => a + x := heq_inter ▸ Finset.inter_subset_right
    have hcard_trans : (D.image fun x => a + x).card = k := by
      rw [Finset.card_image_of_injective _ (add_right_injective a), hD.left]
    exact ⟨a, Finset.eq_of_subset_of_card_le hsub (by rw [hcard_trans, hpD_ds.left])⟩
  · exact isNumericalMultiplier_of_le hD hcop (Nat.le_of_not_lt hlk)

/-- Universal zero-sum multiplier-fixed translate: whenever `Nat.Coprime k (Fintype.card G)`, every
abelian `(v, k, lam)`-difference set `D ⊆ G` admits a translate `D₀` simultaneously fixed
(`D₀.image (fun x => t • x) = D₀`) by EVERY numerical multiplier `t` of `D`. -/
theorem exists_translate_fixed_by_all_multipliers {G : Type u}
    [AddCommGroup G] [Fintype G] [DecidableEq G] {D : Finset G} {k lam : ℕ}
    (hD : IsAbelianDiffSet D k lam) (hkv : Nat.Coprime k (Fintype.card G)) :
    ∃ c : G,
      let D₀ := D.image fun x => c + x
      IsAbelianDiffSet D₀ k lam ∧
      ∀ t : ℕ, IsNumericalMultiplier D t → (D₀.image fun x => t • x) = D₀ := by
  obtain ⟨σ, hσ⟩ := nsmul_addEquiv_of_coprime (G := G) hkv
  let c : G := -(σ.symm (∑ x ∈ D, x))
  let D₀ : Finset G := D.image fun x => c + x
  have hD₀_ds : IsAbelianDiffSet D₀ k lam :=
    (hD.params_compl_and_design).right.right.right.left c
  have hD₀_sum : ∑ y ∈ D₀, y = 0 := by
    rw [Finset.sum_image (fun _ _ _ _ h => add_left_cancel h), Finset.sum_add_distrib,
      Finset.sum_const, hD.left]
    have hkc : k • c = -(∑ x ∈ D, x) := by
      dsimp only [c]
      rw [smul_neg, ← hσ, σ.apply_symm_apply]
    rw [hkc, neg_add_cancel]
  refine ⟨c, hD₀_ds, ?_⟩
  intro t ⟨a, ha⟩
  let b : G := t • c + a - c
  have hD₀_shift : (D₀.image fun x => t • x) = D₀.image fun x => b + x := by
    have h1 : (D₀.image fun x => t • x) = (D.image fun x => t • x).image (fun y => t • c + y) := by
      ext y
      simp only [D₀, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨t • x, ⟨x, hx, rfl⟩, (smul_add t c x).symm⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨c + x, ⟨x, hx, rfl⟩, smul_add t c x⟩
    have h2 : (D₀.image fun x => b + x) = (D.image fun x => a + x).image (fun y => t • c + y) := by
      ext y
      simp only [D₀, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨a + x, ⟨x, hx, rfl⟩, by dsimp only [b]; abel⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨c + x, ⟨x, hx, rfl⟩, by dsimp only [b]; abel⟩
    rw [h1, ha, ← h2]
  have hcard_eq : (D₀.image fun x => t • x).card = D₀.card := by
    rw [hD₀_shift, Finset.card_image_of_injective _ (add_right_injective b)]
  have hinj : Set.InjOn (fun x : G => t • x) (D₀ : Set G) :=
    Finset.card_image_iff.mp hcard_eq
  have hsum_lhs : ∑ y ∈ (D₀.image fun x => t • x), y = 0 := by
    rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h), ← Finset.smul_sum, hD₀_sum, smul_zero]
  have hsum_rhs : ∑ y ∈ (D₀.image fun x => b + x), y = k • b := by
    rw [Finset.sum_image (fun _ _ _ _ h => add_left_cancel h), Finset.sum_add_distrib,
      Finset.sum_const, hD₀_ds.left, hD₀_sum, add_zero]
  have hkb : k • b = 0 := by
    rw [← hsum_rhs, ← hD₀_shift, hsum_lhs]
  have hb0 : b = 0 := by
    have hσb : σ b = 0 := by rw [hσ, hkb]
    exact σ.injective (hσb.trans (map_zero σ).symm)
  rw [hD₀_shift, hb0]
  simp only [zero_add, Finset.image_id']
  rfl

/-- M. Hall Jr.'s (1947) planar multiplier theorem: for every abelian projective-plane
`(n^2 + n + 1, n + 1, 1)`-difference set, there exists a translate `D₀` simultaneously
fixed by `x ↦ p • x` for EVERY prime divisor `p` of `n`. -/
theorem hall_planar_diffSet_fixed_by_prime_divisors {G : Type u}
    [AddCommGroup G] [DecidableEq G] {D : Finset G} {n : ℕ}
    (hD : IsAbelianDiffSet D (n + 1) 1) :
    ∃ D₀ : Finset G, IsAbelianDiffSet D₀ (n + 1) 1 ∧
      ∀ p : ℕ, p.Prime → p ∣ n → (D₀.image fun x => p • x) = D₀ := by
  let allG : Finset G := insert 0 ((D ×ˢ D).image fun p => p.1 - p.2)
  have hcomplete : ∀ g : G, g ∈ allG := fun g => by
    by_cases hg : g = 0
    · exact hg ▸ Finset.mem_insert_self 0 _
    · have hpos : 0 < Cslib.diffRep D g := by rw [hD.right g hg]; omega
      obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
      exact Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩)
  let _ : Fintype G := ⟨allG, hcomplete⟩
  have hv : Fintype.card G = n ^ 2 + n + 1 := by
    have hparam := hD.param_eq
    have hv_pos : 1 ≤ Fintype.card G := Fintype.card_pos_iff.mpr ⟨0⟩
    have hmul : (n + 1) * n = n ^ 2 + n := by ring
    simp only [Nat.add_sub_cancel, one_mul] at hparam
    omega
  have hkv : Nat.Coprime (n + 1) (Fintype.card G) := by
    rw [hv]
    have hid : n ^ 2 + n + 1 = (n + 1) * n + 1 := by ring
    rw [hid, Nat.coprime_mul_left_add_right]
    exact Nat.coprime_one_right _
  obtain ⟨c, hD₀_ds, hfix⟩ := exists_translate_fixed_by_all_multipliers hD hkv
  refine ⟨D.image fun x => c + x, hD₀_ds, ?_⟩
  intro p hp hpn
  have hcop_p : Nat.Coprime p (Fintype.card G) := by
    rw [hv]
    rcases hpn with ⟨q, rfl⟩
    have hid : (p * q) ^ 2 + p * q + 1 = p * (p * q ^ 2 + q) + 1 := by ring
    rw [hid, Nat.coprime_mul_left_add_right]
    exact Nat.coprime_one_right _
  have hmult : IsNumericalMultiplier D p :=
    hall_bruck_abelian_multiplier hD hp (by simpa using hpn) hcop_p hp.one_lt
  exact hfix p hmult

private theorem card_zmod_filter_dvd {v q m : ℕ} [NeZero v] (hq_mul : q * m = v) (hq_pos : 0 < q) :
    (Finset.univ.filter fun x : ZMod v => q ∣ x.val).card = m := by
  symm
  rw [← Fintype.card_fin m, ← Finset.card_univ]
  refine Finset.card_bij (fun r _ => ((q * r.val : ℕ) : ZMod v)) ?_ ?_ ?_
  · intro r _
    have hlt : q * r.val < v := hq_mul ▸ Nat.mul_lt_mul_of_pos_left r.isLt hq_pos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    exact dvd_mul_right q r.val
  · intro r₁ _ r₂ _ heq
    have hlt₁ : q * r₁.val < v := hq_mul ▸ Nat.mul_lt_mul_of_pos_left r₁.isLt hq_pos
    have hlt₂ : q * r₂.val < v := hq_mul ▸ Nat.mul_lt_mul_of_pos_left r₂.isLt hq_pos
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hval
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hq_pos hval)
  · intro x hx
    rcases (Finset.mem_filter.mp hx).right with ⟨r, hr⟩
    have hr_lt : r < m := Nat.lt_of_mul_lt_mul_left (by rw [← hr, hq_mul]; exact x.val_lt)
    exact ⟨⟨r, hr_lt⟩, Finset.mem_univ _, by rw [← hr, ZMod.natCast_zmod_val]⟩

private theorem dvd_val_of_pow_two_orbit_subset {v m n : ℕ} [NeZero v]
    (hv_odd : Nat.Coprime 2 v) (hq_mul : (v / m) * m = v)
    (hgcd : ∀ d ∈ Finset.Icc 1 (n + 1), Nat.gcd (2 ^ d - 1) v ∣ m)
    {D₀ : Finset (ZMod v)} (hcard : D₀.card = n + 1)
    (hpow_mem : ∀ x ∈ D₀, ∀ i : ℕ, (2 : ZMod v) ^ i * x ∈ D₀)
    {x : ZMod v} (hx : x ∈ D₀) :
    v / m ∣ x.val := by
  have hv_pos : 0 < v := Nat.pos_of_ne_zero (NeZero.ne v)
  let f : Fin (n + 2) → D₀ := fun i => ⟨(2 : ZMod v) ^ i.val * x, hpow_mem x hx i.val⟩
  have hlt_card : Fintype.card D₀ < Fintype.card (Fin (n + 2)) := by
    rw [Fintype.card_coe, hcard, Fintype.card_fin]
    omega
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt_card
  have hval_eq : (2 : ZMod v) ^ i.val * x = (2 : ZMod v) ^ j.val * x := congrArg Subtype.val hfeq
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hij.symm hfeq.symm hval_eq.symm
      (by have : i.val ≠ j.val := fun h => hij (Fin.ext h); omega)
  let d : ℕ := j.val - i.val
  have hd_mem : d ∈ Finset.Icc 1 (n + 1) := by
    have := i.isLt
    have := j.isLt
    simp only [Finset.mem_Icc]
    omega
  have h2u : IsUnit ((2 : ZMod v) ^ i.val) :=
    ((ZMod.isUnit_iff_coprime 2 v).mpr hv_odd).pow i.val
  have hzero : ((2 : ZMod v) ^ d - 1) * x = 0 := h2u.mul_right_eq_zero.mp <| by
    calc (2 : ZMod v) ^ i.val * (((2 : ZMod v) ^ d - 1) * x)
        = (2 : ZMod v) ^ (i.val + d) * x - (2 : ZMod v) ^ i.val * x := by rw [pow_add]; ring
      _ = (2 : ZMod v) ^ j.val * x - (2 : ZMod v) ^ i.val * x := by
          rw [Nat.add_sub_cancel' (le_of_lt hlt)]
      _ = 0 := sub_eq_zero.mpr hval_eq.symm
  have hv_dvd : v ∣ (2 ^ d - 1) * x.val := (ZMod.natCast_eq_zero_iff _ v).mp <| by
    rw [Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow d 2 (by decide)), Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one, ZMod.natCast_zmod_val]
    exact hzero
  let g := Nat.gcd (2 ^ d - 1) v
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hv_pos
  have hvg_dvd : v / g ∣ ((2 ^ d - 1) / g) * x.val := (Nat.mul_dvd_mul_iff_left hg_pos).mp <| by
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _), ← mul_assoc,
      Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  have hvg_x : v / g ∣ x.val :=
    ((Nat.coprime_comm.mp (Nat.coprime_div_gcd_div_gcd hg_pos))).dvd_of_dvd_mul_left hvg_dvd
  rcases hgcd d hd_mem with ⟨r, hr⟩
  have hq_dvd_vg : v / m ∣ v / g := ⟨r, Nat.eq_of_mul_eq_mul_left hg_pos <| by
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
    calc v = (v / m) * (g * r) := hr ▸ hq_mul.symm
      _ = g * (v / m * r) := by ring⟩
  exact hq_dvd_vg.trans hvg_x

private theorem not_exists_planar_zmod_of_gcd_bound {n v m : ℕ} [NeZero v]
    (hv : v = n ^ 2 + n + 1) (h2n : 2 ∣ n)
    (hm_dvd : m ∣ v) (hm_lt : m < n + 1)
    (hgcd : ∀ d ∈ Finset.Icc 1 (n + 1), Nat.gcd (2 ^ d - 1) v ∣ m) :
    ¬ ∃ D : Finset (ZMod v), IsAbelianDiffSet D (n + 1) 1 := by
  have hv_pos : 0 < v := Nat.pos_of_ne_zero (NeZero.ne v)
  rintro ⟨D, hD⟩
  obtain ⟨D₀, hD₀_ds, hfix⟩ := hall_planar_diffSet_fixed_by_prime_divisors hD
  have hfix2 : D₀.image (fun x : ZMod v => (2 : ℕ) • x) = D₀ := hfix 2 Nat.prime_two h2n
  have hpow_mem : ∀ x ∈ D₀, ∀ i : ℕ, (2 : ZMod v) ^ i * x ∈ D₀ := fun x hx i => by
    induction i with
    | zero => simpa using hx
    | succ i ih =>
      have hmem : (2 : ℕ) • ((2 : ZMod v) ^ i * x) ∈ D₀ :=
        hfix2 ▸ Finset.mem_image_of_mem _ ih
      rwa [nsmul_eq_mul, Nat.cast_ofNat, ← mul_assoc, ← pow_succ'] at hmem
  have hv_odd : Nat.Coprime 2 v := by
    rcases h2n with ⟨q, rfl⟩
    rw [show v = 2 * (2 * q ^ 2 + q) + 1 by rw [hv]; ring, Nat.coprime_mul_left_add_right]
    exact Nat.coprime_one_right _
  have hq_mul : (v / m) * m = v := Nat.div_mul_cancel hm_dvd
  have hq_pos : 0 < v / m := by
    by_contra h0
    rw [Nat.eq_zero_of_not_pos h0, zero_mul] at hq_mul
    omega
  have hD₀_sub : D₀ ⊆ Finset.univ.filter fun x : ZMod v => v / m ∣ x.val := fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      dvd_val_of_pow_two_orbit_subset hv_odd hq_mul hgcd hD₀_ds.left hpow_mem hx⟩
  have hle : n + 1 ≤ m := by
    calc n + 1 = D₀.card := hD₀_ds.left.symm
      _ ≤ (Finset.univ.filter fun x : ZMod v => v / m ∣ x.val).card := Finset.card_le_card hD₀_sub
      _ = m := card_zmod_filter_dvd hq_mul hq_pos
  omega

/-- Non-existence of cyclic projective planes of order `n = 6` (`ZMod 43`), order `n = 10`
(`ZMod 111`, M. Hall Jr. 1947), order `n = 12` (`ZMod 157`), and order `n = 18` (`ZMod 343`), even
though `10 = 1^2 + 3^2`, `12 ≡ 0 (mod 4)`, and `18 = 3^2 + 3^2` all pass Bruck–Ryser–Chowla. -/
theorem not_exists_cyclic_projective_plane_orders_6_10_12_18 :
    (¬ ∃ D : Finset (ZMod 43), IsAbelianDiffSet D 7 1) ∧
    (¬ ∃ D : Finset (ZMod 111), IsAbelianDiffSet D 11 1) ∧
    (¬ ∃ D : Finset (ZMod 157), IsAbelianDiffSet D 13 1) ∧
    (¬ ∃ D : Finset (ZMod 343), IsAbelianDiffSet D 19 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact not_exists_planar_zmod_of_gcd_bound (n := 6) (v := 43) (m := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact not_exists_planar_zmod_of_gcd_bound (n := 10) (v := 111) (m := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact not_exists_planar_zmod_of_gcd_bound (n := 12) (v := 157) (m := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact not_exists_planar_zmod_of_gcd_bound (n := 18) (v := 343) (m := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ### 3. Lovász (1977) & Frankl (1982) all-field exterior-algebra skew subspace Bollobás -/

private noncomputable def coordSubspace (K : Type u) [Field K] {α : Type*} [DecidableEq α]
    (S : Finset α) : Submodule K (α → K) :=
  Submodule.span K ((fun j : α => Pi.single j (1 : K)) '' (S : Set α))

private theorem mem_coordSubspace_iff (K : Type u) [Field K] {α : Type*} [DecidableEq α]
    (S : Finset α) (x : α → K) :
    x ∈ coordSubspace K S ↔ ∀ j : α, j ∉ S → x j = 0 := by
  constructor
  · intro hx
    refine Submodule.span_induction ?_ (fun _ _ => rfl) (fun y z _ _ hy hz j hj => by
      simp [hy j hj, hz j hj]) (fun c y _ hy j hj => by simp [hy j hj]) hx
    rintro _ ⟨i, hi, rfl⟩ j hj
    have hji : j ≠ i := fun h => hj (h ▸ hi)
    exact Pi.single_eq_of_ne (M := fun _ : α => K) hji (1 : K)
  · intro hx
    have hsum : x = ∑ j ∈ S, x j • (Pi.single j (1 : K) : α → K) := by
      funext i
      rw [Finset.sum_apply]
      by_cases hi : i ∈ S
      · rw [Finset.sum_eq_single i (fun j _ hji => by
          simp only [Pi.smul_apply, Pi.single_eq_of_ne (M := fun _ : α => K) hji.symm, smul_zero])
          (fun h => absurd hi h)]
        simp
      · rw [hx i hi]
        symm
        exact Finset.sum_eq_zero fun j hj => by
          have hij : i ≠ j := fun h => hi (h ▸ hj)
          simp only [Pi.smul_apply, Pi.single_eq_of_ne (M := fun _ : α => K) hij, smul_zero]
    rw [hsum]
    exact Submodule.sum_mem _ fun j hj =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)

private theorem linearIndependent_single_subtype (K : Type u) [Field K] {α : Type*} [DecidableEq α]
    (S : Finset α) :
    LinearIndependent K (fun j : S => (Pi.single j.val (1 : K) : α → K)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hi := congrFun hc i.val
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
  rw [Finset.sum_eq_single i (fun j _ hji => by
    have hne : i.val ≠ j.val := fun h => hji (Subtype.ext h.symm)
    simp only [Pi.single_eq_of_ne (M := fun _ : α => K) hne, mul_zero])
    (fun h => absurd (Finset.mem_univ i) h)] at hi
  simpa using hi

private theorem finrank_coordSubspace (K : Type u) [Field K] {α : Type*} [DecidableEq α]
    (S : Finset α) :
    Module.finrank K (coordSubspace K S) = S.card := by
  have hspan : coordSubspace K S =
      Submodule.span K (Set.range fun j : S => (Pi.single j.val (1 : K) : α → K)) := by
    unfold coordSubspace
    congr 1
    ext x
    simp
  rw [hspan, finrank_span_eq_card (linearIndependent_single_subtype K S), Fintype.card_coe]

private theorem finite_coordSubspace (K : Type u) [Field K] {α : Type*} [DecidableEq α]
    (S : Finset α) : Module.Finite K (coordSubspace K S) := by
  unfold coordSubspace
  exact Module.Finite.span_of_finite K (Set.Finite.image _ S.finite_toSet)

private theorem linearIndependent_of_triangular_pairing {F : Type*} [Field F] {M : Type*}
    [AddCommGroup M] [Module F M] {ι : Type*} [Finite ι] [LinearOrder ι]
    (β : ι → M) (Φ : ι → M →ₗ[F] F)
    (hdiag : ∀ i : ι, Φ i (β i) ≠ 0)
    (hupper : ∀ i j : ι, i < j → Φ i (β j) = 0) :
    LinearIndependent F β := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push Not at hne
  let supp : Finset ι := Finset.univ.filter fun j => c j ≠ 0
  have hsupp : supp.Nonempty := by
    rcases hne with ⟨i, hi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let i₀ : ι := supp.min' hsupp
  have hi₀_ne : c i₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem supp hsupp)).right
  have hmap : ∑ j : ι, c j * Φ i₀ (β j) = 0 := by
    have h1 := congrArg (Φ i₀) hc
    simpa [map_sum, map_smul, smul_eq_mul] using h1
  have hsingle : ∑ j : ι, c j * Φ i₀ (β j) = c i₀ * Φ i₀ (β i₀) := by
    refine Finset.sum_eq_single i₀ ?_ (fun h => absurd (Finset.mem_univ i₀) h)
    intro j _ hji
    rcases lt_trichotomy j i₀ with hlt | rfl | hgt
    · have hcj0 : c j = 0 := by
        by_contra hcj
        have hle := Finset.min'_le supp j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩)
        exact not_lt_of_ge hle hlt
      simp [hcj0]
    · exact absurd rfl hji
    · simp [hupper i₀ j hgt]
  rw [hsingle] at hmap
  exact (mul_ne_zero hi₀_ne (hdiag i₀)) hmap

private theorem linearIndependent_append_of_inf_eq_bot {K : Type u} [Field K] {N a b : ℕ}
    {U W : Submodule K (Fin N → K)} (bU : Module.Basis (Fin a) K U) (bW : Module.Basis (Fin b) K W)
    (hdiag : U ⊓ W = ⊥) :
    LinearIndependent K (Fin.append (fun p => (bU p).val) (fun q => (bW q).val)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let zU : U := ∑ p : Fin a, c (Fin.castAdd b p) • bU p
  let zW : W := ∑ q : Fin b, c (Fin.natAdd a q) • bW q
  have hsum : zU.val + zW.val = 0 := by
    have hsplit : ∑ k : Fin (a + b),
        c k • Fin.append (fun p => (bU p).val) (fun q => (bW q).val) k =
        (∑ p : Fin a, c (Fin.castAdd b p) • (bU p).val) +
        (∑ q : Fin b, c (Fin.natAdd a q) • (bW q).val) := by
      simpa [Fin.append_left, Fin.append_right] using
        Fin.sum_univ_add (fun k : Fin (a + b) =>
          c k • Fin.append (fun p => (bU p).val) (fun q => (bW q).val) k)
    have hzU : zU.val = ∑ p : Fin a, c (Fin.castAdd b p) • (bU p).val := by simp [zU]
    have hzW : zW.val = ∑ q : Fin b, c (Fin.natAdd a q) • (bW q).val := by simp [zW]
    rw [hzU, hzW, ← hsplit, hc]
  have hmem_inf : zU.val ∈ U ⊓ W :=
    ⟨zU.property, eq_neg_of_add_eq_zero_left hsum ▸ W.neg_mem zW.property⟩
  rw [hdiag, Submodule.mem_bot] at hmem_inf
  have hzU0 : zU = 0 := Subtype.ext hmem_inf
  have hzW0 : zW = 0 := Subtype.ext (by rw [hmem_inf, zero_add] at hsum; exact hsum)
  exact Fin.addCases (Fintype.linearIndependent_iff.mp bU.linearIndependent _ hzU0)
    (Fintype.linearIndependent_iff.mp bW.linearIndependent _ hzW0)

private theorem exists_left_inv_matrix_of_linearIndependent {K : Type u} [Field K] {N t : ℕ}
    {v : Fin t → Fin N → K} (hli : LinearIndependent K v) :
    ∃ Q : Matrix (Fin t) (Fin N) K,
      ∀ k r : Fin t, ∑ c : Fin N, Q r c * v k c = if r = k then 1 else 0 := by
  let spanV := Submodule.span K (Set.range v)
  let BV : Module.Basis (Fin t) K spanV := Module.Basis.span hli
  obtain ⟨CV, hCV⟩ := Submodule.exists_isCompl spanV
  let proj : (Fin N → K) →ₗ[K] spanV := Submodule.projectionOnto spanV CV hCV
  let π : (Fin N → K) →ₗ[K] (Fin t → K) := BV.equivFun.toLinearMap.comp proj
  refine ⟨Matrix.of fun r c => π (Pi.single c (1 : K)) r, fun k r => ?_⟩
  have hv_eq : v k = ∑ c : Fin N, v k c • Pi.single c (1 : K) := by
    funext j
    rw [Finset.sum_apply,
      Finset.sum_eq_single j (fun c _ hcj => by simp [Pi.single_eq_of_ne hcj.symm])
        (fun h => absurd (Finset.mem_univ j) h)]
    simp
  have hπ_sum : π (v k) r = ∑ c : Fin N, π (Pi.single c (1 : K)) r * v k c := by
    conv_lhs => rw [hv_eq]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  simp only [Matrix.of_apply]
  rw [← hπ_sum]
  have hmem : v k ∈ spanV := Submodule.subset_span ⟨k, rfl⟩
  have hproj : proj (v k) = ⟨v k, hmem⟩ := Submodule.projectionOnto_apply_left hCV ⟨v k, hmem⟩
  have hres : π (v k) = Pi.single k (1 : K) := by
    funext s
    change (BV.equivFun (proj (v k))) s = (Pi.single k (1 : K) : Fin t → K) s
    rw [hproj, ← Module.Basis.span_apply hli k, Module.Basis.equivFun_self, Pi.single_apply]
    by_cases hsk : s = k <;> simp [hsk, Ne.symm]
  rw [hres, Pi.single_apply]

private theorem lovasz_generic_det_ne_zero {K : Type u} [Field K] {N a b : ℕ}
    (u : Fin a → Fin N → K) (w : Fin b → Fin N → K)
    (hli : LinearIndependent K (Fin.append u w)) :
    let R := MvPolynomial (Fin (a + b) × Fin N) K
    let F := FractionRing R
    let ιK : K →+* F := (algebraMap R F).comp MvPolynomial.C
    let PF : Matrix (Fin (a + b)) (Fin N) F :=
      Matrix.of fun r c => algebraMap R F (MvPolynomial.X (r, c))
    (Matrix.of (Fin.append (fun p => PF.mulVec fun c => ιK (u p c))
      (fun q => PF.mulVec fun c => ιK (w q c)))).det ≠ 0 := by
  intro R F ιK PF
  let A_poly : Matrix (Fin (a + b)) (Fin (a + b)) R :=
    Matrix.of fun k r => ∑ c : Fin N, MvPolynomial.X (r, c) * MvPolynomial.C (Fin.append u w k c)
  have hmap_eq : Matrix.of (Fin.append (fun p => PF.mulVec fun c => ιK (u p c))
      (fun q => PF.mulVec fun c => ιK (w q c))) = (algebraMap R F).mapMatrix A_poly := by
    ext k r
    change Fin.append (fun p => PF.mulVec fun c => ιK (u p c))
      (fun q => PF.mulVec fun c => ιK (w q c)) k r = algebraMap R F (A_poly k r)
    refine Fin.addCases (fun p => ?_) (fun q => ?_) k <;>
      simp [PF, A_poly, Matrix.mulVec, dotProduct, ιK, map_sum, map_mul]
  rw [hmap_eq, ← RingHom.map_det]
  intro h0
  have hdet0 : A_poly.det = 0 :=
    (IsFractionRing.injective R F) (h0.trans (map_zero (algebraMap R F)).symm)
  obtain ⟨Q, hQ⟩ := exists_left_inv_matrix_of_linearIndependent hli
  let ev : R →+* K := MvPolynomial.eval₂Hom (RingHom.id K) (fun rc => Q rc.fst rc.snd)
  have hev_det : (ev.mapMatrix A_poly).det = 0 := by rw [← RingHom.map_det, hdet0, map_zero]
  have hev_one : ev.mapMatrix A_poly = 1 := by
    ext k r
    change ev (A_poly k r) = (1 : Matrix (Fin (a + b)) (Fin (a + b)) K) k r
    have hev_entry : ev (A_poly k r) = ∑ c : Fin N, Q r c * Fin.append u w k c := by
      simp only [A_poly, Matrix.of_apply, map_sum, map_mul]
      exact Finset.sum_congr rfl fun c _ => by
        rw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C]
        rfl
    rw [hev_entry, hQ k r, Matrix.one_apply]
    by_cases hrk : r = k <;> simp [hrk, Ne.symm]
  rw [hev_one, Matrix.det_one] at hev_det
  exact one_ne_zero hev_det

private theorem lovasz_generic_det_eq_zero {K : Type u} [Field K] {F : Type*} [Field F]
    (ιK : K →+* F) {N a b : ℕ} (PF : Matrix (Fin (a + b)) (Fin N) F)
    {U W : Submodule K (Fin N → K)} (bU : Module.Basis (Fin a) K U) (bW : Module.Basis (Fin b) K W)
    (hne : U ⊓ W ≠ ⊥) :
    (Matrix.of (Fin.append (fun p => PF.mulVec fun c => ιK ((bU p).val c))
      (fun q => PF.mulVec fun c => ιK ((bW q).val c)))).det = 0 := by
  rw [← Matrix.exists_vecMul_eq_zero_iff]
  obtain ⟨z, ⟨hzU, hzW⟩, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let cU : Fin a → K := bU.repr ⟨z, hzU⟩
  let cW : Fin b → K := bW.repr ⟨z, hzW⟩
  have hzU_eq : z = ∑ p : Fin a, cU p • (bU p).val := by
    have hval := congrArg Subtype.val (bU.sum_repr ⟨z, hzU⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hval
    exact hval.symm
  have hzW_eq : z = ∑ q : Fin b, cW q • (bW q).val := by
    have hval := congrArg Subtype.val (bW.sum_repr ⟨z, hzW⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hval
    exact hval.symm
  let coeff : Fin (a + b) → F := Fin.append (fun p => ιK (cU p)) (fun q => -ιK (cW q))
  refine ⟨coeff, ?_, ?_⟩
  · intro hcoeff0
    apply hz0
    rw [hzU_eq]
    refine Finset.sum_eq_zero fun p _ => ?_
    have hp := congrFun hcoeff0 (Fin.castAdd b p)
    simp only [coeff, Fin.append_left, Pi.zero_apply] at hp
    rw [ιK.injective (hp.trans (map_zero ιK).symm), zero_smul]
  · funext r
    change ∑ k : Fin (a + b), coeff k *
      Fin.append (fun p => PF.mulVec fun c => ιK ((bU p).val c))
        (fun q => PF.mulVec fun c => ιK ((bW q).val c)) k r = 0
    rw [Fin.sum_univ_add]
    simp only [coeff, Fin.append_left, Fin.append_right, neg_mul]
    have hpart : ∀ {m : ℕ} (cs : Fin m → K) (vs : Fin m → Fin N → K),
        z = ∑ p : Fin m, cs p • vs p →
        ∑ p : Fin m, ιK (cs p) * (PF.mulVec fun c => ιK (vs p c)) r =
          ∑ c : Fin N, PF r c * ιK (z c) := fun {m} cs vs hzeq => by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hzc : z c = ∑ p : Fin m, cs p * vs p c := by
        conv_lhs => rw [hzeq]
        simp [Finset.sum_apply, smul_eq_mul]
      rw [hzc, map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by rw [map_mul]; ring
    rw [hpart cU (fun p => (bU p).val) hzU_eq, Finset.sum_neg_distrib,
      hpart cW (fun q => (bW q).val) hzW_eq, add_neg_cancel]

private theorem lovasz_fin_exact {K : Type u} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι]
    {N a b : ℕ}
    (U W : ι → Submodule K (Fin N → K))
    (hUa : ∀ i : ι, Module.finrank K (U i) = a)
    (hWb : ∀ i : ι, Module.finrank K (W i) = b)
    (hdiag : ∀ i : ι, U i ⊓ W i = ⊥)
    (hskew : ∀ i j : ι, i < j → U i ⊓ W j ≠ ⊥) :
    Fintype.card ι ≤ (a + b).choose a := by
  classical
  let t : ℕ := a + b
  let bU : ∀ i : ι, Module.Basis (Fin a) K (U i) :=
    fun i => Module.finBasisOfFinrankEq K (U i) (hUa i)
  let bW : ∀ i : ι, Module.Basis (Fin b) K (W i) :=
    fun i => Module.finBasisOfFinrankEq K (W i) (hWb i)
  let R := MvPolynomial (Fin t × Fin N) K
  let F := FractionRing R
  let ιK : K →+* F := (algebraMap R F).comp MvPolynomial.C
  let PF : Matrix (Fin t) (Fin N) F := Matrix.of fun r c => algebraMap R F (MvPolynomial.X (r, c))
  let M := Fin t → F
  let uF : ι → Fin a → M := fun i p => PF.mulVec fun c => ιK ((bU i p).val c)
  let wF : ι → Fin b → M := fun i q => PF.mulVec fun c => ιK ((bW i q).val c)
  let detForm : ExteriorAlgebra F M →ₗ[F] F :=
    ExteriorAlgebra.liftAlternating fun k =>
      if hk : k = a + b then
        (Matrix.detRowAlternating (R := F) (n := Fin (a + b))).domDomCongr (finCongr hk.symm)
      else 0
  let β : ι → ⋀[F]^b M := fun j => exteriorPower.ιMulti F b (wF j)
  let Φ : ι → (⋀[F]^b M) →ₗ[F] F := fun i =>
    detForm.comp ((LinearMap.mulLeft F (ExteriorAlgebra.ιMulti F a (uF i))).comp (⋀[F]^b M).subtype)
  have hΦ_eval : ∀ i j : ι, Φ i (β j) = (Matrix.of (Fin.append (uF i) (wF j))).det := fun i j => by
    simp only [Φ, detForm, LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.mulLeft_apply,
      β, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_mul_ιMulti,
      ExteriorAlgebra.liftAlternating_apply_ιMulti, dite_true, AlternatingMap.domDomCongr_apply]
    rfl
  have hΦ_diag : ∀ i : ι, Φ i (β i) ≠ 0 := fun i => by
    rw [hΦ_eval]
    exact lovasz_generic_det_ne_zero (fun p => (bU i p).val) (fun q => (bW i q).val)
      (linearIndependent_append_of_inf_eq_bot (bU i) (bW i) (hdiag i))
  have hΦ_upper : ∀ i j : ι, i < j → Φ i (β j) = 0 := fun i j hij => by
    rw [hΦ_eval]
    exact lovasz_generic_det_eq_zero ιK PF (bU i) (bW j) (hskew i j hij)
  have hlin : LinearIndependent F β := linearIndependent_of_triangular_pairing β Φ hΦ_diag hΦ_upper
  calc Fintype.card ι ≤ Module.finrank F (⋀[F]^b M) := hlin.fintype_card_le_finrank
    _ = (Module.finrank F M).choose b := exteriorPower.finrank_eq F M b
    _ = (a + b).choose b := by simp [M, t]
    _ = (a + b).choose a := Nat.choose_symm_add.symm

private theorem lovasz_pad_to_exact_dims {K : Type u} [Field K] {V : Type v}
    [AddCommGroup V] [Module K V] {ι : Type*} [LinearOrder ι] {a b : ℕ}
    (U W : ι → Submodule K V)
    (hUfin : ∀ i : ι, Module.Finite K (U i)) (hWfin : ∀ i : ι, Module.Finite K (W i))
    (hUa : ∀ i : ι, Module.finrank K (U i) ≤ a) (hWb : ∀ i : ι, Module.finrank K (W i) ≤ b)
    (hdiag : ∀ i : ι, U i ⊓ W i = ⊥) (hskew : ∀ i j : ι, i < j → U i ⊓ W j ≠ ⊥) :
    ∃ U' W' : ι → Submodule K (V × (Fin (a + b) → K)),
      (∀ i : ι, Module.Finite K (U' i) ∧ Module.Finite K (W' i)) ∧
      (∀ i : ι, Module.finrank K (U' i) = a ∧ Module.finrank K (W' i) = b) ∧
      (∀ i : ι, U' i ⊓ W' i = ⊥) ∧
      (∀ i j : ι, i < j → U' i ⊓ W' j ≠ ⊥) := by
  classical
  let E := V × (Fin (a + b) → K)
  let inl : V →ₗ[K] E := LinearMap.inl K V (Fin (a + b) → K)
  let inr : (Fin (a + b) → K) →ₗ[K] E := LinearMap.inr K V (Fin (a + b) → K)
  let padU : ι → Finset (Fin (a + b)) := fun i =>
    Finset.univ.filter fun k : Fin (a + b) => 0 ≤ k.val ∧ k.val < 0 + (a - Module.finrank K (U i))
  let padW : ι → Finset (Fin (a + b)) := fun i =>
    Finset.univ.filter fun k : Fin (a + b) => a ≤ k.val ∧ k.val < a + (b - Module.finrank K (W i))
  let U' : ι → Submodule K E := fun i => (U i).map inl ⊔ (coordSubspace K (padU i)).map inr
  let W' : ι → Submodule K E := fun i => (W i).map inl ⊔ (coordSubspace K (padW i)).map inr
  have hmem_pad : ∀ (P : Submodule K V) (T : Finset (Fin (a + b))) (x : E),
      x ∈ P.map inl ⊔ (coordSubspace K T).map inr ↔ x.fst ∈ P ∧ x.snd ∈ coordSubspace K T := by
    intro P T x
    simp only [Submodule.mem_sup, Submodule.mem_map]
    refine ⟨?_, fun ⟨hv, hw⟩ => ⟨(x.fst, 0), ⟨x.fst, hv, rfl⟩, (0, x.snd), ⟨x.snd, hw, rfl⟩,
      Prod.ext (add_zero _) (zero_add _)⟩⟩
    rintro ⟨_, ⟨v, hv, rfl⟩, _, ⟨w, hw, rfl⟩, hvw⟩
    exact ⟨(by rw [← hvw]; exact add_zero v : x.fst = v) ▸ hv,
      (by rw [← hvw]; exact zero_add w : x.snd = w) ▸ hw⟩
  have hrank_pad : ∀ (P : Submodule K V) (T : Finset (Fin (a + b))) (d : ℕ),
      Module.Finite K P → Module.finrank K P ≤ d → T.card = d - Module.finrank K P →
      Module.finrank K ↥(P.map inl ⊔ (coordSubspace K T).map inr) = d := by
    intro P T d _ hPle hTcard
    have : Module.Finite K (coordSubspace K T) := finite_coordSubspace K T
    have hdisj : P.map inl ⊓ (coordSubspace K T).map inr = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro ⟨v, w⟩ ⟨⟨v', _, hv'⟩, ⟨w', _, hw'⟩⟩
      exact Prod.ext (congrArg Prod.fst hw').symm (congrArg Prod.snd hv').symm
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (P.map inl) ((coordSubspace K T).map inr)
    rw [hdisj, finrank_bot, add_zero,
      (Submodule.equivMapOfInjective inl (fun _ _ h => congrArg Prod.fst h) P).finrank_eq.symm,
      (Submodule.equivMapOfInjective inr (fun _ _ h => congrArg Prod.snd h) _).finrank_eq.symm,
      finrank_coordSubspace, hTcard] at hsum
    omega
  refine ⟨U', W', fun i => ?_, fun i => ?_, fun i => ?_, fun i j hij hbot => ?_⟩
  · have := hUfin i
    have := hWfin i
    have := finite_coordSubspace K (padU i)
    have := finite_coordSubspace K (padW i)
    exact ⟨Submodule.finite_sup _ _, Submodule.finite_sup _ _⟩
  · exact ⟨hrank_pad (U i) (padU i) a (hUfin i) (hUa i) (Fin.card_filter_le_val_lt (by omega)),
      hrank_pad (W i) (padW i) b (hWfin i) (hWb i) (Fin.card_filter_le_val_lt (by omega))⟩
  · rw [Submodule.eq_bot_iff]
    rintro ⟨v, w⟩ ⟨hU, hW⟩
    obtain ⟨hU1, hU2⟩ := (hmem_pad (U i) (padU i) (v, w)).mp hU
    obtain ⟨hW1, hW2⟩ := (hmem_pad (W i) (padW i) (v, w)).mp hW
    have hv0 : v = 0 := (Submodule.mem_bot K).mp (hdiag i ▸ ⟨hU1, hW1⟩)
    have hw0 : w = 0 := funext fun k => by
      by_cases hka : k.val < a
      · exact (mem_coordSubspace_iff K (padW i) w).mp hW2 k
          (by simp only [padW, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      · exact (mem_coordSubspace_iff K (padU i) w).mp hU2 k
          (by simp only [padU, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
    exact Prod.ext hv0 hw0
  · apply hskew i j hij
    rw [Submodule.eq_bot_iff]
    intro v ⟨hvU, hvW⟩
    have hmem : (v, (0 : Fin (a + b) → K)) ∈ U' i ⊓ W' j :=
      ⟨(hmem_pad (U i) _ _).mpr ⟨hvU, Submodule.zero_mem _⟩,
        (hmem_pad (W j) _ _).mpr ⟨hvW, Submodule.zero_mem _⟩⟩
    exact congrArg Prod.fst ((Submodule.mem_bot K).mp (hbot ▸ hmem))

/-- All-field skew subspace Bollobás theorem [Lovasz1977], [Frankl1982]: over EVERY field `K`
(including `ZMod 2` and arbitrary positive characteristic), ANY `K`-vector space `V`, and any
finite linearly ordered index type `ι`, if finite-dimensional subspaces `U, W : ι → Submodule K V`
satisfy `finrank (U i) ≤ a`, `finrank (W i) ≤ b`, `U i ⊓ W i = ⊥` for all `i`, and `U i ⊓ W j ≠ ⊥`
whenever `i < j`, then `Fintype.card ι ≤ (a + b).choose a`. -/
theorem lovasz_skew_subspace_bollobas {K : Type u} [Field K] {V : Type v}
    [AddCommGroup V] [Module K V] {ι : Type*} [Fintype ι] [LinearOrder ι] {a b : ℕ}
    (U W : ι → Submodule K V)
    (hUfin : ∀ i : ι, Module.Finite K (U i))
    (hWfin : ∀ i : ι, Module.Finite K (W i))
    (hUa : ∀ i : ι, Module.finrank K (U i) ≤ a)
    (hWb : ∀ i : ι, Module.finrank K (W i) ≤ b)
    (hdiag : ∀ i : ι, U i ⊓ W i = ⊥)
    (hskew : ∀ i j : ι, i < j → U i ⊓ W j ≠ ⊥) :
    Fintype.card ι ≤ (a + b).choose a := by
  classical
  obtain ⟨U', W', hfin', hrank', hdiag', hskew'⟩ :=
    lovasz_pad_to_exact_dims U W hUfin hWfin hUa hWb hdiag hskew
  let E := V × (Fin (a + b) → K)
  let S : Submodule K E := ⨆ i : ι, (U' i ⊔ W' i)
  have hS_fin : Module.Finite K S := by
    have hfin_sup : ∀ s : Finset ι, Module.Finite K ↥(s.sup fun i => U' i ⊔ W' i) := fun s => by
      induction s using Finset.induction_on with
      | empty => rw [Finset.sup_empty]; infer_instance
      | insert a s _ ih =>
        rw [Finset.sup_insert]
        have := (hfin' a).left
        have := (hfin' a).right
        have : Module.Finite K ↥(U' a ⊔ W' a) := Submodule.finite_sup _ _
        have : Module.Finite K ↥(s.sup fun i => U' i ⊔ W' i) := ih
        exact Submodule.finite_sup _ _
    rw [show S = Finset.univ.sup (fun i : ι => U' i ⊔ W' i) from (Finset.sup_univ_eq_iSup _).symm]
    exact hfin_sup Finset.univ
  have : Module.Finite K S := hS_fin
  let N : ℕ := Module.finrank K S
  let eS : S ≃ₗ[K] (Fin N → K) := (Module.finBasis K S).equivFun
  let U'' : ι → Submodule K (Fin N → K) := fun i => ((U' i).comap S.subtype).map eS.toLinearMap
  let W'' : ι → Submodule K (Fin N → K) := fun i => ((W' i).comap S.subtype).map eS.toLinearMap
  have hU'_le_S : ∀ i : ι, U' i ≤ S := fun i =>
    le_trans le_sup_left (le_iSup (fun j => U' j ⊔ W' j) i)
  have hW'_le_S : ∀ i : ι, W' i ≤ S := fun i =>
    le_trans le_sup_right (le_iSup (fun j => U' j ⊔ W' j) i)
  have hrank_S : ∀ (P : Submodule K E), P ≤ S →
      Module.finrank K ((P.comap S.subtype).map eS.toLinearMap) = Module.finrank K P := by
    intro P hPS
    rw [eS.finrank_map_eq, ← Submodule.finrank_map_subtype_eq S (P.comap S.subtype),
      Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hPS]
  refine lovasz_fin_exact U'' W''
    (fun i => (hrank_S (U' i) (hU'_le_S i)).trans (hrank' i).left)
    (fun i => (hrank_S (W' i) (hW'_le_S i)).trans (hrank' i).right) ?_ ?_
  · intro i
    rw [Submodule.eq_bot_iff]
    rintro y ⟨⟨x₁, hx₁, hy₁⟩, ⟨x₂, hx₂, hy₂⟩⟩
    have hx_eq : x₁ = x₂ := eS.injective (hy₁.trans hy₂.symm)
    have hmem : x₁.val ∈ U' i ⊓ W' i := ⟨hx₁, hx_eq ▸ hx₂⟩
    rw [hdiag' i, Submodule.mem_bot] at hmem
    rw [← hy₁, show x₁ = 0 from Subtype.ext hmem, map_zero]
  · intro i j hij hbot
    apply hskew' i j hij
    rw [Submodule.eq_bot_iff]
    intro x ⟨hxU, hxW⟩
    let xs : S := ⟨x, hU'_le_S i hxU⟩
    have hmem : eS xs ∈ U'' i ⊓ W'' j := ⟨⟨xs, hxU, rfl⟩, ⟨xs, hxW, rfl⟩⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact congrArg Subtype.val (eS.injective (hmem.trans (map_zero eS).symm))

/-- Universal sharpness of `lovasz_skew_subspace_bollobas` over every field `K` and for all
`a, b : ℕ` (including `a = 0` and `b = 0`): `Fin (a + b) → K` contains `(a + b).choose a` pairs
`(U_i, W_i)` of exact dimensions `a` and `b` with `U_i ⊓ W_i = ⊥` and `U_i ⊓ W_j ≠ ⊥` for all
`i ≠ j`. -/
theorem lovasz_subspace_bollobas_sharp (K : Type u) [Field K] (a b : ℕ) :
    let m := (a + b).choose a
    ∃ U W : Fin m → Submodule K (Fin (a + b) → K),
      (∀ i : Fin m, Module.finrank K (U i) = a ∧ Module.finrank K (W i) = b) ∧
      (∀ i : Fin m, U i ⊓ W i = ⊥) ∧
      (∀ i j : Fin m, i ≠ j → U i ⊓ W j ≠ ⊥) := by
  intro m
  let allA : Finset (Finset (Fin (a + b))) := Finset.powersetCard a Finset.univ
  have hallA_card : allA.card = m := by
    simp [allA, m, Finset.card_powersetCard]
  let enumA : Fin m ≃ {S : Finset (Fin (a + b)) // S ∈ allA} :=
    (finCongr hallA_card.symm).trans allA.equivFin.symm
  let A : Fin m → Finset (Fin (a + b)) := fun i => (enumA i).val
  let B : Fin m → Finset (Fin (a + b)) := fun i => Finset.univ \ A i
  have hA_card : ∀ i : Fin m, (A i).card = a := fun i =>
    (Finset.mem_powersetCard.mp (enumA i).property).right
  have hB_card : ∀ i : Fin m, (B i).card = b := by
    intro i
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hA_card i]
    omega
  refine ⟨fun i => coordSubspace K (A i), fun i => coordSubspace K (B i), ?_, ?_, ?_⟩
  · intro i
    exact ⟨by rw [finrank_coordSubspace, hA_card i], by rw [finrank_coordSubspace, hB_card i]⟩
  · intro i
    rw [Submodule.eq_bot_iff]
    intro x ⟨hxU, hxW⟩
    funext k
    by_cases hk : k ∈ A i
    · exact (mem_coordSubspace_iff K (B i) x).mp hxW k (by simp [B, hk])
    · exact (mem_coordSubspace_iff K (A i) x).mp hxU k hk
  · intro i j hij hbot
    have hA_ne : A i ≠ A j := fun h => hij (enumA.injective (Subtype.ext h))
    have hnot_sub : ¬ A i ⊆ A j := fun hsub =>
      hA_ne (Finset.eq_of_subset_of_card_le hsub (by rw [hA_card i, hA_card j]))
    obtain ⟨k, hkAi, hkAj⟩ := Finset.not_subset.mp hnot_sub
    have hmem : (Pi.single k (1 : K) : Fin (a + b) → K) ∈
        coordSubspace K (A i) ⊓ coordSubspace K (B j) := by
      refine ⟨(mem_coordSubspace_iff K (A i) _).mpr fun r hr => ?_,
        (mem_coordSubspace_iff K (B j) _).mpr fun r hr => ?_⟩
      · have hrk : r ≠ k := fun h => hr (h ▸ hkAi)
        exact Pi.single_eq_of_ne (M := fun _ => K) hrk 1
      · have hrk : r ≠ k := fun h => hr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h ▸ hkAj⟩)
        exact Pi.single_eq_of_ne (M := fun _ => K) hrk 1
    rw [hbot, Submodule.mem_bot] at hmem
    have hk1 := congrFun hmem k
    simp at hk1

private def f2Vec (a b c d : ZMod 2) : Fin 4 → ZMod 2
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d

private noncomputable def f2Plane (u v : Fin 4 → ZMod 2) : Submodule (ZMod 2) (Fin 4 → ZMod 2) :=
  Submodule.span (ZMod 2) {u, v}

private noncomputable def f2NonCoordU : Fin 6 → Submodule (ZMod 2) (Fin 4 → ZMod 2)
  | ⟨0, _⟩ => f2Plane (f2Vec 1 0 0 0) (f2Vec 0 1 0 0)
  | ⟨1, _⟩ => f2Plane (f2Vec 1 0 0 0) (f2Vec 0 0 1 0)
  | ⟨2, _⟩ => f2Plane (f2Vec 1 0 0 0) (f2Vec 0 0 0 1)
  | ⟨3, _⟩ => f2Plane (f2Vec 0 1 0 0) (f2Vec 0 0 1 0)
  | ⟨4, _⟩ => f2Plane (f2Vec 0 1 0 0) (f2Vec 0 0 0 1)
  | ⟨5, _⟩ => f2Plane (f2Vec 1 0 1 0) (f2Vec 0 1 0 1)

private noncomputable def f2NonCoordW : Fin 6 → Submodule (ZMod 2) (Fin 4 → ZMod 2)
  | ⟨0, _⟩ => f2Plane (f2Vec 1 0 1 0) (f2Vec 0 1 0 1)
  | ⟨1, _⟩ => f2Plane (f2Vec 0 1 0 0) (f2Vec 0 0 0 1)
  | ⟨2, _⟩ => f2Plane (f2Vec 0 1 0 0) (f2Vec 0 0 1 0)
  | ⟨3, _⟩ => f2Plane (f2Vec 1 0 0 0) (f2Vec 0 0 0 1)
  | ⟨4, _⟩ => f2Plane (f2Vec 1 0 0 0) (f2Vec 0 0 1 0)
  | ⟨5, _⟩ => f2Plane (f2Vec 1 0 0 0) (f2Vec 0 1 0 0)

private theorem mem_f2Plane_iff (u v x : Fin 4 → ZMod 2) :
    x ∈ f2Plane u v ↔ ∃ c d : ZMod 2, x = c • u + d • v := by
  unfold f2Plane
  rw [Submodule.mem_span_pair]
  exact ⟨fun ⟨c, d, h⟩ => ⟨c, d, h.symm⟩, fun ⟨c, d, h⟩ => ⟨c, d, h.symm⟩⟩

private theorem finrank_f2Plane {u v : Fin 4 → ZMod 2}
    (hli : ∀ c d : ZMod 2, c • u + d • v = 0 → c = 0 ∧ d = 0) :
    Module.finrank (ZMod 2) (f2Plane u v) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let g : Fin 2 → (Fin 4 → ZMod 2) := fun i => if i = 0 then u else v
  have hrange : Set.range g = ({u, v} : Set (Fin 4 → ZMod 2)) := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have hlin : LinearIndependent (ZMod 2) g := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    rw [Fin.sum_univ_two] at hc
    have h0 := hli (c 0) (c 1) (by simpa [g] using hc)
    fin_cases i
    · exact h0.left
    · exact h0.right
  rw [f2Plane, ← hrange, finrank_span_eq_card hlin, Fintype.card_fin]

private theorem f2Plane_inf_ne_bot {u₁ v₁ u₂ v₂ x : Fin 4 → ZMod 2}
    (hx : x ≠ 0) (h1 : x ∈ f2Plane u₁ v₁) (h2 : x ∈ f2Plane u₂ v₂) :
    f2Plane u₁ v₁ ⊓ f2Plane u₂ v₂ ≠ ⊥ := by
  intro hbot
  have hmem : x ∈ (⊥ : Submodule (ZMod 2) (Fin 4 → ZMod 2)) := hbot ▸ ⟨h1, h2⟩
  rw [Submodule.mem_bot] at hmem
  exact hx hmem

private theorem mem_f2Plane_diag_iff (x : Fin 4 → ZMod 2) :
    x ∈ f2Plane (f2Vec 1 0 1 0) (f2Vec 0 1 0 1) ↔ x 0 = x 2 ∧ x 1 = x 3 := by
  rw [mem_f2Plane_iff]
  constructor
  · rintro ⟨c, d, rfl⟩
    simp [f2Vec]
  · rintro ⟨h02, h13⟩
    refine ⟨x 0, x 1, ?_⟩
    funext k
    fin_cases k <;> simp [f2Vec, h02, h13]

private theorem mem_f2Plane_01_iff (x : Fin 4 → ZMod 2) :
    x ∈ f2Plane (f2Vec 1 0 0 0) (f2Vec 0 1 0 0) ↔ x 2 = 0 ∧ x 3 = 0 := by
  rw [mem_f2Plane_iff]
  constructor
  · rintro ⟨c, d, rfl⟩; simp [f2Vec]
  · rintro ⟨h2, h3⟩; refine ⟨x 0, x 1, ?_⟩; funext k; fin_cases k <;> simp [f2Vec, h2, h3]

private theorem mem_f2Plane_02_iff (x : Fin 4 → ZMod 2) :
    x ∈ f2Plane (f2Vec 1 0 0 0) (f2Vec 0 0 1 0) ↔ x 1 = 0 ∧ x 3 = 0 := by
  rw [mem_f2Plane_iff]
  constructor
  · rintro ⟨c, d, rfl⟩; simp [f2Vec]
  · rintro ⟨h1, h3⟩; refine ⟨x 0, x 2, ?_⟩; funext k; fin_cases k <;> simp [f2Vec, h1, h3]

private theorem mem_f2Plane_03_iff (x : Fin 4 → ZMod 2) :
    x ∈ f2Plane (f2Vec 1 0 0 0) (f2Vec 0 0 0 1) ↔ x 1 = 0 ∧ x 2 = 0 := by
  rw [mem_f2Plane_iff]
  constructor
  · rintro ⟨c, d, rfl⟩; simp [f2Vec]
  · rintro ⟨h1, h2⟩; refine ⟨x 0, x 3, ?_⟩; funext k; fin_cases k <;> simp [f2Vec, h1, h2]

private theorem mem_f2Plane_12_iff (x : Fin 4 → ZMod 2) :
    x ∈ f2Plane (f2Vec 0 1 0 0) (f2Vec 0 0 1 0) ↔ x 0 = 0 ∧ x 3 = 0 := by
  rw [mem_f2Plane_iff]
  constructor
  · rintro ⟨c, d, rfl⟩; simp [f2Vec]
  · rintro ⟨h0, h3⟩; refine ⟨x 1, x 2, ?_⟩; funext k; fin_cases k <;> simp [f2Vec, h0, h3]

private theorem mem_f2Plane_13_iff (x : Fin 4 → ZMod 2) :
    x ∈ f2Plane (f2Vec 0 1 0 0) (f2Vec 0 0 0 1) ↔ x 0 = 0 ∧ x 2 = 0 := by
  rw [mem_f2Plane_iff]
  constructor
  · rintro ⟨c, d, rfl⟩; simp [f2Vec]
  · rintro ⟨h0, h2⟩; refine ⟨x 1, x 3, ?_⟩; funext k; fin_cases k <;> simp [f2Vec, h0, h2]

private theorem basis_span_inter_eq {K : Type u} [Field K] {V : Type v}
    [AddCommGroup V] [Module K V] {ι : Type*} [DecidableEq ι]
    (b : Module.Basis ι K V) (S T : Finset ι) :
    Submodule.span K (b '' (S : Set ι)) ⊓ Submodule.span K (b '' (T : Set ι)) =
      Submodule.span K (b '' ((S ∩ T : Finset ι) : Set ι)) := by
  have hmem : ∀ (A : Finset ι) (x : V),
      x ∈ Submodule.span K (b '' (A : Set ι)) ↔ ∀ r : ι, r ∉ A → b.repr x r = 0 := by
    intro A x
    constructor
    · intro hx
      refine Submodule.span_induction ?_ (fun _ _ => by simp)
        (fun y z _ _ hy hz r hr => by simp [hy r hr, hz r hr])
        (fun c y _ hy r hr => by simp [hy r hr]) hx
      rintro _ ⟨i, hi, rfl⟩ r hr
      have hir : i ≠ r := fun h => hr (h ▸ hi)
      rw [b.repr_self, Finsupp.single_eq_of_ne hir.symm]
    · intro hx
      have hsum : x = ∑ r ∈ A, b.repr x r • b r := by
        conv_lhs => rw [← b.linearCombination_repr x]
        rw [Finsupp.linearCombination_apply, Finsupp.sum]
        refine Finset.sum_subset (fun r hr => by
          by_contra hnot
          exact (Finsupp.mem_support_iff.mp hr) (hx r hnot)) (fun r _ hr => by
          rw [Finsupp.notMem_support_iff.mp hr, zero_smul])
      rw [hsum]
      exact Submodule.sum_mem _ fun r hr =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, hr, rfl⟩)
  ext x
  simp only [Submodule.mem_inf, hmem, Finset.mem_inter, not_and_or]
  exact ⟨fun ⟨hS, hT⟩ r hr => hr.elim (hS r) (hT r),
    fun h => ⟨fun r hr => h r (Or.inl hr), fun r hr => h r (Or.inr hr)⟩⟩

private theorem mem_range_of_span_eq_line (b : Module.Basis (Fin 4) (ZMod 2) (Fin 4 → ZMod 2))
    (A : Finset (Fin 4)) (v : Fin 4 → ZMod 2) (hv0 : v ≠ 0)
    (hspec : ∀ x : Fin 4 → ZMod 2, x ∈ Submodule.span (ZMod 2) (b '' (A : Set (Fin 4))) ↔
      x = 0 ∨ x = v) :
    ∃ r : Fin 4, b r = v := by
  have hv_mem : v ∈ Submodule.span (ZMod 2) (b '' (A : Set (Fin 4))) := (hspec v).mpr (Or.inr rfl)
  have hA_ne : A.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp] at hv_mem
    simp only [Finset.coe_empty, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at hv_mem
    exact hv0 hv_mem
  rcases hA_ne with ⟨r, hr⟩
  have hbr_mem : b r ∈ Submodule.span (ZMod 2) (b '' (A : Set (Fin 4))) :=
    Submodule.subset_span ⟨r, hr, rfl⟩
  have hbr_ne0 : b r ≠ 0 := b.ne_zero r
  rcases (hspec (b r)).mp hbr_mem with h0 | hv
  · exact absurd h0 hbr_ne0
  · exact ⟨r, hv⟩

private theorem f2NonCoord_rank_and_diag :
    (∀ i : Fin 6, Module.finrank (ZMod 2) (f2NonCoordU i) = 2 ∧
      Module.finrank (ZMod 2) (f2NonCoordW i) = 2) ∧
    (∀ i : Fin 6, f2NonCoordU i ⊓ f2NonCoordW i = ⊥) ∧
    f2NonCoordU 2 ⊓ f2NonCoordW 0 = ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hr01 : Module.finrank (ZMod 2) (f2Plane (f2Vec 1 0 0 0) (f2Vec 0 1 0 0)) = 2 :=
    finrank_f2Plane fun _ _ h =>
      ⟨by simpa [f2Vec] using congrFun h 0, by simpa [f2Vec] using congrFun h 1⟩
  have hr02 : Module.finrank (ZMod 2) (f2Plane (f2Vec 1 0 0 0) (f2Vec 0 0 1 0)) = 2 :=
    finrank_f2Plane fun _ _ h =>
      ⟨by simpa [f2Vec] using congrFun h 0, by simpa [f2Vec] using congrFun h 2⟩
  have hr03 : Module.finrank (ZMod 2) (f2Plane (f2Vec 1 0 0 0) (f2Vec 0 0 0 1)) = 2 :=
    finrank_f2Plane fun _ _ h =>
      ⟨by simpa [f2Vec] using congrFun h 0, by simpa [f2Vec] using congrFun h 3⟩
  have hr12 : Module.finrank (ZMod 2) (f2Plane (f2Vec 0 1 0 0) (f2Vec 0 0 1 0)) = 2 :=
    finrank_f2Plane fun _ _ h =>
      ⟨by simpa [f2Vec] using congrFun h 1, by simpa [f2Vec] using congrFun h 2⟩
  have hr13 : Module.finrank (ZMod 2) (f2Plane (f2Vec 0 1 0 0) (f2Vec 0 0 0 1)) = 2 :=
    finrank_f2Plane fun _ _ h =>
      ⟨by simpa [f2Vec] using congrFun h 1, by simpa [f2Vec] using congrFun h 3⟩
  have hrDiag : Module.finrank (ZMod 2) (f2Plane (f2Vec 1 0 1 0) (f2Vec 0 1 0 1)) = 2 :=
    finrank_f2Plane fun _ _ h =>
      ⟨by simpa [f2Vec] using congrFun h 0, by simpa [f2Vec] using congrFun h 1⟩
  refine ⟨fun i => by fin_cases i <;> exact ⟨by assumption, by assumption⟩, fun i => ?_, ?_⟩
  · fin_cases i
    all_goals rw [Submodule.eq_bot_iff]
    all_goals intro x ⟨hU, hW⟩
    · rcases (mem_f2Plane_01_iff x).mp hU with ⟨h2, h3⟩
      rcases (mem_f2Plane_diag_iff x).mp hW with ⟨h02, h13⟩
      funext k
      fin_cases k <;> simp [h2, h3, h02, h13]
    · rcases (mem_f2Plane_02_iff x).mp hU with ⟨h1, h3⟩
      rcases (mem_f2Plane_13_iff x).mp hW with ⟨h0, h2⟩
      funext k
      fin_cases k <;> simp [h0, h1, h2, h3]
    · rcases (mem_f2Plane_03_iff x).mp hU with ⟨h1, h2⟩
      rcases (mem_f2Plane_12_iff x).mp hW with ⟨h0, h3⟩
      funext k
      fin_cases k <;> simp [h0, h1, h2, h3]
    · rcases (mem_f2Plane_12_iff x).mp hU with ⟨h0, h3⟩
      rcases (mem_f2Plane_03_iff x).mp hW with ⟨h1, h2⟩
      funext k
      fin_cases k <;> simp [h0, h1, h2, h3]
    · rcases (mem_f2Plane_13_iff x).mp hU with ⟨h0, h2⟩
      rcases (mem_f2Plane_02_iff x).mp hW with ⟨h1, h3⟩
      funext k
      fin_cases k <;> simp [h0, h1, h2, h3]
    · rcases (mem_f2Plane_diag_iff x).mp hU with ⟨h02, h13⟩
      rcases (mem_f2Plane_01_iff x).mp hW with ⟨h2, h3⟩
      funext k
      fin_cases k <;> simp [h2, h3, h02, h13]
  · rw [Submodule.eq_bot_iff]
    intro x ⟨hU, hW⟩
    rcases (mem_f2Plane_03_iff x).mp hU with ⟨h1, h2⟩
    rcases (mem_f2Plane_diag_iff x).mp hW with ⟨h02, h13⟩
    funext k
    fin_cases k <;> simp [h1, h2, h02, h13.symm]

private theorem f2NonCoord_skew :
    ∀ i j : Fin 6, i < j → f2NonCoordU i ⊓ f2NonCoordW j ≠ ⊥ := by
  have he0_ne : f2Vec 1 0 0 0 ≠ 0 := fun h => absurd (congrFun h 0) (by decide)
  have he1_ne : f2Vec 0 1 0 0 ≠ 0 := fun h => absurd (congrFun h 1) (by decide)
  have he2_ne : f2Vec 0 0 1 0 ≠ 0 := fun h => absurd (congrFun h 2) (by decide)
  intro i j hij
  fin_cases i <;> fin_cases j <;> try (exfalso; revert hij; decide)
  · exact f2Plane_inf_ne_bot he1_ne
      ((mem_f2Plane_01_iff _).mpr ⟨rfl, rfl⟩) ((mem_f2Plane_13_iff _).mpr ⟨rfl, rfl⟩)
  · exact f2Plane_inf_ne_bot he1_ne
      ((mem_f2Plane_01_iff _).mpr ⟨rfl, rfl⟩) ((mem_f2Plane_12_iff _).mpr ⟨rfl, rfl⟩)
  · exact f2Plane_inf_ne_bot he0_ne
      ((mem_f2Plane_01_iff _).mpr ⟨rfl, rfl⟩) ((mem_f2Plane_03_iff _).mpr ⟨rfl, rfl⟩)
  · exact f2Plane_inf_ne_bot he0_ne
      ((mem_f2Plane_01_iff _).mpr ⟨rfl, rfl⟩) ((mem_f2Plane_02_iff _).mpr ⟨rfl, rfl⟩)
  · exact f2Plane_inf_ne_bot he0_ne
      ((mem_f2Plane_01_iff _).mpr ⟨rfl, rfl⟩) ((mem_f2Plane_01_iff _).mpr ⟨rfl, rfl⟩)
  · exact f2Plane_inf_ne_bot he2_ne
      ((mem_f2Plane_02_iff _).mpr ⟨rfl, rfl⟩) ((mem_f2Plane_12_iff _).mpr ⟨rfl, rfl⟩)
  · exact f2Plane_inf_ne_bot he0_ne
      ((mem_f2Plane_02_iff _).mpr ⟨rfl, rfl⟩) ((mem_f2Plane_03_iff _).mpr ⟨rfl, rfl⟩)
  · exact f2Plane_inf_ne_bot he0_ne
      ((mem_f2Plane_02_iff _).mpr ⟨rfl, rfl⟩) ((mem_f2Plane_02_iff _).mpr ⟨rfl, rfl⟩)
  · exact f2Plane_inf_ne_bot he0_ne
      ((mem_f2Plane_02_iff _).mpr ⟨rfl, rfl⟩) ((mem_f2Plane_01_iff _).mpr ⟨rfl, rfl⟩)
  · exact f2Plane_inf_ne_bot he0_ne
      ((mem_f2Plane_03_iff _).mpr ⟨rfl, rfl⟩) ((mem_f2Plane_03_iff _).mpr ⟨rfl, rfl⟩)
  · exact f2Plane_inf_ne_bot he0_ne
      ((mem_f2Plane_03_iff _).mpr ⟨rfl, rfl⟩) ((mem_f2Plane_02_iff _).mpr ⟨rfl, rfl⟩)
  · exact f2Plane_inf_ne_bot he0_ne
      ((mem_f2Plane_03_iff _).mpr ⟨rfl, rfl⟩) ((mem_f2Plane_01_iff _).mpr ⟨rfl, rfl⟩)
  · exact f2Plane_inf_ne_bot he2_ne
      ((mem_f2Plane_12_iff _).mpr ⟨rfl, rfl⟩) ((mem_f2Plane_02_iff _).mpr ⟨rfl, rfl⟩)
  · exact f2Plane_inf_ne_bot he1_ne
      ((mem_f2Plane_12_iff _).mpr ⟨rfl, rfl⟩) ((mem_f2Plane_01_iff _).mpr ⟨rfl, rfl⟩)
  · exact f2Plane_inf_ne_bot he1_ne
      ((mem_f2Plane_13_iff _).mpr ⟨rfl, rfl⟩) ((mem_f2Plane_01_iff _).mpr ⟨rfl, rfl⟩)

private theorem f2Vec_eq_zero_or_single (x : Fin 4 → ZMod 2) (k : Fin 4)
    (hother : ∀ j : Fin 4, j ≠ k → x j = 0) :
    x = 0 ∨ x = Pi.single k (1 : ZMod 2) := by
  have hbit : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases hbit (x k) with h0 | h1
  · left
    funext j
    by_cases hjk : j = k
    · exact hjk ▸ h0
    · exact hother j hjk
  · right
    funext j
    by_cases hjk : j = k
    · subst hjk
      simp [h1]
    · rw [Pi.single_eq_of_ne hjk]
      exact hother j hjk

private theorem f2NonCoord_not_coordinate :
    ¬ ∃ b : Module.Basis (Fin 4) (ZMod 2) (Fin 4 → ZMod 2),
      ∀ i : Fin 6, ∃ S : Finset (Fin 4),
        f2NonCoordU i = Submodule.span (ZMod 2) (b '' (S : Set (Fin 4))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rintro ⟨b, hb⟩
  choose S hS using hb
  have hsingle : ∀ k : Fin 4, ∃ r : Fin 4, b r = Pi.single k (1 : ZMod 2) := by
    have hfrom (i₁ i₂ : Fin 6) (k : Fin 4)
        (hchar : ∀ x, x ∈ f2NonCoordU i₁ ∧ x ∈ f2NonCoordU i₂ ↔ ∀ j : Fin 4, j ≠ k → x j = 0) :
        ∃ r : Fin 4, b r = Pi.single k (1 : ZMod 2) := by
      refine mem_range_of_span_eq_line b (S i₁ ∩ S i₂) (Pi.single k 1)
        (fun h => (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa using congrFun h k)) fun x => ?_
      rw [← basis_span_inter_eq b (S i₁) (S i₂), ← hS i₁, ← hS i₂, Submodule.mem_inf, hchar]
      refine ⟨f2Vec_eq_zero_or_single x k, ?_⟩
      rintro (rfl | rfl) j hj
      · rfl
      · exact Pi.single_eq_of_ne hj 1
    intro k
    fin_cases k
    · exact hfrom 0 1 0 fun x => by
        change (x ∈ f2Plane _ _ ∧ x ∈ f2Plane _ _) ↔ _
        rw [mem_f2Plane_01_iff, mem_f2Plane_02_iff]
        exact ⟨fun ⟨⟨h2, h3⟩, ⟨h1, _⟩⟩ j hj => by fin_cases j <;> simp_all,
          fun h => ⟨⟨h 2 (by decide), h 3 (by decide)⟩, ⟨h 1 (by decide), h 3 (by decide)⟩⟩⟩
    · exact hfrom 0 3 1 fun x => by
        change (x ∈ f2Plane _ _ ∧ x ∈ f2Plane _ _) ↔ _
        rw [mem_f2Plane_01_iff, mem_f2Plane_12_iff]
        exact ⟨fun ⟨⟨h2, h3⟩, ⟨h0, _⟩⟩ j hj => by fin_cases j <;> simp_all,
          fun h => ⟨⟨h 2 (by decide), h 3 (by decide)⟩, ⟨h 0 (by decide), h 3 (by decide)⟩⟩⟩
    · exact hfrom 1 3 2 fun x => by
        change (x ∈ f2Plane _ _ ∧ x ∈ f2Plane _ _) ↔ _
        rw [mem_f2Plane_02_iff, mem_f2Plane_12_iff]
        exact ⟨fun ⟨⟨h1, h3⟩, ⟨h0, _⟩⟩ j hj => by fin_cases j <;> simp_all,
          fun h => ⟨⟨h 1 (by decide), h 3 (by decide)⟩, ⟨h 0 (by decide), h 3 (by decide)⟩⟩⟩
    · exact hfrom 2 4 3 fun x => by
        change (x ∈ f2Plane _ _ ∧ x ∈ f2Plane _ _) ↔ _
        rw [mem_f2Plane_03_iff, mem_f2Plane_13_iff]
        exact ⟨fun ⟨⟨h1, h2⟩, ⟨h0, _⟩⟩ j hj => by fin_cases j <;> simp_all,
          fun h => ⟨⟨h 1 (by decide), h 2 (by decide)⟩, ⟨h 0 (by decide), h 2 (by decide)⟩⟩⟩
  choose f hf using hsingle
  have hS5_ne : (S 5).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hbot : f2NonCoordU 5 = ⊥ := by rw [hS 5, hemp]; simp
    have hr5 := (f2NonCoord_rank_and_diag.left 5).left
    rw [hbot, finrank_bot] at hr5
    omega
  rcases hS5_ne with ⟨r, hr⟩
  have hbr_mem : b r ∈ f2NonCoordU 5 := (hS 5).symm ▸ Submodule.subset_span ⟨r, hr, rfl⟩
  have hbr_diag := (mem_f2Plane_diag_iff (b r)).mp hbr_mem
  have hf_inj : Function.Injective f := fun i j hij => by
    by_contra hne
    have h1 := congrFun ((hf i).symm.trans ((congrArg b hij).trans (hf j))) i
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h1
    exact one_ne_zero h1
  rcases (Finite.injective_iff_surjective.mp hf_inj) r with ⟨k, rfl⟩
  rw [hf k] at hbr_diag
  fin_cases k
  · exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa using hbr_diag.left)
  · exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa using hbr_diag.right)
  · exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa using hbr_diag.left.symm)
  · exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa using hbr_diag.right.symm)

/-- Existence of a genuinely non-coordinate, strictly skew extremal subspace family `(U, W)` in
`Fin 4 → ZMod 2` attaining `m = 6 = Nat.choose (2 + 2) 2`: every `U i, W i` has `finrank = 2`,
`U i ⊓ W i = ⊥`, `U i ⊓ W j ≠ ⊥` for all `i < j`, symmetry fails (`U 2 ⊓ W 0 = ⊥`), and NO basis
`b` of `Fin 4 → ZMod 2` expresses every `U i` as the span of a subset of `Set.range b`. -/
theorem f2NonCoord_extremal_strictSkew_and_not_coordinate :
    ∃ U W : Fin 6 → Submodule (ZMod 2) (Fin 4 → ZMod 2),
      (∀ i : Fin 6, Module.finrank (ZMod 2) (U i) = 2 ∧ Module.finrank (ZMod 2) (W i) = 2) ∧
      (∀ i : Fin 6, U i ⊓ W i = ⊥) ∧
      (∀ i j : Fin 6, i < j → U i ⊓ W j ≠ ⊥) ∧
      U 2 ⊓ W 0 = ⊥ ∧
      ¬ ∃ b : Module.Basis (Fin 4) (ZMod 2) (Fin 4 → ZMod 2),
        ∀ i : Fin 6, ∃ S : Finset (Fin 4),
          U i = Submodule.span (ZMod 2) (b '' (S : Set (Fin 4))) :=
  ⟨f2NonCoordU, f2NonCoordW, f2NonCoord_rank_and_diag.1, f2NonCoord_rank_and_diag.2.1,
    f2NonCoord_skew, f2NonCoord_rank_and_diag.2.2, f2NonCoord_not_coordinate⟩

end Cslib.Combinatorics.SingerAndSubspaceExtremal
