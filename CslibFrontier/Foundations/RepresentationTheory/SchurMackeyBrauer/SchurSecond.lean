/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.RepresentationTheory.SchurMackeyBrauer.SchurFirst

import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Schur's Second Orthogonality, Class-Function Expansion, and Character Determination

Develops the finite-group conjugacy-class partition, multiplicity decomposition inside a
`CompleteIrrepSystem`, Burnside's sum-of-squares law `∑ d_i ^ 2 = |G|`, linear independence and
Fourier expansion of class functions, equality of the number of irreducibles and conjugacy classes,
Schur's column orthogonality relations, and characteristic-zero character determination.

## Main definitions

* `Cslib.RepresentationTheory.CharactersAndMackey.conjClassFinset`,
  `Cslib.RepresentationTheory.CharactersAndMackey.conjClassesFinset`,
  `Cslib.RepresentationTheory.CharactersAndMackey.conjClassesEquivFinset`: finite-set models of
  conjugacy classes and their equivalence with Mathlib's `ConjClasses G`.

## Main results

* `Cslib.RepresentationTheory.CharactersAndMackey.exists_mult_decomp_in_system`: isotypic
  multiplicity decomposition of any finite-dimensional representation in a `CompleteIrrepSystem`.
* `Cslib.RepresentationTheory.CharactersAndMackey.schur_second_orthogonality_and_class_functions`:
  `∑ d_i ^ 2 = |G|`, `r = Nat.card (ConjClasses G)`, column orthogonality, linear independence of
  irreducible characters, and Fourier expansion of arbitrary class functions.
* `CharactersAndMackey.nonempty_equiv_iff_character_eq_and_isIrreducible_iff`:
  character-zero isomorphism determination by characters and irreducibility via `⟨χ_ρ, χ_ρ⟩ = 1`.

## Implementation notes

* All proofs remain strictly `Real`- and `Complex`-free (`assert_not_exists Real`,
  `assert_not_exists Complex`).
* `schur_second_orthogonality_and_class_functions` is structured into modular, reusable steps:
  regular-representation degree sum, linear independence, central-operator Fourier expansion,
  class-function dimension count, and column orthogonality via class-indicator expansion.

## References

* I. Schur, *Neue Begründung der Theorie der Gruppencharaktere*, Sitzungsber. Preuss. Akad.
  Wiss. Berlin (1905)
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.RepresentationTheory.CharactersAndMackey

open scoped BigOperators

universe u v w

/-! ### Conjugacy-class finsets and orbit-stabilizer identities -/

section ConjugacyClasses

variable {G : Type v} [Group G] [Fintype G] [DecidableEq G]

/-- The conjugacy class of `g : G` as a `Finset G`. -/
@[expose] def conjClassFinset (g : G) : Finset G :=
  Finset.univ.image fun x : G => x * g * x⁻¹

/-- The finset of all conjugacy classes of `G`. -/
@[expose] def conjClassesFinset (G : Type v) [Group G] [Fintype G] [DecidableEq G] :
    Finset (Finset G) :=
  Finset.univ.image conjClassFinset

/-- Orbit-stabilizer identity for conjugation: `|C_G(h)| * |Cl(h)| = |G|`. -/
private theorem card_centralizer_mul_card_conjClass (h : G) :
    (Finset.univ.filter fun x : G => x * h = h * x).card * (conjClassFinset h).card =
      Fintype.card G := by
  let C : Finset G := Finset.univ.filter fun x : G => x * h = h * x
  let f : G → G := fun x => x * h * x⁻¹
  have hfib : ∀ y ∈ conjClassFinset h, (Finset.univ.filter fun x : G => f x = y).card = C.card := by
    intro y hy
    obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.card_bij (fun x _ => x₀⁻¹ * x) ?_ ?_ ?_
    · intro x hx
      have hfx : x * h * x⁻¹ = x₀ * h * x₀⁻¹ := (Finset.mem_filter.mp hx).right
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      calc (x₀⁻¹ * x) * h = x₀⁻¹ * (x * h * x⁻¹) * x := by group
        _ = x₀⁻¹ * (x₀ * h * x₀⁻¹) * x := by rw [hfx]
        _ = h * (x₀⁻¹ * x) := by group
    · intro x₁ _ x₂ _ heq
      exact mul_left_cancel heq
    · intro c hc
      have hch : c * h = h * c := (Finset.mem_filter.mp hc).right
      refine ⟨x₀ * c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by group⟩
      dsimp only [f]
      calc (x₀ * c) * h * (x₀ * c)⁻¹ = x₀ * (c * h) * (c⁻¹ * x₀⁻¹) := by group
        _ = x₀ * (h * c) * (c⁻¹ * x₀⁻¹) := by rw [hch]
        _ = x₀ * h * x₀⁻¹ := by group
  have hpart := Finset.card_eq_sum_card_image f (Finset.univ : Finset G)
  rw [Finset.card_univ] at hpart
  have hsum : (∑ y ∈ conjClassFinset h, (Finset.univ.filter fun x : G => f x = y).card) =
      C.card * (conjClassFinset h).card := by
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  exact hsum.symm.trans hpart.symm

/-- Membership in `conjClassFinset h` is equivalent to `IsConj g h`. -/
theorem mem_conjClassFinset_iff_isConj (g h : G) :
    g ∈ conjClassFinset h ↔ IsConj g h := by
  simp only [conjClassFinset, Finset.mem_image, Finset.mem_univ, true_and, isConj_iff]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x⁻¹, by group⟩
  · rintro ⟨x, hx⟩
    refine ⟨x⁻¹, ?_⟩
    rw [← hx]
    group

/-- Two conjugacy-class finsets coincide iff their representatives are conjugate. -/
theorem conjClassFinset_eq_iff_isConj (g h : G) :
    conjClassFinset g = conjClassFinset h ↔ IsConj g h := by
  constructor
  · intro heq
    have hg : g ∈ conjClassFinset g :=
      Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, by simp⟩
    rw [heq] at hg
    exact (mem_conjClassFinset_iff_isConj g h).mp hg
  · intro hconj
    ext y
    rw [mem_conjClassFinset_iff_isConj, mem_conjClassFinset_iff_isConj]
    exact ⟨fun hy => hy.trans hconj, fun hy => hy.trans hconj.symm⟩

/-- Conjugate elements have equicardinal centralizers. -/
private theorem card_centralizer_eq_of_isConj {g h : G} (hconj : IsConj g h) :
    (Finset.univ.filter fun x : G => x * g = g * x).card =
      (Finset.univ.filter fun x : G => x * h = h * x).card := by
  obtain ⟨u, hu⟩ := isConj_iff.mp hconj
  refine Finset.card_bij (fun x _ => u * x * u⁻¹) ?_ ?_ ?_
  · intro x hx
    have hxg : x * g = g * x := (Finset.mem_filter.mp hx).right
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← hu]
    calc (u * x * u⁻¹) * (u * g * u⁻¹) = u * (x * g) * u⁻¹ := by group
      _ = u * (g * x) * u⁻¹ := by rw [hxg]
      _ = (u * g * u⁻¹) * (u * x * u⁻¹) := by group
  · intro x₁ _ x₂ _ heq
    exact mul_left_cancel (mul_right_cancel heq)
  · intro y hy
    have hyh : y * h = h * y := (Finset.mem_filter.mp hy).right
    refine ⟨u⁻¹ * y * u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by group⟩
    have hg : g = u⁻¹ * h * u := by
      rw [← hu]
      group
    calc (u⁻¹ * y * u) * g = u⁻¹ * (y * h) * u := by
          rw [hg]
          group
      _ = u⁻¹ * (h * y) * u := by rw [hyh]
      _ = g * (u⁻¹ * y * u) := by
          rw [hg]
          group

/-- As sets, `conjClassFinset g` equals `(ConjClasses.mk g).carrier`. -/
theorem conjClassFinset_coe_eq_carrier (g : G) :
    (conjClassFinset g : Set G) = (ConjClasses.mk g).carrier := by
  ext x
  rw [Finset.mem_coe, mem_conjClassFinset_iff_isConj, ConjClasses.mem_carrier_iff_mk_eq,
    ConjClasses.mk_eq_mk_iff_isConj]

/-- `Nat.card` of a conjugacy class carrier equals `(conjClassFinset g).card`. -/
theorem natCard_conjClass_carrier (g : G) :
    Nat.card (ConjClasses.mk g).carrier = (conjClassFinset g).card := by
  rw [← conjClassFinset_coe_eq_carrier g, Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- Equivalence between `ConjClasses G` and `conjClassesFinset G`. -/
noncomputable def conjClassesEquivFinset (G : Type v) [Group G] [Fintype G]
    [DecidableEq G] : ConjClasses G ≃ conjClassesFinset G :=
  Equiv.ofBijective
    (Quotient.lift
      (fun g : G => (⟨conjClassFinset g, Finset.mem_image.mpr ⟨g, Finset.mem_univ g, rfl⟩⟩ :
        conjClassesFinset G))
      fun _ _ hab => Subtype.ext ((conjClassFinset_eq_iff_isConj _ _).mpr hab))
    ⟨by
        intro c₁ c₂ heq
        obtain ⟨g₁, rfl⟩ := ConjClasses.exists_rep c₁
        obtain ⟨g₂, rfl⟩ := ConjClasses.exists_rep c₂
        exact ConjClasses.mk_eq_mk_iff_isConj.mpr
          ((conjClassFinset_eq_iff_isConj _ _).mp (congrArg Subtype.val heq)),
     by
        rintro ⟨C, hC⟩
        obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hC
        exact ⟨ConjClasses.mk g, rfl⟩⟩

/-- Evaluation of `conjClassesEquivFinset` on a conjugacy class `ConjClasses.mk g`. -/
@[simp] theorem conjClassesEquivFinset_mk (g : G) :
    (conjClassesEquivFinset G (ConjClasses.mk g)).val = conjClassFinset g := by
  rfl

/-- `Nat.card (ConjClasses G)` equals `(conjClassesFinset G).card`. -/
private theorem natCard_conjClasses (G : Type v) [Group G] [Fintype G] [DecidableEq G] :
    Nat.card (ConjClasses G) = (conjClassesFinset G).card := by
  rw [Nat.card_congr (conjClassesEquivFinset G), Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Any sum over a finite group partitions into sums over its conjugacy classes. -/
theorem sum_univ_eq_sum_conjClassesFinset {M : Type*} [AddCommMonoid M] (f : G → M) :
    ∑ g : G, f g = ∑ C : conjClassesFinset G, ∑ g ∈ C.val, f g := by
  let repOf (C : conjClassesFinset G) : G := (Finset.mem_image.mp C.property).choose
  have hrep_eq : ∀ C : conjClassesFinset G, conjClassFinset (repOf C) = C.val :=
    fun C => (Finset.mem_image.mp C.property).choose_spec.right
  have hbi : (Finset.univ : Finset G) =
      (Finset.univ : Finset (conjClassesFinset G)).biUnion fun C => C.val := by
    ext z
    simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, true_iff]
    exact ⟨⟨conjClassFinset z, Finset.mem_image.mpr ⟨z, Finset.mem_univ z, rfl⟩⟩,
      Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, by simp⟩⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (conjClassesFinset G)))
      (fun C : conjClassesFinset G => C.val) := by
    intro A _ B _ hAB
    change Disjoint A.val B.val
    rw [Finset.disjoint_left]
    intro z hzA hzB
    apply hAB
    apply Subtype.ext
    rw [← hrep_eq A, ← hrep_eq B, conjClassFinset_eq_iff_isConj]
    rw [← hrep_eq A, mem_conjClassFinset_iff_isConj] at hzA
    rw [← hrep_eq B, mem_conjClassFinset_iff_isConj] at hzB
    exact hzA.symm.trans hzB
  conv_lhs => rw [hbi]
  exact Finset.sum_biUnion hdisj

end ConjugacyClasses

/-! ### Irreducible character orthogonality and isotypic multiplicity decomposition -/

section IrredMultiplicity

variable {K : Type u} {G : Type v} {V V₁ V₂ : Type*}
  [Field K] [Group G]
  [AddCommGroup V] [Module K V]
  [AddCommGroup V₁] [Module K V₁]
  [AddCommGroup V₂] [Module K V₂]

/-- The intertwiner space between non-isomorphic irreducibles has dimension `0`. -/
theorem finrank_intertwiner_irred_noniso
    {ρ₁ : Representation K G V₁} {ρ₂ : Representation K G V₂}
    (h₁ : Representation.IsIrreducible ρ₁) (h₂ : Representation.IsIrreducible ρ₂)
    (hnon : ¬ Nonempty (ρ₁.Equiv ρ₂)) :
    Module.finrank K (Representation.IntertwiningMap ρ₁ ρ₂) = 0 := by
  have hsub : Subsingleton (Representation.IntertwiningMap ρ₁ ρ₂) := by
    refine ⟨fun T₁ T₂ => ?_⟩
    have h0 : T₁ - T₂ = 0 := by
      rcases schur_intertwiner_zero_or_bijective h₁ h₂ (T₁ - T₂) with h0 | hbij
      · exact h0
      · exact absurd
          (nonempty_equiv_iff.mpr ⟨LinearEquiv.ofBijective (T₁ - T₂).toLinearMap hbij,
            intertwiner_map_act (T₁ - T₂)⟩) hnon
    exact sub_eq_zero.mp h0
  exact Module.finrank_zero_of_subsingleton

/-- The intertwiner space between isomorphic irreducibles over an algebraically closed field has
dimension `1`. -/
theorem finrank_intertwiner_irred_iso [IsAlgClosed K] [FiniteDimensional K V₁]
    {ρ₁ : Representation K G V₁} {ρ₂ : Representation K G V₂}
    (h₁ : Representation.IsIrreducible ρ₁) (hiso : Nonempty (ρ₁.Equiv ρ₂)) :
    Module.finrank K (Representation.IntertwiningMap ρ₁ ρ₂) = 1 := by
  rw [(intertwinerCongrEquiv (.refl ρ₁) (Classical.choice hiso)).symm.finrank_eq]
  exact finrank_intertwiner_irred_self h₁

/-- An irreducible character over an algebraically closed field has self inner product `1`. -/
theorem charInner_irred_self [IsAlgClosed K] [Fintype G] (hcard : (Fintype.card G : K) ≠ 0)
    [FiniteDimensional K V] {ρ : Representation K G V} (hρ : Representation.IsIrreducible ρ) :
    charInner ρ.character ρ.character = 1 := by
  rw [← finrank_intertwiningMap_eq_charInner hcard ρ ρ,
    finrank_intertwiner_irred_self hρ, Nat.cast_one]

/-- Non-isomorphic irreducible characters have inner product `0`. -/
private theorem charInner_irred_noniso [Fintype G] (hcard : (Fintype.card G : K) ≠ 0)
    [FiniteDimensional K V₁] [FiniteDimensional K V₂]
    {ρ₁ : Representation K G V₁} {ρ₂ : Representation K G V₂}
    (h₁ : Representation.IsIrreducible ρ₁) (h₂ : Representation.IsIrreducible ρ₂)
    (hnon : ¬ Nonempty (ρ₁.Equiv ρ₂)) :
    charInner ρ₁.character ρ₂.character = 0 := by
  rw [← finrank_intertwiningMap_eq_charInner hcard ρ₁ ρ₂,
    finrank_intertwiner_irred_noniso h₁ h₂ hnon, Nat.cast_zero]

/-- The dimension of an irreducible representation is nonzero in `K` whenever `(|G| : K) ≠ 0`. -/
theorem irred_finrank_ne_zero [IsAlgClosed K] [Fintype G] (hcard : (Fintype.card G : K) ≠ 0)
    [FiniteDimensional K V] {ρ : Representation K G V} (hρ : Representation.IsIrreducible ρ) :
    (Module.finrank K V : K) ≠ 0 := by
  let b := Module.finBasis K V
  exact (schur_matrix_coeff_and_first_orthogonality hcard ρ ρ hρ hρ b b).left

/-- Every finite-dimensional representation decomposes into isotypic components indexed by a
`CompleteIrrepSystem`, with multiplicities given by `finrank (IntertwiningMap ρ (S.rep i))`. -/
theorem exists_mult_decomp_in_system [IsAlgClosed K] [Fintype G] (hcard : (Fintype.card G : K) ≠ 0)
    [FiniteDimensional K V] {r : ℕ} {d : Fin r → ℕ} (S : CompleteIrrepSystem K G r d)
    (ρ : Representation K G V) :
    ∃ (mult : Fin r → ℕ),
      (∀ i : Fin r, mult i = Module.finrank K (Representation.IntertwiningMap ρ (S.rep i))) ∧
      Nonempty (ρ.Equiv (piGroupRep fun i : Fin r =>
        piGroupRep fun _ : Fin (mult i) => S.rep i)) ∧
      Module.finrank K V = ∑ i : Fin r, mult i * d i ∧
      ∀ g : G, ρ.character g = ∑ i : Fin r, (mult i : K) * (S.rep i).character g := by
  -- Decompose `ρ` into irreducibles and map each summand to its unique class in `S`.
  obtain ⟨m, d', σ, hσ_irred, hiso_m⟩ :=
    exists_fin_irred_decomposition hcard (Module.finrank K V) ρ rfl
  have hex_i : ∀ j : Fin m, ∃ i : Fin r, Nonempty ((σ j).Equiv (S.rep i)) :=
    fun j => S.complete (σ j) (hσ_irred j)
  let idx : Fin m → Fin r := fun j => (hex_i j).choose
  have hidx_iso : ∀ j : Fin m, Nonempty ((σ j).Equiv (S.rep (idx j))) :=
    fun j => (hex_i j).choose_spec
  let fib (i : Fin r) : Finset (Fin m) := Finset.univ.filter fun j => idx j = i
  let mult (i : Fin r) : ℕ := (fib i).card
  -- Compute each multiplicity via `IntertwiningMap` dimension.
  have hmult_eq : ∀ i : Fin r,
      mult i = Module.finrank K (Representation.IntertwiningMap ρ (S.rep i)) := by
    intro i
    have : ∀ j : Fin m, FiniteDimensional K (Representation.IntertwiningMap (σ j) (S.rep i)) :=
      fun j => finiteDimensional_intertwiningMap (σ j) (S.rep i)
    rw [(intertwinerCongrEquiv (Classical.choice hiso_m) (.refl (S.rep i))).finrank_eq,
      (intertwinerPiLeftEquiv σ (S.rep i)).finrank_eq, Module.finrank_pi_fintype]
    have hterm : ∀ j : Fin m,
        Module.finrank K (Representation.IntertwiningMap (σ j) (S.rep i)) =
          if idx j = i then 1 else 0 := by
      intro j
      by_cases hji : idx j = i
      · rw [ite_eq_left hji]
        exact finrank_intertwiner_irred_iso (hσ_irred j) (hji ▸ hidx_iso j)
      · rw [ite_eq_right hji]
        refine finrank_intertwiner_irred_noniso (hσ_irred j) (S.irred i) fun hiso => ?_
        exact S.pairwise_noniso (idx j) i hji
          ((hidx_iso j).elim fun φ₁ => hiso.elim fun φ₂ => ⟨φ₁.symm.trans φ₂⟩)
    simp_rw [hterm]
    rw [Finset.sum_boole, Nat.cast_id]
  -- Group summands by their fiber `fib i` to assemble the isotypic equivalence.
  let eFib (i : Fin r) : Fin (mult i) ≃ fib i :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (fib i))).symm
  let eIso_j (j : Fin m) : (Fin (d' j) → K) ≃ₗ[K] (Fin (d (idx j)) → K) :=
    (Classical.choice (hidx_iso j)).toLinearEquiv
  have heIso_j (j : Fin m) :
      ∀ g v, eIso_j j ((σ j) g v) = (S.rep (idx j)) g (eIso_j j v) :=
    fun g v => LinearMap.congr_fun ((Classical.choice (hidx_iso j)).isIntertwining' g) v
  have hidx_eFib : ∀ (i : Fin r) (k : Fin (mult i)), idx (eFib i k).val = i :=
    fun i k => (Finset.mem_filter.mp (eFib i k).property).right
  let eSigma : (∀ j : Fin m, Fin (d' j) → K) ≃ₗ[K]
      (∀ i : Fin r, Fin (mult i) → (Fin (d i) → K)) :=
    { toFun := fun f i k =>
        finCastLinearEquiv K (congrArg d (hidx_eFib i k)) (eIso_j (eFib i k).val (f (eFib i k).val))
      invFun := fun g j =>
        let hj_mem : j ∈ fib (idx j) := Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩
        (eIso_j j).symm (g (idx j) ((eFib (idx j)).symm ⟨j, hj_mem⟩))
      map_add' := fun f₁ f₂ => by
        funext i k a
        simp [finCastLinearEquiv, map_add]
      map_smul' := fun c f => by
        funext i k a
        simp [finCastLinearEquiv, map_smul]
      left_inv := fun f => by
        funext j
        dsimp only
        have hj_mem : j ∈ fib (idx j) := Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩
        have hback : eFib (idx j) ((eFib (idx j)).symm ⟨j, hj_mem⟩) = ⟨j, hj_mem⟩ :=
          (eFib (idx j)).apply_symm_apply ⟨j, hj_mem⟩
        have hval : (eFib (idx j) ((eFib (idx j)).symm ⟨j, hj_mem⟩)).val = j :=
          congrArg Subtype.val hback
        have hcast_eq : finCastLinearEquiv K (congrArg d (hidx_eFib (idx j)
            ((eFib (idx j)).symm ⟨j, hj_mem⟩)))
            (eIso_j (eFib (idx j) ((eFib (idx j)).symm ⟨j, hj_mem⟩)).val
              (f (eFib (idx j) ((eFib (idx j)).symm ⟨j, hj_mem⟩)).val)) = eIso_j j (f j) := by
          generalize hidx_eFib (idx j) ((eFib (idx j)).symm ⟨j, hj_mem⟩) = hp
          revert hp
          rw [hval]
          intro _
          funext a
          rfl
        rw [hcast_eq, LinearEquiv.symm_apply_apply]
      right_inv := fun g => by
        funext i k
        dsimp only
        have hidx_eq : idx (eFib i k).val = i := hidx_eFib i k
        rw [LinearEquiv.apply_symm_apply]
        have hstep : ∀ (i' : Fin r) (h : i' = i) (hm : (eFib i k).val ∈ fib i'),
            finCastLinearEquiv K (congrArg d h)
              (g i' ((eFib i').symm ⟨(eFib i k).val, hm⟩)) = g i k := by
          intro i' h hm
          cases h
          have he : (⟨(eFib i k).val, hm⟩ : fib i) = eFib i k := Subtype.ext rfl
          rw [he, Equiv.symm_apply_apply]
          funext a
          rfl
        exact hstep (idx (eFib i k).val) hidx_eq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩) }
  have hiso_sigma : Nonempty ((piGroupRep σ).Equiv
      (piGroupRep fun i : Fin r => piGroupRep fun _ : Fin (mult i) => S.rep i)) := by
    refine nonempty_equiv_iff.mpr ⟨eSigma, fun g f => ?_⟩
    funext i k
    dsimp only [eSigma, piGroupRep]
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [heIso_j]
    have hact_cast : ∀ (i' : Fin r) (h : i' = i) (v : Fin (d i') → K),
        finCastLinearEquiv K (congrArg d h) ((S.rep i') g v) =
          (S.rep i) g (finCastLinearEquiv K (congrArg d h) v) := by
      intro i' h v
      cases h
      rfl
    exact hact_cast (idx (eFib i k).val) (hidx_eFib i k) _
  have hiso_full : Nonempty (ρ.Equiv
      (piGroupRep fun i : Fin r => piGroupRep fun _ : Fin (mult i) => S.rep i)) :=
    hiso_m.elim fun φ₁ => hiso_sigma.elim fun φ₂ => ⟨φ₁.trans φ₂⟩
  -- Deduce dimension and character formulas from the isotypic isomorphism.
  have hdim : Module.finrank K V = ∑ i : Fin r, mult i * d i := by
    obtain ⟨eFull⟩ := hiso_full
    rw [eFull.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Module.finrank_pi_fintype]
    simp [Fintype.card_fin]
  have hchar : ∀ g : G, ρ.character g = ∑ i : Fin r, (mult i : K) * (S.rep i).character g := by
    intro g
    rw [character_eq_of_equiv hiso_full g, character_pi]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [character_pi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact ⟨mult, hmult_eq, hiso_full, hdim, hchar⟩

private theorem charInner_sum_mul_irred [IsAlgClosed K] [Fintype G]
    (hcard : (Fintype.card G : K) ≠ 0) {r : ℕ} {d : Fin r → ℕ}
    (S : CompleteIrrepSystem K G r d) (c : Fin r → K) (i : Fin r) :
    (Fintype.card G : K)⁻¹ * ∑ g : G,
        (∑ j : Fin r, c j * (S.rep j).character g) * (S.rep i).character g⁻¹ = c i := by
  calc (Fintype.card G : K)⁻¹ * ∑ g : G,
        (∑ j : Fin r, c j * (S.rep j).character g) * (S.rep i).character g⁻¹
      = ∑ j : Fin r, c j * charInner (S.rep j).character (S.rep i).character := by
          sum_ring [charInner]
    _ = c i := by
          rw [Finset.sum_eq_single i]
          · rw [charInner_irred_self hcard (S.irred i), mul_one]
          · intro j _ hji
            rw [charInner_irred_noniso hcard (S.irred j) (S.irred i) (S.pairwise_noniso j i hji),
              mul_zero]
          · intro hnot
            exact absurd (Finset.mem_univ i) hnot

end IrredMultiplicity

/-! ### Schur's second orthogonality, class-function expansion, and character determination -/

section SchurSecond

variable {K : Type u} {G : Type v} [Field K] [Group G] [Fintype G]

/-- Fourier expansion of class functions in the irreducible characters of a `CompleteIrrepSystem`,
proved via central group-algebra operators `∑ g, f'(g⁻¹) • ρ(g)`. -/
private theorem classFun_fourier_expansion [IsAlgClosed K] (hcard : (Fintype.card G : K) ≠ 0)
    {r : ℕ} {d : Fin r → ℕ} (S : CompleteIrrepSystem K G r d)
    (hd_ne : ∀ i : Fin r, (d i : K) ≠ 0)
    (mult_reg : Fin r → ℕ)
    (hiso_reg : Nonempty ((regRepFun K G).Equiv
      (piGroupRep fun i : Fin r => piGroupRep fun _ : Fin (mult_reg i) => S.rep i)))
    (f : G → K) (hf : ∀ x g : G, f (x * g * x⁻¹) = f g) (g : G) :
    f g = ∑ i : Fin r, charInner f (S.rep i).character * (S.rep i).character g := by
  let instDecEqG := Classical.decEq G
  let f' : G → K := fun g =>
    f g - ∑ i : Fin r, charInner f (S.rep i).character * (S.rep i).character g
  have hf'_class : ∀ x g : G, f' (x * g * x⁻¹) = f' g := by
    intro x g
    dsimp only [f']
    rw [hf x g]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Representation.char_conj]
  have hf'_orth : ∀ i : Fin r, charInner f' (S.rep i).character = 0 := by
    intro i
    have hrhs := charInner_sum_mul_irred hcard S (fun j => charInner f (S.rep j).character) i
    rw [← sub_self (charInner f (S.rep i).character)]
    nth_rw 2 [← hrhs]
    sum_ring [charInner, f']
  -- The central operator `∑ g, f' g⁻¹ • (S.rep i) g` vanishes on every irreducible `S.rep i`.
  have hz_zero_irred : ∀ i : Fin r, (∑ g : G, f' g⁻¹ • (S.rep i) g) = 0 := by
    intro i
    let Z : Representation.IntertwiningMap (S.rep i) (S.rep i) :=
      (∑ g : G, f' g⁻¹ • (S.rep i) g).intertwiningMap_of_isIntertwiningMap (S.rep i) (S.rep i)
        fun h v => by
          simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
          let eConj : G ≃ G := (Equiv.mulLeft h).trans (Equiv.mulRight h⁻¹)
          refine (Fintype.sum_equiv eConj _ _ fun g => ?_).symm
          change f' g⁻¹ • (S.rep i) h ((S.rep i) g v) =
            f' (h * g * h⁻¹)⁻¹ • (S.rep i) (h * g * h⁻¹) ((S.rep i) h v)
          have hinv : (h * g * h⁻¹)⁻¹ = h * g⁻¹ * h⁻¹ := by group
          have hmul : h * g * h⁻¹ * h = h * g := by group
          have hact : (S.rep i) (h * g * h⁻¹) ((S.rep i) h v) =
              (S.rep i) h ((S.rep i) g v) := by
            rw [← mul_apply_eq_comp, ← map_mul, hmul, map_mul, mul_apply_eq_comp]
          rw [hinv, hf'_class h g⁻¹, hact]
    obtain ⟨c, hc⟩ := schur_end_eq_smul_id (S.irred i) Z
    have htr := congrArg (LinearMap.trace K (Fin (d i) → K)) hc
    change (LinearMap.trace K (Fin (d i) → K) (∑ g : G, f' g⁻¹ • (S.rep i) g)) = _ at htr
    rw [map_sum, map_smul, LinearMap.trace_id, Module.finrank_pi, Fintype.card_fin,
      smul_eq_mul] at htr
    have hlhs : (∑ g : G, LinearMap.trace K (Fin (d i) → K) (f' g⁻¹ • (S.rep i) g)) = 0 := by
      simp_rw [map_smul, smul_eq_mul]
      have heq : (∑ g : G, f' g⁻¹ * (S.rep i).character g) =
          (Fintype.card G : K) * charInner f' (S.rep i).character := by
        dsimp only [charInner]
        rw [mul_inv_cancel_left₀ hcard]
        refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g => ?_
        simp only [Equiv.inv_apply, inv_inv]
      change (∑ g : G, f' g⁻¹ * (S.rep i).character g) = 0
      rw [heq, hf'_orth i, mul_zero]
    rw [hlhs] at htr
    have hc0 : c = 0 := (mul_eq_zero.mp htr.symm).resolve_right (hd_ne i)
    rw [hc0, zero_smul] at hc
    exact hc
  -- Transporting along `regRepFun K G ≃ ∏ S.rep i` forces `∑ g, f' g⁻¹ • regRepFun g = 0`.
  have hz_zero_reg : (∑ g : G, f' g⁻¹ • (regRepFun K G) g) = 0 := by
    obtain ⟨eReg, heReg⟩ := nonempty_equiv_iff.mp hiso_reg
    apply LinearMap.ext
    intro v
    funext x
    have h0_pi : (∑ g : G, f' g⁻¹ • (piGroupRep fun i : Fin r =>
        piGroupRep fun _ : Fin (mult_reg i) => S.rep i) g) (eReg v) = 0 := by
      funext i k
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
        Pi.zero_apply]
      change (∑ g : G, f' g⁻¹ • (S.rep i) g (eReg v i k)) = 0
      have hstep := LinearMap.congr_fun (hz_zero_irred i) (eReg v i k)
      simpa only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply] using hstep
    have hcomm : eReg ((∑ g : G, f' g⁻¹ • (regRepFun K G) g) v) = 0 := by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
      rw [← h0_pi]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply]
      exact Finset.sum_congr rfl fun g _ => by rw [heReg]
    have hv0 : (∑ g : G, f' g⁻¹ • (regRepFun K G) g) v = 0 :=
      eReg.injective (hcomm.trans (map_zero eReg).symm)
    exact congrFun hv0 x
  -- Evaluating on `Pi.single 1 1` at `g⁻¹` gives `f' g = 0`.
  have h1 := congrFun (LinearMap.congr_fun hz_zero_reg (Pi.single 1 1)) g⁻¹
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at h1
  change (∑ x : G, f' x⁻¹ * (Pi.single (1 : G) (1 : K) : G → K) (x⁻¹ * g⁻¹)) = 0 at h1
  rw [Finset.sum_eq_single g⁻¹] at h1
  · simp only [inv_inv, mul_inv_cancel, Pi.single_eq_same, mul_one] at h1
    exact sub_eq_zero.mp h1
  · intro x _ hxg
    have hne : x⁻¹ * g⁻¹ ≠ 1 := fun h => hxg (inv_mul_eq_one.mp h)
    simp [Pi.single_eq_of_ne hne]
  · intro hnot
    exact absurd (Finset.mem_univ g⁻¹) hnot

/-- The number of irreducibles in a `CompleteIrrepSystem` equals `(conjClassesFinset G).card`,
by comparing two bases of the space of class functions. -/
private theorem card_completeIrrepSystem_eq_conjClassesFinset [DecidableEq G]
    {r : ℕ} {d : Fin r → ℕ} (S : CompleteIrrepSystem K G r d)
    (hlin_ind : LinearIndependent K (fun i : Fin r => (S.rep i).character))
    (hfourier : ∀ f : G → K, (∀ x g : G, f (x * g * x⁻¹) = f g) →
      ∀ g : G, f g = ∑ i : Fin r, charInner f (S.rep i).character * (S.rep i).character g) :
    r = (conjClassesFinset G).card := by
  let ClassFun : Submodule K (G → K) :=
    { carrier := {f : G → K | ∀ x g : G, f (x * g * x⁻¹) = f g}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun {a b} ha hb x g => by simp [ha x g, hb x g]
      smul_mem' := fun c {a} ha x g => by simp [ha x g] }
  -- Basis 1: the `r` irreducible characters.
  have hfin_class_r : Module.finrank K ClassFun = r := by
    let bChar : Fin r → ClassFun := fun i =>
      ⟨(S.rep i).character, fun x g => Representation.char_conj (S.rep i) g x⟩
    have hb_ind : LinearIndependent K bChar := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hc' : ∑ i : Fin r, c i • (S.rep i).character = 0 := by
        simpa [bChar] using congrArg Subtype.val hc
      exact Fintype.linearIndependent_iff.mp hlin_ind c hc'
    have hb_span : Submodule.span K (Set.range bChar) = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro f
      have hf_eq : f = ∑ i : Fin r, charInner f.val (S.rep i).character • bChar i := by
        apply Subtype.ext
        funext g
        simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, bChar]
        exact hfourier f.val f.property g
      rw [hf_eq]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [Module.finrank_eq_card_basis (Module.Basis.mk hb_ind hb_span.ge), Fintype.card_fin]
  -- Basis 2: indicator functions of conjugacy classes.
  have hfin_class_cl : Module.finrank K ClassFun = (conjClassesFinset G).card := by
    let bCl : conjClassesFinset G → ClassFun := fun C =>
      ⟨fun g => if g ∈ C.val then 1 else 0, fun x g => by
        obtain ⟨h, _, hC⟩ := Finset.mem_image.mp C.property
        have hiff : x * g * x⁻¹ ∈ C.val ↔ g ∈ C.val := by
          rw [← hC, mem_conjClassFinset_iff_isConj, mem_conjClassFinset_iff_isConj]
          exact ⟨fun hc => (isConj_iff.mpr ⟨x, rfl⟩).trans hc,
            fun hc => (isConj_iff.mpr ⟨x⁻¹, by group⟩).trans hc⟩
        dsimp only
        by_cases hg : g ∈ C.val
        · rw [ite_eq_left (hiff.mpr hg), ite_eq_left hg]
        · rw [ite_eq_right (mt hiff.mp hg), ite_eq_right hg]⟩
    have hb_ind : LinearIndependent K bCl := by
      rw [Fintype.linearIndependent_iff]
      intro c hc C
      obtain ⟨h, _, hC⟩ := Finset.mem_image.mp C.property
      have hhC : h ∈ C.val := by
        rw [← hC]
        exact Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, by simp⟩
      have heval := congrFun (congrArg Subtype.val hc) h
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply] at heval
      rw [Finset.sum_eq_single C] at heval
      · simpa [bCl, hhC] using heval
      · intro C' _ hne
        obtain ⟨h', _, hC'⟩ := Finset.mem_image.mp C'.property
        have hnot : h ∉ C'.val := by
          intro hmem
          apply hne
          apply Subtype.ext
          rw [← hC, ← hC', conjClassFinset_eq_iff_isConj]
          exact ((mem_conjClassFinset_iff_isConj h h').mp (hC' ▸ hmem)).symm
        simp [bCl, hnot]
      · intro hnot
        exact absurd (Finset.mem_univ C) hnot
    have hb_span : Submodule.span K (Set.range bCl) = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro f
      let coeff (C : conjClassesFinset G) : K :=
        f.val (Finset.mem_image.mp C.property).choose
      have hf_eq : f = ∑ C : conjClassesFinset G, coeff C • bCl C := by
        apply Subtype.ext
        funext g
        simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, bCl]
        let Cg : conjClassesFinset G :=
          ⟨conjClassFinset g, Finset.mem_image.mpr ⟨g, Finset.mem_univ g, rfl⟩⟩
        rw [Finset.sum_eq_single Cg]
        · have hgCg : g ∈ Cg.val := Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, by simp⟩
          simp only [hgCg, ↓reduceIte, mul_one]
          have hchoose : conjClassFinset (Finset.mem_image.mp Cg.property).choose =
              conjClassFinset g :=
            (Finset.mem_image.mp Cg.property).choose_spec.right
          obtain ⟨u, hu⟩ := isConj_iff.mp ((conjClassFinset_eq_iff_isConj _ _).mp hchoose)
          rw [← hu, f.property]
        · intro C' _ hne
          obtain ⟨h', _, hC'⟩ := Finset.mem_image.mp C'.property
          have hnot : g ∉ C'.val := by
            intro hmem
            apply hne
            apply Subtype.ext
            rw [← hC']
            exact (conjClassFinset_eq_iff_isConj _ _).mpr
              ((mem_conjClassFinset_iff_isConj g h').mp (hC' ▸ hmem)).symm
          simp [hnot]
        · intro hnot
          exact absurd (Finset.mem_univ Cg) hnot
      rw [hf_eq]
      exact Submodule.sum_mem _ fun C _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨C, rfl⟩)
    rw [Module.finrank_eq_card_basis (Module.Basis.mk hb_ind hb_span.ge), Fintype.card_coe]
  exact hfin_class_r.symm.trans hfin_class_cl

/-- Column orthogonality of irreducible characters via Fourier expansion of conjugacy-class
indicator functions. -/
private theorem schur_column_orthogonality [DecidableEq G] (hcard : (Fintype.card G : K) ≠ 0)
    {r : ℕ} {d : Fin r → ℕ} (S : CompleteIrrepSystem K G r d)
    (hfourier : ∀ f : G → K, (∀ x g : G, f (x * g * x⁻¹) = f g) →
      ∀ g : G, f g = ∑ i : Fin r, charInner f (S.rep i).character * (S.rep i).character g)
    (g h : G) :
    (IsConj g h →
      ∑ i : Fin r, (S.rep i).character g * (S.rep i).character h⁻¹ =
        ((Finset.univ.filter fun x : G => x * g = g * x).card : K)) ∧
    (¬ IsConj g h →
      ∑ i : Fin r, (S.rep i).character g * (S.rep i).character h⁻¹ = 0) := by
  let ind_h : G → K := fun y => if y ∈ conjClassFinset h then 1 else 0
  have hind_class : ∀ x y : G, ind_h (x * y * x⁻¹) = ind_h y := by
    intro x y
    dsimp only [ind_h]
    have hiff : x * y * x⁻¹ ∈ conjClassFinset h ↔ y ∈ conjClassFinset h := by
      rw [mem_conjClassFinset_iff_isConj, mem_conjClassFinset_iff_isConj]
      exact ⟨fun hc => (isConj_iff.mpr ⟨x, rfl⟩).trans hc,
        fun hc => (isConj_iff.mpr ⟨x⁻¹, by group⟩).trans hc⟩
    by_cases hy : y ∈ conjClassFinset h
    · rw [ite_eq_left (hiff.mpr hy), ite_eq_left hy]
    · rw [ite_eq_right (mt hiff.mp hy), ite_eq_right hy]
  have hinner_h : ∀ i : Fin r,
      charInner ind_h (S.rep i).character =
        (Fintype.card G : K)⁻¹ * ((conjClassFinset h).card : K) * (S.rep i).character h⁻¹ := by
    intro i
    dsimp only [charInner, ind_h]
    have hsum : (∑ y : G,
        (if y ∈ conjClassFinset h then (1 : K) else 0) * (S.rep i).character y⁻¹) =
        ∑ _y ∈ conjClassFinset h, (S.rep i).character h⁻¹ := by
      simp only [ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
      refine Finset.sum_congr rfl fun y hy => ?_
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hy
      have hinv : (u * h * u⁻¹)⁻¹ = u * h⁻¹ * u⁻¹ := by group
      rw [hinv]
      exact Representation.char_conj (S.rep i) h⁻¹ u
    rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hf_g := hfourier ind_h hind_class g
  simp_rw [hinner_h] at hf_g
  have hfactor : ind_h g =
      (Fintype.card G : K)⁻¹ * ((conjClassFinset h).card : K) *
        ∑ i : Fin r, (S.rep i).character g * (S.rep i).character h⁻¹ := by
    sum_ring [hf_g]
  have horbK : ((Finset.univ.filter fun x : G => x * h = h * x).card : K) *
      ((conjClassFinset h).card : K) = (Fintype.card G : K) := by
    have hc := congrArg (Nat.cast (R := K)) (card_centralizer_mul_card_conjClass h)
    simpa only [Nat.cast_mul] using hc
  have hmul_eq : ((Finset.univ.filter fun x : G => x * h = h * x).card : K) * ind_h g =
      ∑ i : Fin r, (S.rep i).character g * (S.rep i).character h⁻¹ := by
    rw [hfactor]
    have hcancel : ((Finset.univ.filter fun x : G => x * h = h * x).card : K) *
        ((Fintype.card G : K)⁻¹ * ((conjClassFinset h).card : K)) = 1 := by
      rw [← mul_assoc, mul_comm _ (Fintype.card G : K)⁻¹, mul_assoc, horbK, inv_mul_cancel₀ hcard]
    rw [← mul_assoc, hcancel, one_mul]
  constructor
  · intro hconj
    have hmem : g ∈ conjClassFinset h := (mem_conjClassFinset_iff_isConj g h).mpr hconj
    rw [← hmul_eq, card_centralizer_eq_of_isConj hconj]
    dsimp only [ind_h]
    rw [ite_eq_left hmem, mul_one]
  · intro hnconj
    have hnot : g ∉ conjClassFinset h := mt (mem_conjClassFinset_iff_isConj g h).mp hnconj
    rw [← hmul_eq]
    dsimp only [ind_h]
    rw [ite_eq_right hnot, mul_zero]

/-- **Schur's (1905) Second Orthogonality Relations and Class-Function Expansion** across every
algebraically closed field `K` with `(|G| : K) ≠ 0`: degree positivity and invertibility,
`∑ d_i ^ 2 = |G|`, `r = Nat.card (ConjClasses G)`, column orthogonality, linear independence of
irreducible characters, and Fourier expansion of arbitrary class functions. -/
theorem schur_second_orthogonality_and_class_functions [IsAlgClosed K] [DecidableEq G]
    (hcard : (Fintype.card G : K) ≠ 0)
    {r : ℕ} {d : Fin r → ℕ} (S : CompleteIrrepSystem K G r d) :
    (∀ i : Fin r, 1 ≤ d i ∧ (d i : K) ≠ 0) ∧
    (∑ i : Fin r, d i ^ 2 = Fintype.card G) ∧
    r = Nat.card (ConjClasses G) ∧
    (∀ g h : G,
      (IsConj g h →
        ∑ i : Fin r, Representation.character (S.rep i) g * Representation.character (S.rep i) h⁻¹ =
        ((Finset.univ.filter fun x : G => x * g = g * x).card : K)) ∧
      (¬ IsConj g h →
        ∑ i : Fin r,
        Representation.character (S.rep i) g * Representation.character (S.rep i) h⁻¹ = 0)) ∧
    LinearIndependent K (fun i : Fin r => Representation.character (S.rep i)) ∧
    ∀ f : G → K, (∀ x g : G, f (x * g * x⁻¹) = f g) →
      ∀ g : G, f g = ∑ i : Fin r,
        charInner f (Representation.character (S.rep i)) * Representation.character (S.rep i) g :=
        by
  have hd_props : ∀ i : Fin r, 1 ≤ d i ∧ (d i : K) ≠ 0 := by
    intro i
    have hfin : Module.finrank K (Fin (d i) → K) = d i := by
      rw [Module.finrank_pi, Fintype.card_fin]
    have hne : (d i : K) ≠ 0 := hfin ▸ irred_finrank_ne_zero hcard (S.irred i)
    have hpos : 1 ≤ d i := by
      by_contra h0
      have hd0 : d i = 0 := by omega
      exact hne (by rw [hd0, Nat.cast_zero])
    exact ⟨hpos, hne⟩
  -- Decompose `regRepFun K G` in `S` to obtain `∑ d i ^ 2 = |G|`.
  obtain ⟨mult_reg, hmult_reg, hiso_reg, hdim_reg, _⟩ :=
    exists_mult_decomp_in_system hcard S (regRepFun K G)
  have hmult_eq_d : ∀ i : Fin r, mult_reg i = d i := by
    intro i
    rw [hmult_reg i, (intertwinerRegEquiv (S.rep i)).finrank_eq, Module.finrank_pi,
      Fintype.card_fin]
  have hsum_sq : ∑ i : Fin r, d i ^ 2 = Fintype.card G := by
    have hcard_reg : Module.finrank K (G → K) = Fintype.card G := by
      rw [Module.finrank_pi, Fintype.card_eq_sum_ones]
    rw [← hcard_reg, hdim_reg]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hmult_eq_d i, sq]
  -- Linear independence of irreducible characters via `charInner` orthonormality.
  have hlin_ind : LinearIndependent K (fun i : Fin r => (S.rep i).character) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : charInner (∑ j : Fin r, c j • (S.rep j).character) (S.rep i).character = 0 := by
      rw [hc]
      dsimp only [charInner]
      simp
    have hexpand :
        charInner (∑ j : Fin r, c j • (S.rep j).character) (S.rep i).character = c i := by
      dsimp only [charInner]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact charInner_sum_mul_irred hcard S c i
    exact hexpand.symm.trans h0
  have hfourier : ∀ f : G → K, (∀ x g : G, f (x * g * x⁻¹) = f g) →
      ∀ g : G, f g = ∑ i : Fin r, charInner f (S.rep i).character * (S.rep i).character g :=
    classFun_fourier_expansion hcard S (fun i => (hd_props i).right) mult_reg hiso_reg
  have hr_eq : r = (conjClassesFinset G).card :=
    card_completeIrrepSystem_eq_conjClassesFinset S hlin_ind hfourier
  have hcol := schur_column_orthogonality hcard S hfourier
  exact ⟨hd_props, hsum_sq, hr_eq.trans (natCard_conjClasses G).symm, hcol, hlin_ind, hfourier⟩

/-- Over an algebraically closed field of characteristic `0`, finite-dimensional representations are
determined up to isomorphism by their characters, and irreducibility is equivalent to
`⟨χ_ρ, χ_ρ⟩ = 1`. -/
theorem nonempty_equiv_iff_character_eq_and_isIrreducible_iff {V₁ V₂ : Type u}
    [CharZero K] [IsAlgClosed K]
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    (ρ₁ : Representation K G V₁) (ρ₂ : Representation K G V₂) :
    (Nonempty (ρ₁.Equiv ρ₂) ↔ ∀ g : G, ρ₁.character g = ρ₂.character g) ∧
    (ρ₁.IsIrreducible ↔ charInner ρ₁.character ρ₁.character = 1) := by
  have hcard : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  obtain ⟨r, d, ⟨S⟩⟩ := exists_completeIrrepSystem K G hcard
  obtain ⟨m₁, _, hiso₁, _, hchar₁⟩ := exists_mult_decomp_in_system hcard S ρ₁
  obtain ⟨m₂, _, hiso₂, _, hchar₂⟩ := exists_mult_decomp_in_system hcard S ρ₂
  -- Compute inner products of a representation's character in terms of its multiplicities.
  have hinner_irred : ∀ {W : Type u} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
      (ρ : Representation K G W) (m : Fin r → ℕ),
      (∀ g : G, ρ.character g = ∑ i : Fin r, (m i : K) * (S.rep i).character g) →
      (∀ i : Fin r, charInner ρ.character (S.rep i).character = (m i : K)) ∧
      charInner ρ.character ρ.character = ((∑ i : Fin r, m i ^ 2 : ℕ) : K) := by
    intro W _ _ _ ρ m hch
    have hi : ∀ i : Fin r, charInner ρ.character (S.rep i).character = (m i : K) := by
      intro i
      dsimp only [charInner]
      simp_rw [hch]
      exact charInner_sum_mul_irred hcard S (fun j => (m j : K)) i
    refine ⟨hi, ?_⟩
    dsimp only [charInner]
    simp_rw [hch]
    have hsplit : (Fintype.card G : K)⁻¹ * ∑ g : G,
        (∑ i : Fin r, (m i : K) * (S.rep i).character g) *
          (∑ j : Fin r, (m j : K) * (S.rep j).character g⁻¹) =
        ∑ i : Fin r, ∑ j : Fin r, (m i : K) * (m j : K) *
          charInner (S.rep i).character (S.rep j).character := by
      sum_ring [charInner]
    rw [hsplit, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [charInner_irred_self hcard (S.irred i), mul_one, Nat.cast_pow, sq]
    · intro j _ hji
      rw [charInner_irred_noniso hcard (S.irred i) (S.irred j)
        (S.pairwise_noniso i j hji.symm), mul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ i) hnot
  have h1 := hinner_irred ρ₁ m₁ hchar₁
  have h2 := hinner_irred ρ₂ m₂ hchar₂
  constructor
  · -- Part 1: equal characters imply equal multiplicities and hence equivalence.
    constructor
    · intro hiso g
      exact character_eq_of_equiv hiso g
    · intro heq
      have hm_eq : m₁ = m₂ := by
        funext i
        have hc : (m₁ i : K) = (m₂ i : K) := by
          rw [← h1.left i, ← h2.left i]
          dsimp only [charInner]
          congr 1
          exact Finset.sum_congr rfl fun g _ => by rw [heq g]
        exact Nat.cast_injective hc
      subst hm_eq
      exact hiso₁.elim fun φ₁ => hiso₂.elim fun φ₂ => ⟨φ₁.trans φ₂.symm⟩
  · -- Part 2: `∑ m_i ^ 2 = 1` forces a single nonzero multiplicity equal to `1`.
    constructor
    · intro hirr
      exact charInner_irred_self hcard hirr
    · intro hnorm1
      rw [h1.right] at hnorm1
      have hsq1 : ∑ i : Fin r, m₁ i ^ 2 = 1 :=
        Nat.cast_injective (hnorm1.trans Nat.cast_one.symm)
      have hex1 : ∃ i₀ : Fin r, m₁ i₀ = 1 ∧ ∀ j : Fin r, j ≠ i₀ → m₁ j = 0 := by
        have hpos : ∃ i₀ : Fin r, 0 < m₁ i₀ := by
          by_contra hall
          push Not at hall
          have h0 : ∑ i : Fin r, m₁ i ^ 2 = 0 :=
            Finset.sum_eq_zero fun i _ => by
              have hmi : m₁ i = 0 := Nat.eq_zero_of_le_zero (hall i)
              rw [hmi, zero_pow (by decide)]
          omega
        obtain ⟨i₀, hi₀⟩ := hpos
        have hle1 : m₁ i₀ ^ 2 ≤ 1 :=
          (Finset.single_le_sum (fun j _ => Nat.zero_le (m₁ j ^ 2)) (Finset.mem_univ i₀)).trans_eq
            hsq1
        have hm1 : m₁ i₀ = 1 := by nlinarith
        refine ⟨i₀, hm1, fun j hne => ?_⟩
        have hsum_rest : ∑ k ∈ Finset.univ.erase i₀, m₁ k ^ 2 = 0 := by
          have hadd := Finset.add_sum_erase Finset.univ (fun k => m₁ k ^ 2) (Finset.mem_univ i₀)
          rw [hm1, one_pow, hsq1] at hadd
          omega
        have hj0 : m₁ j ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff.mp hsum_rest) j (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
        exact eq_zero_of_pow_eq_zero hj0
      obtain ⟨i₀, hm1, hrest⟩ := hex1
      let eSingle : (∀ i : Fin r, Fin (m₁ i) → (Fin (d i) → K)) ≃ₗ[K] (Fin (d i₀) → K) :=
        { toFun := fun f => f i₀ ⟨0, by omega⟩
          invFun := fun v i k =>
            if h : i = i₀ then finCastLinearEquiv K (congrArg d h.symm) v else 0
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun f => by
            funext i k
            by_cases h : i = i₀
            · subst h
              have hk : k = ⟨0, by omega⟩ := by
                apply Fin.ext
                have := k.isLt
                omega
              subst hk
              funext a
              simp [finCastLinearEquiv]
            · exfalso
              exact Nat.not_lt_zero k.val (Nat.lt_of_lt_of_eq k.isLt (hrest i h))
          right_inv := fun v => by
            funext a
            simp [finCastLinearEquiv] }
      have hiso_i0 : Nonempty ((piGroupRep fun i : Fin r =>
          piGroupRep fun _ : Fin (m₁ i) => S.rep i).Equiv (S.rep i₀)) :=
        nonempty_equiv_iff.mpr ⟨eSingle, fun _ _ => rfl⟩
      have hiso_symm : Nonempty ((S.rep i₀).Equiv ρ₁) :=
        hiso₁.elim fun φ₁ => hiso_i0.elim fun φ₂ => ⟨(φ₁.trans φ₂).symm⟩
      exact hiso_symm.elim (isIrreducible_of_equiv · (S.irred i₀))

end SchurSecond

end Cslib.RepresentationTheory.CharactersAndMackey
