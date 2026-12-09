/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.Design.SingerDifferenceSetsMultiplierAndBollobasSubspace
import Mathlib.Data.Rat.Defs
import Mathlib.FieldTheory.Finite.GaloisField

assert_not_exists Real
assert_not_exists Complex

namespace CslibFrontierTests.Combinatorics.SingerAndSubspaceExtremal

open Cslib.Combinatorics.SingerAndSubspaceExtremal

/-! ### 1. Concrete difference sets, Paley (1933), and Singer (1938) witnesses -/

example : Cslib.diffRep ({1, 2, 4} : Finset (ZMod 7)) 0 = 3 := by decide

example : IsAbelianDiffSet ({1, 2, 4} : Finset (ZMod 7)) 3 1 := by
  refine ⟨by decide, fun g hg => ?_⟩
  revert g hg
  decide

example : IsAbelianDiffSet ({0, 1, 3, 9} : Finset (ZMod 13)) 4 1 := by
  refine ⟨by decide, fun g hg => ?_⟩
  revert g hg
  decide

example : IsAbelianDiffSet ({0, 1, 4, 14, 16} : Finset (ZMod 21)) 5 1 := by
  refine ⟨by decide, fun g hg => ?_⟩
  revert g hg
  decide

example : IsAbelianDiffSet ({0, 1, 2, 4, 5, 8, 10} : Finset (ZMod 15)) 7 3 := by
  refine ⟨by decide, fun g hg => ?_⟩
  revert g hg
  decide

example :
    let D : Finset (ZMod 7) := {1, 2, 4}
    let block := fun a : ZMod 7 => D.image fun x => a + x
    3 * (3 - 1) = 1 * (7 - 1) ∧
    (2 ≤ 7 → 2 * 3 ≤ 7 + 1) ∧
    IsAbelianDiffSet (Finset.univ \ D) (7 - 3) (7 + 1 - 2 * 3) ∧
    (∀ a : ZMod 7, IsAbelianDiffSet (block a) 3 1) ∧
    (∀ σ : ZMod 7 ≃+ ZMod 7, IsAbelianDiffSet (D.image σ) 3 1) ∧
    (∀ a : ZMod 7, (block a).card = 3) ∧
    (∀ a b : ZMod 7, a ≠ b → (block a ∩ block b).card = 1) ∧
    (∀ x y : ZMod 7, x ≠ y →
      (Finset.univ.filter fun a : ZMod 7 => x ∈ block a ∧ y ∈ block a).card = 1) ∧
    (∀ g a x : ZMod 7, x ∈ block a ↔ g + x ∈ block (g + a)) ∧
    Cslib.Combinatorics.Design.IsSymmetricDesign
      (fun x a : ZMod 7 => decide (x - a ∈ D)) 7 3 1 := by
  have hD : IsAbelianDiffSet ({1, 2, 4} : Finset (ZMod 7)) 3 1 :=
    ⟨by decide, fun g hg => by revert g hg; decide⟩
  simpa [ZMod.card] using hD.params_compl_and_design

example :
    Cslib.Combinatorics.Design.IsProjectivePlaneDesign
      (fun x a : ZMod 7 => decide (x - a ∈ ({1, 2, 4} : Finset (ZMod 7)))) 2 := by
  have hD : IsAbelianDiffSet ({1, 2, 4} : Finset (ZMod 7)) 3 1 :=
    ⟨by decide, fun g hg => by revert g hg; decide⟩
  simpa [Cslib.Combinatorics.Design.IsProjectivePlaneDesign, ZMod.card] using
    (isAbelianDiffSet_iff_isSymmetricDesign ({1, 2, 4} : Finset (ZMod 7)) 3 1).mp hD

example : (0 : ZMod 4) ∉ paleyQRSet 4 ∧ paleyQRSet 4 = ({1} : Finset (ZMod 4)) := by decide

example : paleyQRSet 3 = ({1} : Finset (ZMod 3)) := by decide

example : paleyQRSet 7 = ({1, 2, 4} : Finset (ZMod 7)) := by decide

example : ∀ x b : ZMod 7,
    Cslib.Combinatorics.Design.paleyDesignInc 7 x b = true ↔ x - b ∈ paleyQRSet 7 :=
  paleyDesignInc_eq_true_iff_mem_paleyQRSet 7

example : ∀ x b : ZMod 4,
    Cslib.Combinatorics.Design.paleyDesignInc 4 x b = true ↔ x - b ∈ paleyQRSet 4 :=
  paleyDesignInc_eq_true_iff_mem_paleyQRSet 4

example : IsAbelianDiffSet (paleyQRSet 3) 1 0 :=
  paley_qr_isAbelianDiffSet 3 (by decide) (by decide)

example : IsAbelianDiffSet (paleyQRSet 7) 3 1 :=
  paley_qr_isAbelianDiffSet 7 (by decide) (by decide)

example : IsAbelianDiffSet (paleyQRSet 11) 5 2 :=
  paley_qr_isAbelianDiffSet 11 (by decide) (by decide)

example : projGeomSum 2 2 = 7 ∧ projGeomSum 3 2 = 13 ∧
    projGeomSum 4 2 = 21 ∧ projGeomSum 2 3 = 15 := by decide

example : 1 ≤ projGeomSum 0 0 := one_le_projGeomSum 0 0

example : NeZero (projGeomSum 0 5) := instNeZeroProjGeomSum 0 5

example : ∃ D : Finset (ZMod (projGeomSum 2 3)),
    IsAbelianDiffSet D (projGeomSum 2 2) (projGeomSum 2 1) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have h := singer_exists_cyclic_diffSet (ZMod 2) (d := 3) (by decide)
  dsimp only at h
  rw [ZMod.card 2] at h
  exact h

example : ∃ D : Finset (ZMod 7), IsAbelianDiffSet D 3 1 := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have h := singer_exists_cyclic_projective_plane (ZMod 2)
  dsimp only at h
  rw [ZMod.card 2] at h
  exact h

example : ∃ D : Finset (ZMod 13), IsAbelianDiffSet D 4 1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h := singer_exists_cyclic_projective_plane (ZMod 3)
  dsimp only at h
  rw [ZMod.card 3] at h
  exact h

example : ∃ D : Finset (ZMod 21), IsAbelianDiffSet D 5 1 := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]
    rfl
  have h := singer_exists_cyclic_projective_plane (GaloisField 2 2)
  dsimp only at h
  rw [hcard] at h
  exact h

/-! ### 2. Hall–Bruck (1947/1955) multiplier and non-existence witnesses -/

example : IsNumericalMultiplier ({1, 2, 4} : Finset (ZMod 7)) 2 := by
  have hD : IsAbelianDiffSet ({1, 2, 4} : Finset (ZMod 7)) 3 1 :=
    ⟨by decide, fun g hg => by revert g hg; decide⟩
  exact hall_bruck_abelian_multiplier hD (by decide) (by decide) (by decide) (by decide)

-- Non-planar (λ = 2 ≥ 2) Hall–Bruck multiplier witness: Paley (11, 5, 2) with prime p = 3.
example : IsNumericalMultiplier (paleyQRSet 11) 3 := by
  have hD : IsAbelianDiffSet (paleyQRSet 11) 5 2 :=
    paley_qr_isAbelianDiffSet 11 (by decide) (by decide)
  exact hall_bruck_abelian_multiplier hD (by decide) (by decide) (by decide) (by decide)

example : ∃ c : ZMod 7,
    let D₀ := ({0, 1, 3} : Finset (ZMod 7)).image fun x => c + x
    IsAbelianDiffSet D₀ 3 1 ∧
    ∀ t : ℕ, IsNumericalMultiplier ({0, 1, 3} : Finset (ZMod 7)) t →
      (D₀.image fun x => t • x) = D₀ := by
  have hD : IsAbelianDiffSet ({0, 1, 3} : Finset (ZMod 7)) 3 1 :=
    ⟨by decide, fun g hg => by revert g hg; decide⟩
  exact exists_translate_fixed_by_all_multipliers hD (by decide)

example : ∃ D₀ : Finset (ZMod 7), IsAbelianDiffSet D₀ 3 1 ∧
    ∀ p : ℕ, p.Prime → p ∣ 2 → (D₀.image fun x => p • x) = D₀ := by
  have hD : IsAbelianDiffSet ({0, 1, 3} : Finset (ZMod 7)) 3 1 :=
    ⟨by decide, fun g hg => by revert g hg; decide⟩
  exact hall_planar_diffSet_fixed_by_prime_divisors (n := 2) hD

example : ¬ ∃ D : Finset (ZMod 43), IsAbelianDiffSet D 7 1 :=
  not_exists_cyclic_projective_plane_orders_6_10_12_18.left

example : ¬ ∃ D : Finset (ZMod 111), IsAbelianDiffSet D 11 1 :=
  not_exists_cyclic_projective_plane_orders_6_10_12_18.right.left

example : ¬ ∃ D : Finset (ZMod 157), IsAbelianDiffSet D 13 1 :=
  not_exists_cyclic_projective_plane_orders_6_10_12_18.right.right.left

example : ¬ ∃ D : Finset (ZMod 343), IsAbelianDiffSet D 19 1 :=
  not_exists_cyclic_projective_plane_orders_6_10_12_18.right.right.right

/-! ### 3. Lovász (1977) skew subspace Bollobás and non-coordinate witnesses -/

example : ∃ U W : Fin 1 → Submodule ℚ (Fin 0 → ℚ),
    (∀ i : Fin 1, Module.finrank ℚ (U i) = 0 ∧ Module.finrank ℚ (W i) = 0) ∧
    (∀ i : Fin 1, U i ⊓ W i = ⊥) ∧
    (∀ i j : Fin 1, i ≠ j → U i ⊓ W j ≠ ⊥) :=
  lovasz_subspace_bollobas_sharp ℚ 0 0

example : ∃ U W : Fin 6 → Submodule (ZMod 2) (Fin 4 → ZMod 2),
    (∀ i : Fin 6, Module.finrank (ZMod 2) (U i) = 2 ∧ Module.finrank (ZMod 2) (W i) = 2) ∧
    (∀ i : Fin 6, U i ⊓ W i = ⊥) ∧
    (∀ i j : Fin 6, i ≠ j → U i ⊓ W j ≠ ⊥) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact lovasz_subspace_bollobas_sharp (ZMod 2) 2 2

example : ¬ ∃ U W : Fin 7 → Submodule (ZMod 2) (Fin 4 → ZMod 2),
    (∀ i : Fin 7, Module.finrank (ZMod 2) (U i) ≤ 2) ∧
    (∀ i : Fin 7, Module.finrank (ZMod 2) (W i) ≤ 2) ∧
    (∀ i : Fin 7, U i ⊓ W i = ⊥) ∧
    (∀ i j : Fin 7, i < j → U i ⊓ W j ≠ ⊥) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  rintro ⟨U, W, hUa, hWb, hdiag, hskew⟩
  have hle := lovasz_skew_subspace_bollobas U W
    (fun _ => inferInstance) (fun _ => inferInstance) hUa hWb hdiag hskew
  exact absurd hle (by decide)

-- Exercise non-`Fin` `[Fintype ι] [LinearOrder ι]` index generality (`Bool`, card 2 > C(0,0) = 1)
-- and symmetric off-diagonal specialization over `ℚ` at `(2, 2)`.
example : ¬ ∃ U W : Bool → Submodule ℚ (Fin 2 → ℚ),
    (∀ i : Bool, Module.finrank ℚ (U i) ≤ 0) ∧
    (∀ i : Bool, Module.finrank ℚ (W i) ≤ 0) ∧
    (∀ i : Bool, U i ⊓ W i = ⊥) ∧
    (∀ i j : Bool, i < j → U i ⊓ W j ≠ ⊥) := by
  rintro ⟨U, W, hUa, hWb, hdiag, hskew⟩
  have hle := lovasz_skew_subspace_bollobas U W
    (fun _ => inferInstance) (fun _ => inferInstance) hUa hWb hdiag hskew
  exact absurd hle (by decide)

example : ¬ ∃ U W : Fin 7 → Submodule ℚ (Fin 4 → ℚ),
    (∀ i : Fin 7, Module.finrank ℚ (U i) ≤ 2) ∧
    (∀ i : Fin 7, Module.finrank ℚ (W i) ≤ 2) ∧
    (∀ i : Fin 7, U i ⊓ W i = ⊥) ∧
    (∀ i j : Fin 7, i ≠ j → U i ⊓ W j ≠ ⊥) := by
  rintro ⟨U, W, hUa, hWb, hdiag, hoff⟩
  have hle := lovasz_skew_subspace_bollobas U W
    (fun _ => inferInstance) (fun _ => inferInstance) hUa hWb hdiag fun i j hij => hoff i j hij.ne
  exact absurd hle (by decide)

-- Characteristic-two reduction from skew set pairs to `lovasz_skew_subspace_bollobas` over `𝔽₂`.
example : ¬ ∃ A B : Fin 3 → Finset (Fin 5),
    (∀ i : Fin 3, (A i).card ≤ 1) ∧
    (∀ i : Fin 3, (B i).card ≤ 1) ∧
    (∀ i : Fin 3, Disjoint (A i) (B i)) ∧
    (∀ i j : Fin 3, i < j → ¬ Disjoint (A i) (B j)) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  rintro ⟨A, B, hA, hB, hdiag, hskew⟩
  let spanOf : Finset (Fin 5) → Submodule (ZMod 2) (Fin 5 → ZMod 2) :=
    fun S => Submodule.span (ZMod 2)
      ((fun k : Fin 5 => Pi.single k (1 : ZMod 2)) '' (S : Set (Fin 5)))
  have hmem : ∀ (S : Finset (Fin 5)) (x : Fin 5 → ZMod 2),
      x ∈ spanOf S → ∀ k : Fin 5, k ∉ S → x k = 0 := by
    intro S x hx
    refine Submodule.span_induction ?_ (fun _ _ => rfl)
      (fun y z _ _ hy hz k hk => by simp [hy k hk, hz k hk])
      (fun c y _ hy k hk => by simp [hy k hk]) hx
    rintro _ ⟨i, hi, rfl⟩ k hk
    have hki : k ≠ i := fun h => hk (h ▸ hi)
    exact Pi.single_eq_of_ne (M := fun _ => ZMod 2) hki 1
  have hrank : ∀ S : Finset (Fin 5), Module.finrank (ZMod 2) (spanOf S) ≤ S.card := by
    intro S
    calc Module.finrank (ZMod 2) (spanOf S)
        ≤ (((fun k : Fin 5 => (Pi.single k (1 : ZMod 2) : Fin 5 → ZMod 2)) ''
            (S : Set (Fin 5))).toFinset).card := by
          simpa [spanOf] using finrank_span_le_card
            ((fun k : Fin 5 => (Pi.single k (1 : ZMod 2) : Fin 5 → ZMod 2)) '' (S : Set (Fin 5)))
      _ ≤ S.card := by
          rw [Set.toFinset_image, Finset.toFinset_coe]
          exact Finset.card_image_le
  have hle := lovasz_skew_subspace_bollobas (K := ZMod 2) (V := Fin 5 → ZMod 2)
    (fun i => spanOf (A i)) (fun i => spanOf (B i))
    (fun _ => inferInstance) (fun _ => inferInstance)
    (fun i => (hrank (A i)).trans (hA i))
    (fun i => (hrank (B i)).trans (hB i))
    (fun i => by
      rw [Submodule.eq_bot_iff]
      intro x ⟨hxA, hxB⟩
      funext k
      by_cases hk : k ∈ A i
      · exact hmem (B i) x hxB k (Finset.disjoint_left.mp (hdiag i) hk)
      · exact hmem (A i) x hxA k hk)
    (fun i j hij hbot => by
      obtain ⟨k, hkA, hkB⟩ := Finset.not_disjoint_iff.mp (hskew i j hij)
      have hvk : (Pi.single k (1 : ZMod 2) : Fin 5 → ZMod 2) ∈ spanOf (A i) ⊓ spanOf (B j) :=
        ⟨Submodule.subset_span ⟨k, hkA, rfl⟩, Submodule.subset_span ⟨k, hkB, rfl⟩⟩
      rw [hbot, Submodule.mem_bot] at hvk
      have hk1 := congrFun hvk k
      simp at hk1)
  exact absurd hle (by decide)

-- Direct positive application of `lovasz_skew_subspace_bollobas` to the extremal `𝔽₂⁴` witness.
example :
    ∃ U W : Fin 6 → Submodule (ZMod 2) (Fin 4 → ZMod 2),
      Fintype.card (Fin 6) ≤ (2 + 2).choose 2 ∧
      (∀ i : Fin 6, Module.finrank (ZMod 2) (U i) = 2 ∧ Module.finrank (ZMod 2) (W i) = 2) ∧
      (∀ i : Fin 6, U i ⊓ W i = ⊥) ∧
      (∀ i j : Fin 6, i < j → U i ⊓ W j ≠ ⊥) ∧
      U 2 ⊓ W 0 = ⊥ ∧
      ¬ ∃ b : Module.Basis (Fin 4) (ZMod 2) (Fin 4 → ZMod 2),
        ∀ i : Fin 6, ∃ S : Finset (Fin 4),
          U i = Submodule.span (ZMod 2) (b '' (S : Set (Fin 4))) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨U, W, hrank, hdiag, hskew, hstrict, hnoncoord⟩ :=
    f2NonCoord_extremal_strictSkew_and_not_coordinate
  have hle := lovasz_skew_subspace_bollobas U W
    (fun _ => inferInstance) (fun _ => inferInstance)
    (fun i => (hrank i).left.le) (fun i => (hrank i).right.le) hdiag hskew
  exact ⟨U, W, hle, hrank, hdiag, hskew, hstrict, hnoncoord⟩

end CslibFrontierTests.Combinatorics.SingerAndSubspaceExtremal
