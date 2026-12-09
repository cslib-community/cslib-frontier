/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Spielman Expander Constants and Permutation Uniformity

Defines the explicit numerical parameters for the log-depth linear-size Spielman-style expander
code [SipserSpielman1996] and universal barrier constant `C = 198 + 4 r`, proves their exact
enclosures (`m₀ = 544029`, `1 ≤ r ≤ 2^41`, `δ₀ < 1 / 544029`), and establishes permutation
uniformity over `Finset.powersetCard` plus the row-sum matrix sparsity identity.

## References

* [M. Sipser and D. A. Spielman, *Expander Codes*][SipserSpielman1996]
-/

public section

open scoped BigOperators

namespace Cslib.Circuits.Linear.MatroidGirthLB

/-! ## Explicit Spielman Constants -/

/-- Explicit expander constant `K = e^10 · 18^3` for the log-depth linear-size encoder. -/
@[expose] noncomputable def spielmanK : ℝ := Real.exp 10 * (18 : ℝ) ^ 3

/-- Expansion scale `α = 1 / (2 √K)`. -/
@[expose] noncomputable def spielmanAlpha : ℝ := 1 / (2 * Real.sqrt spielmanK)

/-- Relative minimum distance `δ₀ = α / 24`. -/
@[expose] noncomputable def spielmanDelta0 : ℝ := spielmanAlpha / 24

/-- Base block length `m₀ = ⌊1 / δ₀⌋` (equals `544029`). -/
@[expose] noncomputable def spielmanM0 : ℕ := Nat.floor (1 / spielmanDelta0)

/-- Zero-padded relative distance `ρ = δ₀ / 4`. -/
@[expose] noncomputable def spielmanRho : ℝ := spielmanDelta0 / 4

/-- Repetition factor `r = ⌈ln 2 / (2 ρ²)⌉` (satisfies `⌈log₂ r⌉ = 41`). -/
@[expose] noncomputable def spielmanRep : ℕ := Nat.ceil (Real.log 2 / (2 * spielmanRho ^ 2))

/-- Universal size constant `C = 198 + 4 r` (independent of `n` and `ε`). -/
@[expose] noncomputable def universalBarrierConst : ℕ := 198 + 4 * spielmanRep

/-- Closed-form expression `1 / δ₀ = 2592 · e^5 · √2`. -/
theorem inv_spielmanDelta0_eq :
    1 / spielmanDelta0 = 2592 * Real.exp 5 * Real.sqrt 2 := by
  unfold spielmanDelta0 spielmanAlpha spielmanK
  have h10 : Real.exp 10 = (Real.exp 5) ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
  have hsqrt : Real.sqrt (Real.exp 10 * (18 : ℝ) ^ 3) = 54 * Real.exp 5 * Real.sqrt 2 := by
    rw [h10, show (Real.exp 5) ^ 2 * (18 : ℝ) ^ 3 = (54 * Real.exp 5) ^ 2 * 2 by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rw [hsqrt]
  have hne : Real.exp 5 ≠ 0 := ne_of_gt (Real.exp_pos 5)
  have hne2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [hne, hne2]
  ring

/-- Tight integer enclosure `544029 < 1 / δ₀ < 544030`. -/
theorem inv_spielmanDelta0_bounds :
    (544029 : ℝ) < 1 / spielmanDelta0 ∧ 1 / spielmanDelta0 < (544030 : ℝ) := by
  rw [inv_spielmanDelta0_eq]
  have h5 : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_natCast_mul]; norm_num
  have he1 : (2.7182818283 : ℝ) ^ 5 < Real.exp 5 :=
    h5 ▸ pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
  have he2 : Real.exp 5 < (2.7182818286 : ℝ) ^ 5 :=
    h5 ▸ pow_lt_pow_left₀ Real.exp_one_lt_d9 (le_of_lt (Real.exp_pos 1)) (by norm_num)
  have hs1 : (1.4142135 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2 : Real.sqrt 2 < (1.4142136 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor
  · have hmul : (2.7182818283 : ℝ) ^ 5 * (1.4142135 : ℝ) < Real.exp 5 * Real.sqrt 2 :=
      mul_lt_mul he1 (le_of_lt hs1) (by norm_num) (le_of_lt (Real.exp_pos 5))
    have hnum : (544029 : ℝ) < 2592 * ((2.7182818283 : ℝ) ^ 5 * (1.4142135 : ℝ)) := by norm_num
    linarith
  · have hmul : Real.exp 5 * Real.sqrt 2 < (2.7182818286 : ℝ) ^ 5 * (1.4142136 : ℝ) :=
      mul_lt_mul he2 (le_of_lt hs2) (Real.sqrt_pos.mpr (by norm_num)) (by positivity)
    have hnum : 2592 * ((2.7182818286 : ℝ) ^ 5 * (1.4142136 : ℝ)) < (544030 : ℝ) := by norm_num
    linarith

/-- The base block length `spielmanM0` equals `544029`. -/
theorem spielmanM0_eq : spielmanM0 = 544029 := by
  unfold spielmanM0
  obtain ⟨h1, h2⟩ := inv_spielmanDelta0_bounds
  rw [Nat.floor_eq_iff (by linarith)]
  exact ⟨by push_cast; linarith, by push_cast; linarith⟩

/-- Positivity of `spielmanK`. -/
theorem spielmanK_pos : 0 < spielmanK := by unfold spielmanK; positivity

/-- Positivity of `spielmanAlpha`. -/
theorem spielmanAlpha_pos : 0 < spielmanAlpha :=
  div_pos one_pos (mul_pos two_pos (Real.sqrt_pos.mpr spielmanK_pos))

/-- Positivity of `spielmanDelta0`. -/
theorem spielmanDelta0_pos : 0 < spielmanDelta0 := div_pos spielmanAlpha_pos (by norm_num)

/-- Positivity of `spielmanRho`. -/
theorem spielmanRho_pos : 0 < spielmanRho := div_pos spielmanDelta0_pos (by norm_num)

/-- Upper bound `δ₀ < 1 / 544029`. -/
theorem spielmanDelta0_lt_inv_544029 : spielmanDelta0 < 1 / 544029 := by
  have hpos := spielmanDelta0_pos
  have hmul : (544029 : ℝ) * spielmanDelta0 < 1 := by
    have h := mul_lt_mul_of_pos_right inv_spielmanDelta0_bounds.1 hpos
    rwa [one_div_mul_cancel (ne_of_gt hpos)] at h
  linarith

/-- Upper bound `α < 1 / 20000`. -/
theorem spielmanAlpha_lt : spielmanAlpha < 1 / 20000 := by
  have h := spielmanDelta0_lt_inv_544029; unfold spielmanDelta0 at h; linarith

/-- Upper bound `ρ < 1 / 2`. -/
theorem spielmanRho_lt_half : spielmanRho < 1 / 2 := by
  have h := spielmanDelta0_lt_inv_544029; unfold spielmanRho; linarith

/-- The floor definition of `m₀` gives `δ₀ · m₀ ≤ 1`. -/
theorem spielmanDelta0_mul_m0_le_one : spielmanDelta0 * (spielmanM0 : ℝ) ≤ 1 := by
  have hpos := spielmanDelta0_pos
  have hfl : (spielmanM0 : ℝ) ≤ 1 / spielmanDelta0 := Nat.floor_le (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hfl (le_of_lt hpos)
  rwa [mul_one_div_cancel (ne_of_gt hpos)] at hmul

/-- Upper bound `spielmanRep ≤ 2 ^ 41`. -/
theorem spielmanRep_le_pow41 : spielmanRep ≤ 2 ^ 41 := by
  unfold spielmanRep
  rw [Nat.ceil_le]
  have hrho_pos := spielmanRho_pos
  have hd_pos := spielmanDelta0_pos
  have hinv_d := inv_spielmanDelta0_bounds.2
  have hinv_rho : 1 / spielmanRho < 4 * 544030 := by
    unfold spielmanRho
    rw [show 1 / (spielmanDelta0 / 4) = 4 * (1 / spielmanDelta0) by field_simp [ne_of_gt hd_pos]]
    linarith
  have hsq : (1 / spielmanRho) ^ 2 < (4 * 544030 : ℝ) ^ 2 :=
    sq_lt_sq' (by linarith [div_pos one_pos hrho_pos]) hinv_rho
  have hlog2 := Real.log_two_lt_d9
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [show Real.log 2 / (2 * spielmanRho ^ 2) = (Real.log 2 / 2) * (1 / spielmanRho) ^ 2 by
    field_simp [ne_of_gt hrho_pos]]
  have hbound : (Real.log 2 / 2) * (1 / spielmanRho) ^ 2 <
      (0.6931471808 / 2) * (4 * 544030 : ℝ) ^ 2 := by nlinarith
  have hnum : (0.6931471808 / 2 : ℝ) * (4 * 544030 : ℝ) ^ 2 ≤ ((2 ^ 41 : ℕ) : ℝ) := by norm_num
  linarith

/-- Positivity `1 ≤ spielmanRep`. -/
theorem spielmanRep_pos : 1 ≤ spielmanRep := by
  unfold spielmanRep
  rw [Nat.one_le_iff_ne_zero]
  intro h
  have hle : Real.log 2 / (2 * spielmanRho ^ 2) ≤ 0 := Nat.ceil_eq_zero.mp h
  have hpos : 0 < Real.log 2 / (2 * spielmanRho ^ 2) :=
    div_pos (Real.log_pos (by norm_num)) (mul_pos two_pos (sq_pos_of_pos spielmanRho_pos))
  linarith

/-! ## Permutation Uniformity on `powersetCard` and Matrix Row Sparsity -/

/-- Any two equal-cardinality finsets of a finite type are related by a permutation. -/
theorem exists_perm_image_eq {α : Type*} [Finite α] [DecidableEq α]
    (A₁ A₂ : Finset α) (hcard : A₁.card = A₂.card) :
    ∃ ρ : Equiv.Perm α, A₁.image ρ = A₂ := by
  classical
  cases nonempty_fintype α
  have hc_card : A₁ᶜ.card = A₂ᶜ.card := by simp only [Finset.card_compl, hcard]
  have hnot_card : ∀ A : Finset α, Fintype.card {x // x ∉ A} = Aᶜ.card := fun A => by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun x => Finset.mem_compl.symm)
  let e1 : {x // x ∈ A₁} ≃ {x // x ∈ A₂} :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hcard])
  let e2 : {x // x ∉ A₁} ≃ {x // x ∉ A₂} :=
    Fintype.equivOfCardEq (by rw [hnot_card A₁, hnot_card A₂, hc_card])
  let ρ : Equiv.Perm α :=
    { toFun := fun x => if hx : x ∈ A₁ then (e1 ⟨x, hx⟩).val else (e2 ⟨x, hx⟩).val
      invFun := fun y => if hy : y ∈ A₂ then (e1.symm ⟨y, hy⟩).val else (e2.symm ⟨y, hy⟩).val
      left_inv := fun x => by
        by_cases hx : x ∈ A₁
        · simp only [hx, ↓reduceDIte, (e1 ⟨x, hx⟩).property, Subtype.coe_eta,
            Equiv.symm_apply_apply]
        · simp only [hx, ↓reduceDIte, (e2 ⟨x, hx⟩).property, Subtype.coe_eta,
            Equiv.symm_apply_apply]
      right_inv := fun y => by
        by_cases hy : y ∈ A₂
        · simp only [hy, ↓reduceDIte, (e1.symm ⟨y, hy⟩).property, Subtype.coe_eta,
            Equiv.apply_symm_apply]
        · simp only [hy, ↓reduceDIte, (e2.symm ⟨y, hy⟩).property, Subtype.coe_eta,
            Equiv.apply_symm_apply] }
  refine ⟨ρ, ?_⟩
  ext y
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change (if hx' : x ∈ A₁ then (e1 ⟨x, hx'⟩).val else (e2 ⟨x, hx'⟩).val) ∈ A₂
    simp only [hx, ↓reduceDIte, (e1 ⟨x, hx⟩).property]
  · intro hy
    refine ⟨(e1.symm ⟨y, hy⟩).val, (e1.symm ⟨y, hy⟩).property, ?_⟩
    change (if hx' : (e1.symm ⟨y, hy⟩).val ∈ A₁ then _ else _) = y
    simp only [(e1.symm ⟨y, hy⟩).property, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]

/-- The number of permutations mapping `S` to `A` depends only on `|A| = |S|`. -/
theorem card_perm_image_eq_const {α : Type*} [Fintype α] [DecidableEq α]
    (S A₁ A₂ : Finset α) (h1 : A₁.card = S.card) (h2 : A₂.card = S.card) :
    (Finset.univ.filter (fun τ : Equiv.Perm α => S.image τ = A₁)).card =
    (Finset.univ.filter (fun τ : Equiv.Perm α => S.image τ = A₂)).card := by
  obtain ⟨ρ, hρ⟩ := exists_perm_image_eq A₁ A₂ (by omega)
  refine Finset.card_bij (fun τ _ => ρ * τ) ?_ (fun _ _ _ _ h => mul_left_cancel h) ?_
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    calc S.image (ρ * τ) = (S.image τ).image ρ := by rw [Finset.image_image]; rfl
      _ = A₁.image ρ := by rw [hτ]
      _ = A₂ := hρ
  · intro τ hτ
    refine ⟨ρ⁻¹ * τ, ?_, mul_inv_cancel_left ρ τ⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    let ρinv : Equiv.Perm α := ρ⁻¹
    have hρ' : A₂.image ρinv = A₁ := by
      rw [← hρ, Finset.image_image]
      ext x
      simp only [Finset.mem_image, Function.comp_apply, ρinv, Equiv.Perm.inv_def,
        Equiv.symm_apply_apply, exists_eq_right]
    calc S.image (ρ⁻¹ * τ) = (S.image τ).image ρinv := by rw [Finset.image_image]; rfl
      _ = A₂.image ρinv := by rw [hτ]
      _ = A₁ := hρ'

/-- Orbit-stabilizer count for the action of `Equiv.Perm α` on subsets of size `|S|`. -/
theorem card_perm_eq_choose_mul_fiber {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) :
    Fintype.card (Equiv.Perm α) =
      Nat.choose (Fintype.card α) S.card *
        (Finset.univ.filter (fun τ : Equiv.Perm α => S.image τ = S)).card := by
  classical
  let P := Finset.powersetCard S.card (Finset.univ : Finset α)
  have hpart : (Finset.univ : Finset (Equiv.Perm α)).card =
      ∑ A ∈ P, (Finset.univ.filter (fun τ : Equiv.Perm α => S.image τ = A)).card := by
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    congr 1; ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, Finset.mem_powersetCard,
      Finset.subset_univ, Finset.card_image_of_injective _ τ.injective]
  rw [← Finset.card_univ, hpart]
  have hconst : ∀ A ∈ P,
      (Finset.univ.filter (fun τ : Equiv.Perm α => S.image τ = A)).card =
      (Finset.univ.filter (fun τ : Equiv.Perm α => S.image τ = S)).card := fun A hA =>
    card_perm_image_eq_const S A S (Finset.mem_powersetCard.mp hA).2 rfl
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  congr 1
  simp only [P, Finset.card_powersetCard, Finset.card_univ]

/-- Averaging `g (S.image τ)` over all permutations `τ : Equiv.Perm α` equals the uniform average
of `g A` over `Finset.powersetCard S.card Finset.univ`. -/
theorem sum_perm_image_eq_avg {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (g : Finset α → ℝ) :
    (∑ τ : Equiv.Perm α, g (S.image τ)) / (Fintype.card (Equiv.Perm α) : ℝ) =
      (∑ A ∈ Finset.powersetCard S.card (Finset.univ : Finset α), g A) /
        (Nat.choose (Fintype.card α) S.card : ℝ) := by
  classical
  let P := Finset.powersetCard S.card (Finset.univ : Finset α)
  let c := (Finset.univ.filter (fun τ : Equiv.Perm α => S.image τ = S)).card
  have hc_pos : 0 < c := Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, by
    simp only [Equiv.Perm.coe_one, Finset.image_id]⟩⟩
  have hchoose_pos : 0 < Nat.choose (Fintype.card α) S.card :=
    Nat.choose_pos (by simpa only [Finset.card_univ] using S.card_le_univ)
  have hsum : ∑ τ : Equiv.Perm α, g (S.image τ) = (c : ℝ) * ∑ A ∈ P, g A := by
    have hfib : ∑ τ ∈ (Finset.univ : Finset (Equiv.Perm α)), g (S.image τ) =
        ∑ A ∈ P, ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm α => S.image τ = A),
          g (S.image τ) :=
      (Finset.sum_fiberwise_of_maps_to (fun τ _ =>
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          Finset.card_image_of_injective _ τ.injective⟩) _).symm
    rw [hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA => ?_
    have hinner : ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm α => S.image τ = A), g (S.image τ) =
        ∑ _τ ∈ Finset.univ.filter (fun τ : Equiv.Perm α => S.image τ = A), g A :=
      Finset.sum_congr rfl fun τ hτ => by rw [(Finset.mem_filter.mp hτ).2]
    rw [hinner, Finset.sum_const, nsmul_eq_mul,
      card_perm_image_eq_const S A S (Finset.mem_powersetCard.mp hA).2 rfl]
  rw [hsum, card_perm_eq_choose_mul_fiber S, Nat.cast_mul]
  change ((c : ℝ) * ∑ A ∈ P, g A) / ((Nat.choose (Fintype.card α) S.card : ℝ) * (c : ℝ)) =
      (∑ A ∈ P, g A) / (Nat.choose (Fintype.card α) S.card : ℝ)
  have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hc_pos)
  have hch_ne : (Nat.choose (Fintype.card α) S.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt hchoose_pos)
  field_simp [hc_ne, hch_ne]

/-- The sum of the Hamming weights of all rows of a matrix equals its total nonzero entry count. -/
theorem sum_row_hammingWeight_eq_matrixNNZ {m n : ℕ} {F : Type*} [Zero F]
    (M : Matrix (Fin m) (Fin n) F) :
    ∑ i : Fin m, hammingWeight (M i) = matrixNNZ M := by
  classical
  unfold hammingWeight matrixNNZ
  simp only [Finset.card_filter]
  convert (Fintype.sum_prod_type (fun p : Fin m × Fin n => if M p.1 p.2 ≠ 0 then 1 else 0)).symm

end Cslib.Circuits.Linear.MatroidGirthLB

end
