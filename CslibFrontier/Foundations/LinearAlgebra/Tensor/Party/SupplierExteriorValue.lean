/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SpanningSector
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The exterior value at a fixed spectral placement

The value in Equation (8.1) is the supremum over nonzero sectors of their biased
spectral prices per copy. Spanning supplies give a nonempty supremum. Without any nonzero
sector, the real supremum takes its default value. The number
of entries bounds the spectral point, and the binomial dimensions bound its logarithm
linearly in the number of copies [OpenAI2026HamiltonianPermanent, Section 8].

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Equation (8.1)][OpenAI2026HamiltonianPermanent]
-/

public section

open Module Finset

namespace Cslib.PartyTensor

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E] {n : ℕ}

/-- A choice of coordinates on the top exterior power. -/
@[expose] noncomputable def topVolume (K E : Type*) [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] : ⋀[K]^(finrank K E) E ≃ₗ[K] K :=
  LinearEquiv.ofFinrankEq _ _ (by simp)

/-- A nonzero fixed-degree sector at a positive number of copies. -/
structure SupplierSectorIndex (A : Fin n → Submodule K E) where
  /-- Number of copies used by the sector. -/
  copies : ℕ
  copies_pos : 0 < copies
  /-- Exterior degree supplied by each input. -/
  degree : Fin n → ℕ
  nonzero : ∃ x, (supplierSector A copies degree (topVolume K (Fin copies → E))).entry x ≠ 0

namespace SupplierSectorIndex

variable {A : Fin n → Submodule K E} (w : SupplierSectorIndex A)

/-- The actual exterior tensor at the copy count and degrees of a nonzero sector. -/
@[expose] noncomputable def tensor : PartyTensor K (Fin n) :=
  supplierSector A w.copies w.degree (topVolume K (Fin w.copies → E))

theorem nonempty_of_spanning (hA : ⨆ i, A i = ⊤) : Nonempty (SupplierSectorIndex A) := by
  obtain ⟨p, hp⟩ := exists_nonzero_supplierSector A hA 1 (topVolume K (Fin 1 → E))
  exact ⟨⟨1, one_pos, p, hp⟩⟩

theorem sum_degree : ∑ i, w.degree i = w.copies * finrank K E := by
  obtain ⟨x, hx⟩ := w.nonzero
  exact sum_degree_of_supplierSector_ne_zero _ _ _ _ x hx

theorem degree_le (i : Fin n) : w.degree i ≤ w.copies * finrank K (A i) := by
  obtain ⟨x, _⟩ := w.nonzero
  have h := (Fintype.card_pos_iff.mpr (⟨x i⟩ : Nonempty (w.tensor.Index i))).ne'
  rw [tensor, card_supplierSector_index] at h
  exact Nat.choose_ne_zero_iff.mp h

/-- Spectral price plus bias credit, divided by the number of copies. -/
@[expose] noncomputable def score (F : SpectralPoint K (Fin n)) (r : ℝ) (θ : Fin n → ℝ) : ℝ :=
  (r * Real.log (F w.tensor) + ∑ i, θ i * w.degree i) / w.copies

theorem score_shift (F : SpectralPoint K (Fin n)) (r : ℝ) (θ : Fin n → ℝ) (t : ℝ) :
    w.score F r (fun i => θ i + t) = w.score F r θ + t * finrank K E := by
  have hd : (∑ i, (w.degree i : ℝ)) = (w.copies : ℝ) * finrank K E := by
    exact_mod_cast w.sum_degree
  simp only [score, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hd]
  field_simp [Nat.ne_of_gt w.copies_pos]
  ring

private theorem log_tensor_le [Nonempty (Fin n)] (F : SpectralPoint K (Fin n)) :
    Real.log (F w.tensor) ≤ ∑ i, (w.copies * finrank K (A i) : ℕ) * Real.log 2 := by
  obtain ⟨x, hx⟩ := w.nonzero
  have hpos : 0 < F w.tensor := zero_lt_one.trans_le (F.toUpperFunctional.one_le hx)
  have hcard (i) : 0 < Fintype.card (w.tensor.Index i) := Fintype.card_pos_iff.mpr ⟨x i⟩
  have hle := Real.log_le_log hpos (F.toUpperFunctional.le_card w.tensor)
  rw [Fintype.card_pi, Nat.cast_prod,
    Real.log_prod (fun i _ => by exact_mod_cast (hcard i).ne')] at hle
  refine hle.trans (Finset.sum_le_sum fun i _ => ?_)
  have hc : (0 : ℝ) < Fintype.card (w.tensor.Index i) := by exact_mod_cast hcard i
  have hu : (Fintype.card (w.tensor.Index i) : ℝ) ≤ (2 : ℝ) ^ (w.copies * finrank K (A i)) := by
    rw [tensor, card_supplierSector_index]
    exact_mod_cast Nat.choose_le_two_pow _ _
  simpa only [Real.log_pow] using Real.log_le_log hc hu

/-- The number of entries bounds the score uniformly in the number of copies.
An empty placement has rate zero. -/
theorem score_le (F : SpectralPoint K (Fin n)) {r : ℝ} (hr : 0 ≤ r) (h0 : n = 0 → r = 0)
    (θ : Fin n → ℝ) : w.score F r θ ≤
      ∑ i, (r * Real.log 2 + |θ i|) * finrank K (A i) := by
  obtain rfl | hn := eq_or_ne n 0
  · simp [score, h0 rfl]
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
  have hprice := mul_le_mul_of_nonneg_left (w.log_tensor_le F) hr
  have hcredit := Finset.sum_le_sum (s := (univ : Finset (Fin n))) fun i _ =>
    mul_le_mul (le_abs_self (θ i)) (show (w.degree i : ℝ) ≤ w.copies * (finrank K (A i) : ℝ)
      by exact_mod_cast w.degree_le i) (Nat.cast_nonneg _) (abs_nonneg _)
  apply (div_le_iff₀ (Nat.cast_pos.mpr w.copies_pos : (0 : ℝ) < w.copies)).mpr
  refine (add_le_add hprice hcredit).trans_eq ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

end SupplierSectorIndex

/-- The exterior supplier value at a fixed placement, with the spectral point and rate at
that placement as parameters [OpenAI2026HamiltonianPermanent, Equation (8.1)]. -/
@[expose] noncomputable def supplierExteriorValue (A : Fin n → Submodule K E)
    (F : SpectralPoint K (Fin n)) (r : ℝ) (θ : Fin n → ℝ) : ℝ :=
  ⨆ w : SupplierSectorIndex A, w.score F r θ

variable (A : Fin n → Submodule K E) (F : SpectralPoint K (Fin n)) {r : ℝ}

private theorem bddAbove_sectorScores (h0 : n = 0 → r = 0) (θ : Fin n → ℝ) :
    BddAbove (Set.range fun w : SupplierSectorIndex A => w.score F r θ) := by
  refine ⟨_, Set.forall_mem_range.mpr (fun w => le_trans ?_
    (w.score_le F (abs_nonneg r) (fun h => by rw [h0 h, abs_zero]) θ))⟩
  by_cases hn : n = 0
  · simp [h0 hn]
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
  obtain ⟨x, hx⟩ := w.nonzero
  change w.tensor.entry x ≠ 0 at hx
  exact div_le_div_of_nonneg_right (add_le_add_left (mul_le_mul_of_nonneg_right
    (le_abs_self r) (Real.log_nonneg (F.toUpperFunctional.one_le hx))) _) (Nat.cast_nonneg _)

/-- For spanning suppliers the real value is a least upper bound of the actual sector scores. -/
theorem isLUB_supplierExteriorValue (hA : ⨆ i, A i = ⊤) (h0 : n = 0 → r = 0)
    (θ : Fin n → ℝ) : IsLUB (Set.range fun w : SupplierSectorIndex A => w.score F r θ)
      (supplierExteriorValue A F r θ) := by
  have := SupplierSectorIndex.nonempty_of_spanning hA
  exact isLUB_csSup (Set.range_nonempty _) (bddAbove_sectorScores A F h0 θ)

/-- Every nonzero sector gives a lower bound on the value. -/
theorem SupplierSectorIndex.score_le_value (w : SupplierSectorIndex A)
    (h0 : n = 0 → r = 0) (θ : Fin n → ℝ) : w.score F r θ ≤ supplierExteriorValue A F r θ :=
  le_ciSup (bddAbove_sectorScores A F h0 θ) w

/-- Increasing the bias at any subset of sites can only increase the exterior value. -/
theorem supplierExteriorValue_mono_bias (hA : ⨆ i, A i = ⊤) (h0 : n = 0 → r = 0)
    {θ θ' : Fin n → ℝ} (hθ : θ ≤ θ') :
    supplierExteriorValue A F r θ ≤ supplierExteriorValue A F r θ' := by
  have := SupplierSectorIndex.nonempty_of_spanning hA
  apply ciSup_le
  intro w
  refine le_trans ?_ (w.score_le_value A F h0 θ')
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact add_le_add le_rfl (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (hθ i) (Nat.cast_nonneg _))

/-- Shifting all the biases by the same amount adds that amount times the target dimension. -/
theorem supplierExteriorValue_shift (hA : ⨆ i, A i = ⊤) (h0 : n = 0 → r = 0)
    (θ : Fin n → ℝ) (t : ℝ) :
    supplierExteriorValue A F r (fun i => θ i + t) =
      supplierExteriorValue A F r θ + t * finrank K E := by
  have := SupplierSectorIndex.nonempty_of_spanning hA
  apply le_antisymm
  · refine ciSup_le fun w => ?_
    rw [w.score_shift]
    exact add_le_add (w.score_le_value A F h0 θ) le_rfl
  · apply le_sub_iff_add_le.mp
    apply ciSup_le
    intro w
    rw [le_sub_iff_add_le, ← w.score_shift]
    exact w.score_le_value A F h0 _

/-- Enlarging subspaces preserves each nonzero sector and can only increase its spectral
price. Taking the supremum gives monotonicity for the exterior value. -/
theorem supplierExteriorValue_mono (B : Fin n → Submodule K E) (hAB : ∀ i, A i ≤ B i)
    (hA : ⨆ i, A i = ⊤) (hr : 0 ≤ r) (h0 : n = 0 → r = 0) (θ : Fin n → ℝ) :
    supplierExteriorValue A F r θ ≤ supplierExteriorValue B F r θ := by
  have := SupplierSectorIndex.nonempty_of_spanning hA
  apply ciSup_le
  intro w
  let T := supplierSector B w.copies w.degree (topVolume K (Fin w.copies → E))
  have hle : w.tensor ≤ T := supplierSector_mono hAB _ _ _
  obtain ⟨x, hx⟩ := w.nonzero
  change w.tensor.entry x ≠ 0 at hx
  obtain ⟨_, hnz⟩ := (CoveredBy.single hle).exists_entry_ne_zero hx
  let v : SupplierSectorIndex B := ⟨w.copies, w.copies_pos, w.degree, hnz⟩
  refine le_trans ?_ (v.score_le_value B F h0 θ)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg w.copies)
  apply add_le_add _ le_rfl
  change r * Real.log (F w.tensor) ≤ r * Real.log (F T)
  by_cases hn : n = 0
  · simp [h0 hn]
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  exact mul_le_mul_of_nonneg_left (Real.log_le_log
    (zero_lt_one.trans_le (F.toUpperFunctional.one_le hx)) (F.monotone hle)) hr

/-- At a fixed placement the exterior value changes by at most the target dimension
times the largest change in bias. -/
theorem dist_supplierExteriorValue_le (hA : ⨆ i, A i = ⊤) (h0 : n = 0 → r = 0)
    (θ θ' : Fin n → ℝ) :
    dist (supplierExteriorValue A F r θ) (supplierExteriorValue A F r θ') ≤
      dist θ θ' * finrank K E := by
  have bound (a b : Fin n → ℝ) : supplierExteriorValue A F r a ≤
      supplierExteriorValue A F r b + dist a b * finrank K E := by
    rw [← supplierExteriorValue_shift A F hA h0]
    apply supplierExteriorValue_mono_bias A F hA h0
    intro i
    have h := dist_le_pi_dist a b i
    rw [Real.dist_eq] at h
    linarith [(abs_le.mp h).2]
  have h := bound θ' θ
  rw [dist_comm θ' θ] at h
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith, by linarith [bound θ θ']⟩

end Cslib.PartyTensor
