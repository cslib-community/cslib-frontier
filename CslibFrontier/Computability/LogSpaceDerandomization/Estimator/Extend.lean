/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.HierarchyTaskData
public import CslibFrontier.Computability.LogSpaceDerandomization.PilotCorrection

/-!
# Extension of a matrix by zero

A stage of the exact hierarchy has its vertices in an initial segment of a prime field. Its matrix
is extended by zero, and the detectors, the pilot and the corrections of the extension are the
extensions of those of the matrix.

## Main definitions

* `Matrix.extendZero`: the extension of a matrix along an embedding.

## Main results

* `Matrix.columnDetector_extendZero`: the detector of an extension.
* `Matrix.pilot_extendZero`, `Matrix.HierarchyParams.pilot_extendZero`: the pilot.
* `Matrix.HierarchyParams.correctionIter_extendZero`,
  `Matrix.HierarchyParams.residual_extendZero`: the correction and the residual.
-/

public section

open Finset Cslib
open scoped BigOperators

namespace Matrix

variable {W V : Type*} (e : W ↪ V)

open Classical in
/-- The extension of a vector by zero. -/
@[expose] noncomputable def extendVec (v : W → ℝ) (x : V) : ℝ :=
  if h : ∃ a, e a = x then v h.choose else 0

open Classical in
/-- The extension of a matrix by zero. -/
@[expose] noncomputable def extendZero (G : Matrix W W ℝ) : Matrix V V ℝ :=
  of fun x y => if h : (∃ a, e a = x) ∧ ∃ b, e b = y then G h.1.choose h.2.choose else 0

variable {e}

@[simp] theorem extendVec_apply (v : W → ℝ) (a : W) : extendVec e v (e a) = v a := by
  have h : ∃ b, e b = e a := ⟨a, rfl⟩
  rw [extendVec, dite_eq_left h, e.injective h.choose_spec]

theorem extendVec_of_not (v : W → ℝ) {x : V} (h : ¬∃ a, e a = x) : extendVec e v x = 0 := by
  rw [extendVec, dite_eq_right h]

@[simp] theorem extendZero_apply (G : Matrix W W ℝ) (a b : W) :
    extendZero e G (e a) (e b) = G a b := by
  have h : (∃ a', e a' = e a) ∧ ∃ b', e b' = e b := ⟨⟨a, rfl⟩, b, rfl⟩
  rw [extendZero, of_apply, dite_eq_left h, e.injective h.1.choose_spec,
    e.injective h.2.choose_spec]

theorem extendZero_of_not_left (G : Matrix W W ℝ) {x : V} (y : V) (h : ¬∃ a, e a = x) :
    extendZero e G x y = 0 := by
  rw [extendZero, of_apply, dite_eq_right fun h' => h h'.1]

theorem extendZero_of_not_right (G : Matrix W W ℝ) (x : V) {y : V} (h : ¬∃ b, e b = y) :
    extendZero e G x y = 0 := by
  rw [extendZero, of_apply, dite_eq_right fun h' => h h'.2]

/-- A matrix that agrees with `G` on the image and vanishes elsewhere is its extension. -/
theorem eq_extendZero {G : Matrix W W ℝ} {G' : Matrix V V ℝ} (h : ∀ a b, G' (e a) (e b) = G a b)
    (hl : ∀ x y, (¬∃ a, e a = x) → G' x y = 0) (hr : ∀ x y, (¬∃ b, e b = y) → G' x y = 0) :
    G' = extendZero e G := by
  ext x y
  by_cases hx : ∃ a, e a = x
  · by_cases hy : ∃ b, e b = y
    · obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      rw [h, extendZero_apply]
    · rw [hr x y hy, extendZero_of_not_right G x hy]
  · rw [hl x y hx, extendZero_of_not_left G y hx]

theorem extendZero_add (G H : Matrix W W ℝ) :
    extendZero e (G + H) = extendZero e G + extendZero e H := by
  refine (eq_extendZero (fun a b => ?_) (fun x y hx => ?_) fun x y hy => ?_).symm
  · simp
  · rw [Matrix.add_apply, extendZero_of_not_left G _ hx, extendZero_of_not_left H _ hx, add_zero]
  · rw [Matrix.add_apply, extendZero_of_not_right G _ hy, extendZero_of_not_right H _ hy, add_zero]

theorem extendZero_sub (G H : Matrix W W ℝ) :
    extendZero e (G - H) = extendZero e G - extendZero e H := by
  refine (eq_extendZero (fun a b => ?_) (fun x y hx => ?_) fun x y hy => ?_).symm
  · simp
  · rw [Matrix.sub_apply, extendZero_of_not_left G _ hx, extendZero_of_not_left H _ hx, sub_zero]
  · rw [Matrix.sub_apply, extendZero_of_not_right G _ hy, extendZero_of_not_right H _ hy, sub_zero]

theorem extendZero_zero : extendZero e (0 : Matrix W W ℝ) = 0 :=
  (eq_extendZero (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ _ _ => rfl).symm

variable [Fintype W] [Fintype V]

/-- A sum over the vertices of a function that vanishes off the image. -/
theorem sum_eq_sum_image (f : V → ℝ) (h : ∀ x, (¬∃ a, e a = x) → f x = 0) :
    ∑ x, f x = ∑ a, f (e a) := by
  rw [← sum_map univ e f]
  exact (sum_subset (subset_univ _) fun x _ hx => h x fun ⟨a, ha⟩ =>
    hx (mem_map.2 ⟨a, mem_univ _, ha⟩)).symm

theorem extendZero_mul (G H : Matrix W W ℝ) :
    extendZero e (G * H) = extendZero e G * extendZero e H := by
  refine (eq_extendZero (fun a b => ?_) (fun x y hx => ?_) fun x y hy => ?_).symm
  · rw [Matrix.mul_apply, Matrix.mul_apply, sum_eq_sum_image (e := e) _ fun z hz => by
      rw [extendZero_of_not_left H _ hz, mul_zero]]
    simp only [extendZero_apply]
  · exact sum_eq_zero fun z _ => by
      change extendZero e G x z * extendZero e H z y = 0
      rw [extendZero_of_not_left G _ hx, zero_mul]
  · exact sum_eq_zero fun z _ => by
      change extendZero e G x z * extendZero e H z y = 0
      rw [extendZero_of_not_right H _ hy, mul_zero]

open Classical in
/-- The `k`-th largest value of a function that vanishes off the image. -/
theorem kthLargest_image (e : W ↪ V) {k : ℕ} (hk : 0 < k) (Q : V → Prop) (f : V → ℝ)
    (h : ∀ x, (¬∃ a, e a = x) → f x = 0) :
    kthLargest k ({x | Q x} : Finset V) f = kthLargest k ({a | Q (e a)} : Finset W) (f ∘ e) := by
  refine eq_of_forall_lt_iff fun t => ?_
  rcases lt_or_ge t 0 with ht | ht
  · exact ⟨fun _ => ht.trans_le kthLargest_nonneg, fun _ => ht.trans_le kthLargest_nonneg⟩
  · rw [lt_kthLargest_iff hk ht, lt_kthLargest_iff hk ht]
    have hcard : #{x ∈ ({x | Q x} : Finset V) | t < f x} =
        #{a ∈ ({a | Q (e a)} : Finset W) | t < (f ∘ e) a} := by
      rw [← card_map e]
      congr 1
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_map, Function.comp_apply]
      constructor
      · rintro ⟨hQ, hx⟩
        by_cases hi : ∃ a, e a = x
        · obtain ⟨a, rfl⟩ := hi
          exact ⟨a, ⟨hQ, hx⟩, rfl⟩
        · rw [h x hi] at hx
          exact (hx.not_ge ht).elim
      · rintro ⟨a, ha, rfl⟩
        exact ha
    rw [hcard]

section Detector

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {X : ι → V → Prop} {Y : κ → V → Prop}
  {ϕ ρ : ℝ → ℝ} {J K : ℕ} {f : ℝ}

omit [Fintype κ] in
open Classical in
theorem rowGate_extendZero (hK : 0 < K) (G : Matrix W W ℝ) (t : κ) (a : W) :
    rowGate ρ K f (extendZero e G) ({w | Y t w} : Finset V) (e a) =
      rowGate ρ K f G ({w | Y t (e w)} : Finset W) a := by
  unfold rowGate
  rw [kthLargest_image e hK (Y t) _ fun x hx => by rw [extendZero_of_not_right G _ hx, zero_div]]
  simp [Function.comp_def]

open Classical in
/-- The detector of an extension by zero. -/
theorem columnDetector_extendZero (hJ : 0 < J) (hK : 0 < K) (hϕ : ϕ 0 = 0) (G : Matrix W W ℝ) :
    columnDetector X Y ϕ ρ J K f (extendZero e G) =
      extendVec e (columnDetector (fun s a => X s (e a)) (fun t a => Y t (e a)) ϕ ρ J K f G) := by
  funext y
  by_cases hy : ∃ b, e b = y
  · obtain ⟨b, rfl⟩ := hy
    rw [extendVec_apply]
    unfold columnDetector
    refine expect_congr rfl fun s _ => expect_congr rfl fun t _ => ?_
    unfold detectorTrial
    rw [kthLargest_image e hJ (X s) _ fun x hx => by
      rw [extendZero_of_not_left G _ hx, zero_div, hϕ, zero_mul]]
    refine kthLargest_congr fun a _ => ?_
    simp only [Function.comp_apply, extendZero_apply, rowGate_extendZero hK]
  · rw [extendVec_of_not _ hy]
    unfold columnDetector
    refine expect_eq_zero fun s _ => expect_eq_zero fun t _ => ?_
    unfold detectorTrial
    refine le_antisymm (kthLargest_le le_rfl fun x _ => ?_) kthLargest_nonneg
    rw [extendZero_of_not_right G _ hy, zero_div, hϕ, zero_mul]

end Detector

section Pilot

variable {c γ : ℝ → ℝ} {U : Matrix V V ℝ → V → ℝ} {U' : Matrix W W ℝ → W → ℝ}

/-- The pilot of an extension by zero. -/
theorem pilot_extendZero (hc : c 0 = 0) (hU : ∀ G, U (extendZero e G) = extendVec e (U' G))
    (C : Matrix W W ℝ) (i : ℕ) :
    pilotCorrection c γ U (extendZero e C) i = extendZero e (pilotCorrection c γ U' C i) ∧
      ∀ a, pilotMax c γ U (extendZero e C) i (e a) = pilotMax c γ U' C i a := by
  induction i with
  | zero => exact ⟨by simp [extendZero_zero], fun a => by simp⟩
  | succ i ih =>
    have hin : extendZero e C + pilotCorrection c γ U (extendZero e C) i * extendZero e C =
        extendZero e (C + pilotCorrection c γ U' C i * C) := by
      rw [ih.1, extendZero_add, extendZero_mul]
    have hmax (a : W) : pilotMax c γ U (extendZero e C) (i + 1) (e a) =
        pilotMax c γ U' C (i + 1) a := by
      rw [pilotMax_succ, pilotMax_succ, Pi.sup_apply, Pi.sup_apply, ih.2]
      congr 1
      rw [pilotInput, hin, hU, extendVec_apply, pilotInput]
    refine ⟨?_, hmax⟩
    refine eq_extendZero (fun a b => ?_) (fun x y hx => ?_) fun x y hy => ?_
    · rw [pilotCorrection_succ_apply, pilotCorrection_succ_apply, hmax, pilotInput, hin,
        extendZero_apply, pilotInput]
    · rw [pilotCorrection_succ_apply, pilotInput, hin, extendZero_of_not_left _ _ hx, hc,
        zero_mul]
    · rw [pilotCorrection_succ_apply, pilotInput, hin, extendZero_of_not_right _ _ hy, hc,
        zero_mul]

/-- The correction of an extension by zero, for multipliers that agree on the image. -/
theorem cutoffCorrectionIter_extendZero {φ : V → ℝ → ℝ} {φ' : W → ℝ → ℝ} (h0 : ∀ y, φ y 0 = 0)
    (hφ : ∀ a t, φ (e a) t = φ' a t) (C : Matrix W W ℝ) (i : ℕ) :
    cutoffCorrectionIter φ (extendZero e C) i =
      extendZero e (cutoffCorrectionIter φ' C i) := by
  induction i with
  | zero => exact extendZero_zero.symm
  | succ i ih =>
    have hin : extendZero e C + cutoffCorrectionIter φ (extendZero e C) i * extendZero e C =
        extendZero e (C + cutoffCorrectionIter φ' C i * C) := by
      rw [ih, extendZero_add, extendZero_mul]
    refine eq_extendZero (fun a b => ?_) (fun x y hx => ?_) fun x y hy => ?_
    · simp only [cutoffCorrectionIter_succ, cutoffCorrection, of_apply, hin, extendZero_apply, hφ]
    · simp only [cutoffCorrectionIter_succ, cutoffCorrection, of_apply, hin,
        extendZero_of_not_left _ _ hx, h0]
    · simp only [cutoffCorrectionIter_succ, cutoffCorrection, of_apply, hin,
        extendZero_of_not_right _ _ hy, h0]

end Pilot

namespace HierarchyParams

variable {q cπ Cπ Cpair Cvar : ℝ} (P : HierarchyParams q cπ Cπ Cpair Cvar) {ι κ : Type*}
  [Fintype ι] [Fintype κ] (X : ι → V → Prop) (Y : κ → V → Prop) (f : ℝ) (C : Matrix W W ℝ)
  (hK : 0 < P.K)

theorem Q_zero : P.Q 0 = 0 :=
  le_antisymm ((P.Q_le 0).trans (max_le (by linarith [P.θ_pos]) le_rfl)) (P.Q_nonneg 0)

theorem cutoff_zero : P.cutoff f 0 = 0 := by rw [cutoff_apply, zero_div, Q_zero, mul_zero]

theorem ϕ_at_zero : P.ϕ 0 = 0 := P.ϕ_zero 0 P.δ₀_pos.le

include hK

open Classical in
theorem pilot_extendZero (a : W) : P.pilot X Y f (extendZero e C) (e a) =
    P.pilot (fun s a => X s (e a)) (fun t a => Y t (e a)) f C a := by
  rw [pilot_eq, pilot_eq]
  exact (Matrix.pilot_extendZero (P.cutoff_zero f)
    (fun G => columnDetector_extendZero P.J_pos hK P.ϕ_at_zero G) C P.k).2 a

open Classical in
theorem correctionIter_extendZero (i : ℕ) : P.correctionIter X Y f (extendZero e C) i =
    extendZero e (P.correctionIter (fun s a => X s (e a)) (fun t a => Y t (e a)) f C i) :=
  cutoffCorrectionIter_extendZero (fun y => by rw [cutoff_zero, zero_mul])
    (fun a t => by rw [pilot_extendZero P X Y f C hK]) C i

open Classical in
theorem correction_extendZero : P.correction X Y f (extendZero e C) =
    extendZero e (P.correction (fun s a => X s (e a)) (fun t a => Y t (e a)) f C) := by
  rw [← correctionIter_last, ← correctionIter_last, correctionIter_extendZero P X Y f C hK]

open Classical in
theorem residual_extendZero : P.residual X Y f (extendZero e C) =
    extendZero e (P.residual (fun s a => X s (e a)) (fun t a => Y t (e a)) f C) := by
  rw [residual_eq, residual_eq, correction_extendZero P X Y f C hK, ← extendZero_mul,
    ← extendZero_sub, ← extendZero_add]

end HierarchyParams

end Matrix
