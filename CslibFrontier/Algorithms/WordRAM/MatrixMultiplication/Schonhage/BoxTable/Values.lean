/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.BoxValues
public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Meaning
public import Mathlib.Data.Nat.Count
import CslibFrontier.Foundations.Data.Finset.Lowest
import CslibFrontier.Foundations.Data.Nat.RadixUpdate
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.UpdateSimp

/-!
# Combinatorial model and values for shared native box tables

Decimal leaf numbering, directory-slot eligibility, compact catalogue-prefix state,
slot-cube indexing, child recurrences, and signed box values for the shared native
box table. Level zero is least significant and the P0 digit is nine.

## Main definitions

* `BoxTable.leafAt`: leaf decoded from a decimal index in `Fin (10 ^ L)`.
* `BoxTable.Eligible`: eligibility predicate for canonical box directory slots.
* `BoxTable.slotCube`: canonical cube indexed by an eligible directory slot.
* `BoxTable.slotValue`: signed value of a box indexed by its directory slot.

## Main results

* `BoxTable.count_eligible_eq_card_boxes`: eligible slots count the canonical boxes.
* `BoxTable.boxValue_eq_sum_childSlots`: recurrence summing ten smaller-star child slots.
* `BoxTable.slotValue_encoding`: connects `slotValue` to the canonical leaf encodings.

## References

The canonical boxes and recurrence are adapted from [AlmanWilliams2026, Section 4.2]
through `BoxValues`. The shared dense directory and compact slot numbering are an
original native representation distinct from the per-tile trie.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxTable

section

open Finset Cslib.Algorithms.MatrixMultiplication.Schonhage

/-- Decode a complete leaf using the existing native encoder's finite digit dictionary. -/
@[expose] def leafAt {L : ℕ} (c : Fin (10 ^ L)) : Leaf L :=
  fun ℓ => DigitCodes.termDigits (finFunctionFinEquiv.symm c ℓ)

/-- Decoding and re-encoding uses the same actual flat array position. -/
@[simp] theorem leafIndex_leafAt {L : ℕ} (c : Fin (10 ^ L)) :
    Encoding.leafIndex (leafAt c) = c := by
  simp [Encoding.leafIndex, leafAt]

/-- Decoding an existing leaf index recovers every original term. -/
@[simp] theorem leafAt_leafIndex {L : ℕ} (τ : Leaf L) :
    leafAt (Encoding.leafIndex τ) = τ := by
  funext ℓ
  simp [leafAt, Encoding.leafIndex]

/-- The raw decimal digit at a level, in the existing least-significant-first layout. -/
@[expose] def digitAt (c k : ℕ) : ℕ := c / 10 ^ k % 10

/-- Number of P0 digits in the first `k` levels. -/
@[expose] def population (c k : ℕ) : ℕ := Nat.count (fun i => digitAt c i = 9) k

/-- The e-th P0 place value found by the scan; zero until that occurrence has been found. -/
@[expose] def starStride (c e : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    if digitAt c k = 9 ∧ population c k + 1 = e then 10 ^ k else starStride c e k

/-- A leaf uses P0 at a level precisely when the actual native digit is nine. -/
theorem leafAt_eq_P0_iff {L : ℕ} (c : Fin (10 ^ L)) (ℓ : Fin L) :
    leafAt c ℓ = .P0 ↔ digitAt c.val ℓ.val = 9 := by
  have hd := finFunctionFinEquiv_symm_apply_val c ℓ
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' := congrArg DigitCodes.termDigits.symm h
    simp only [leafAt, Equiv.symm_apply_apply] at h'
    simp [digitAt, ← hd, show finFunctionFinEquiv.symm c ℓ = 9 from h']
  · have h' : finFunctionFinEquiv.symm c ℓ = 9 := Fin.ext (hd.trans h)
    simp [leafAt, h', DigitCodes.termDigits, DigitCodes.termAt]

/-- A prefix scan counts precisely the P0 coordinates below its native level. -/
theorem population_eq_card_P0Levels_filter {L k : ℕ} (c : Fin (10 ^ L)) (hk : k ≤ L) :
    population c.val k = ((P0Levels (leafAt c)).filter fun ℓ => ℓ.val < k).card := by
  rw [population, Nat.count_eq_card_filter_range]
  have hmap : (range k) = ((univ : Finset (Fin L)).map Fin.valEmbedding).filter (· < k) := by
    rw [Fin.map_valEmbedding_univ, Nat.Iio_eq_range]
    ext i
    simp only [mem_range, mem_filter, and_iff_right_of_imp (fun h : i < k => h.trans_le hk)]
  rw [hmap, filter_filter, filter_map, card_map]
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, Function.comp_apply,
    Fin.valEmbedding_apply, mem_P0Levels, leafAt_eq_P0_iff, and_comm]

/-- The scan's population is the existing finite P0-coordinate cardinality. -/
theorem population_eq_card_P0Levels {L : ℕ} (c : Fin (10 ^ L)) :
    population c.val L = (P0Levels (leafAt c)).card := by
  rw [population_eq_card_P0Levels_filter c le_rfl, filter_true_of_mem]
  exact fun i _ => i.isLt

/-- No scan prefix contains more P0 digits than scanned levels. -/
theorem population_le (c k : ℕ) : population c k ≤ k := Nat.count_le _

@[simp] theorem population_zero (c : ℕ) : population c 0 = 0 := rfl

/-- Extend the ordinary Mathlib count by the next native digit test. -/
theorem population_succ (c k : ℕ) :
    population c (k + 1) = population c k + if digitAt c k = 9 then 1 else 0 := by
  simp [population, Nat.count_succ]

/-- A recorded stride fits below the final power used by the scan. -/
theorem starStride_le (c e k : ℕ) : starStride c e k ≤ 10 ^ k := by
  induction k with
  | zero => simp [starStride]
  | succ k ih =>
    rw [starStride]
    split
    · exact Nat.pow_le_pow_right (by decide) (by omega)
    · exact ih.trans (Nat.pow_le_pow_right (by decide) (by omega))

/-- Once the e-th P0 coordinate is reached, later digits preserve its exact place value. -/
theorem starStride_of_rank {c e j k : ℕ} (hjk : j < k)
    (hd : digitAt c j = 9) (hrank : population c (j + 1) = e) :
    starStride c e k = 10 ^ j := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne j k with rfl | hj
    · have hr : population c j + 1 = e := by simpa [population_succ, hd] using hrank
      simp [starStride, hd, hr]
    · have hmono : e ≤ population c k := hrank ▸ Nat.count_monotone _ (by omega)
      rw [starStride, ite_eq_right (by omega : ¬(digitAt c k = 9 ∧ population c k + 1 = e))]
      exact ih (by omega)

end

section

/-- A slot denotes a canonical box when its star count fits its completion's P0 population. -/
@[expose] def Eligible (L H s : ℕ) : Prop :=
  s / 10 ^ L ≤ population (s % 10 ^ L) L ∧ population (s % 10 ^ L) L ≤ H

instance (L H s : ℕ) : Decidable (Eligible L H s) :=
  inferInstanceAs (Decidable (s / 10 ^ L ≤ population (s % 10 ^ L) L ∧
    population (s % 10 ^ L) L ≤ H))

/-- Offset-one compact index, leaving zero for invalid slots. -/
@[expose] def directoryWord (L H s : ℕ) : ℕ :=
  if Eligible L H s then Nat.count (Eligible L H) s + 1 else 0

/-- The completed leaf code stored in a compact record. -/
@[expose] def recordCode (L s : ℕ) : ℕ := s % 10 ^ L

/-- The exact star count stored in a compact record. -/
@[expose] def recordStars (L s : ℕ) : ℕ := s / 10 ^ L

/-- The place value used by actual ten-child native lookups. -/
@[expose] def recordStride (L s : ℕ) : ℕ :=
  starStride (recordCode L s) (recordStars L s) L

/-- The four stores made for a valid slot, or the one zero store for an invalid slot. -/
@[expose] def catalogueWrite (L H D R s : ℕ) (μ : ℕ → ℕ) : ℕ → ℕ :=
  let ν := Function.update μ (D + s) (directoryWord L H s)
  if Eligible L H s then
    let p := R + 3 * Nat.count (Eligible L H) s
    Function.update (Function.update (Function.update ν p (recordCode L s))
      (p + 1) (recordStars L s)) (p + 2) (recordStride L s)
  else ν

/-- Readback of every completed slot and compact record, with the exact written-prefix frame. -/
structure CataloguePrefix (L H D R s : ℕ) (initial current : ℕ → ℕ) : Prop where
  /-- All visited directory slots have been assigned, even when invalid. -/
  directory : ∀ i < s, current (D + i) = directoryWord L H i
  /-- Every emitted record contains the original completed leaf index. -/
  code : ∀ i < s, Eligible L H i →
    current (R + 3 * Nat.count (Eligible L H) i) = recordCode L i
  /-- Every emitted record contains its exact star count. -/
  stars : ∀ i < s, Eligible L H i →
    current (R + 3 * Nat.count (Eligible L H) i + 1) = recordStars L i
  /-- Every emitted record contains the computed highest-star place value. -/
  stride : ∀ i < s, Eligible L H i →
    current (R + 3 * Nat.count (Eligible L H) i + 2) = recordStride L i
  /-- No word outside the actually written prefixes has changed. -/
  frame : ∀ a, ¬(D ≤ a ∧ a < D + s) →
    ¬(R ≤ a ∧ a < R + 3 * Nat.count (Eligible L H) s) → current a = initial a

/-- No initial zero-memory premise is needed at the empty prefix. -/
theorem CataloguePrefix.zero (L H D R : ℕ) (μ : ℕ → ℕ) :
    CataloguePrefix L H D R 0 μ μ := by
  constructor <;> simp

private theorem catalogueWrite_of_ne {L H D R s a : ℕ} {ν : ℕ → ℕ} (had : a ≠ D + s)
    (har : Eligible L H s →
      ¬(R + 3 * Nat.count (Eligible L H) s ≤ a ∧ a < R + 3 * Nat.count (Eligible L H) s + 3)) :
    catalogueWrite L H D R s ν a = ν a := by
  dsimp only [catalogueWrite]
  by_cases hv : Eligible L H s
  · have := har hv
    update_simp
  · update_simp

/-- The actual slot and descriptor writes extend the readback invariant by one slot. -/
theorem CataloguePrefix.step {L H D R s : ℕ} {μ ν : ℕ → ℕ}
    (h : CataloguePrefix L H D R s μ ν)
    (hs : s < (H + 1) * 10 ^ L) (hsep : D + (H + 1) * 10 ^ L ≤ R) :
    CataloguePrefix L H D R (s + 1) μ (catalogueWrite L H D R s ν) := by
  have hcount : Nat.count (Eligible L H) s ≤ s := Nat.count_le _
  have hlt (i : ℕ) (hi : i < s) (hp : Eligible L H i) :
      Nat.count (Eligible L H) i < Nat.count (Eligible L H) s :=
    Nat.count_strict_mono hp hi
  refine ⟨fun i hi => ?_, fun i hi hp => ?_, fun i hi hp => ?_, fun i hi hp => ?_,
    fun a hd hr => ?_⟩
  · rcases eq_or_ne i s with rfl | his
    · dsimp only [catalogueWrite]
      update_simp
    · rw [catalogueWrite_of_ne (by omega) (by omega)]; exact h.directory i (by omega)
  · rcases eq_or_ne i s with rfl | his
    · simp [catalogueWrite, hp]
    · have := hlt i (by omega) hp
      rw [catalogueWrite_of_ne (by omega) (by omega)]; exact h.code i (by omega) hp
  · rcases eq_or_ne i s with rfl | his
    · simp [catalogueWrite, hp]
    · have := hlt i (by omega) hp
      rw [catalogueWrite_of_ne (by omega) (by omega)]; exact h.stars i (by omega) hp
  · rcases eq_or_ne i s with rfl | his
    · simp [catalogueWrite, hp]
    · have := hlt i (by omega) hp
      rw [catalogueWrite_of_ne (by omega) (by omega)]; exact h.stride i (by omega) hp
  · by_cases hv : Eligible L H s
    · have := Nat.count_succ_eq_succ_count hv
      rw [catalogueWrite_of_ne (by omega) (by omega)]; exact h.frame a (by omega) (by omega)
    · have hn := Nat.count_succ_eq_count hv
      rw [catalogueWrite_of_ne (by omega) (fun h => (hv h).elim)]
      exact h.frame a (by omega) (by simpa only [hn] using hr)

end

section

open Finset Cslib.Algorithms.MatrixMultiplication.Schonhage

/-- Completed leaf represented by a raw directory slot. -/
@[expose] def completionAt (L s : ℕ) : Leaf L :=
  leafAt ⟨recordCode L s, Nat.mod_lt _ (pow_pos (by decide) L)⟩

/-- Canonical cube represented by the slot's star count and completed leaf. -/
@[expose] def slotCube (L s : ℕ) : Cube L := starLowest (recordStars L s) (completionAt L s)

/-- Recover the unique raw directory slot of a canonical box. -/
@[expose] def cubeSlot {L : ℕ} (π : Cube L) : ℕ :=
  π.starLevels.card * 10 ^ L + (Encoding.leafIndex π.starsToP0).val

@[simp] theorem recordCode_slot {L : ℕ} (e : ℕ) (c : Fin (10 ^ L)) :
    recordCode L (e * 10 ^ L + c.val) = c.val := by
  simp [recordCode, Nat.add_mod, Nat.mod_eq_of_lt c.isLt]

@[simp] theorem recordStars_slot {L : ℕ} (e : ℕ) (c : Fin (10 ^ L)) :
    recordStars L (e * 10 ^ L + c.val) = e := by
  unfold recordStars
  stride_omega [c.isLt]

@[simp] theorem completionAt_slot {L : ℕ} (e : ℕ) (c : Fin (10 ^ L)) :
    completionAt L (e * 10 ^ L + c.val) = leafAt c := by
  simp [completionAt]

private theorem completion_population (L s : ℕ) :
    (P0Levels (completionAt L s)).card = population (recordCode L s) L :=
  (population_eq_card_P0Levels ⟨recordCode L s, Nat.mod_lt _ (pow_pos (by decide) L)⟩).symm

/-- An eligible slot denotes a box with the original finite box predicate. -/
theorem slotCube_isBox {L m t s : ℕ} (h : Eligible L (m - t) s) :
    IsBox m t (slotCube L s) := by
  apply isBox_starLowest
  exact (completion_population L s).trans_le h.2

/-- Eligibility ensures that starring does not saturate before its supplied star count. -/
theorem slotCube_star_count {L H s : ℕ} (h : Eligible L H s) :
    (slotCube L s).starLevels.card = recordStars L s := by
  rw [slotCube, starLevels_starLowest, card_lowest, completion_population]
  exact min_eq_left h.1

/-- Completing a slot cube recovers its original completed leaf. -/
@[simp] theorem starsToP0_slotCube (L s : ℕ) :
    (slotCube L s).starsToP0 = completionAt L s := starsToP0_starLowest _ _

/-- Recovering an eligible slot's key returns that exact slot. -/
theorem cubeSlot_slotCube {L H s : ℕ} (h : Eligible L H s) :
    cubeSlot (slotCube L s) = s := by
  rw [cubeSlot, slotCube_star_count h, starsToP0_slotCube, completionAt, leafIndex_leafAt]
  simpa only [recordStars, recordCode, Nat.mul_comm] using Nat.div_add_mod s (10 ^ L)

/-- Every finite box has a raw slot in the allocated directory. -/
theorem cubeSlot_lt {L m t : ℕ} {π : Cube L} (hπ : IsBox m t π) :
    cubeSlot π < (m - t + 1) * 10 ^ L := by
  have he : π.starLevels.card ≤ m - t := (Nat.le_add_right _ _).trans hπ.1
  unfold cubeSlot
  stride_omega [(Encoding.leafIndex π.starsToP0).isLt]

/-- A box's recovered slot satisfies both actual digit-loop eligibility tests. -/
theorem eligible_cubeSlot {L m t : ℕ} {π : Cube L} (hπ : IsBox m t π) :
    Eligible L (m - t) (cubeSlot π) := by
  change recordStars L (cubeSlot π) ≤ population (recordCode L (cubeSlot π)) L ∧
    population (recordCode L (cubeSlot π)) L ≤ m - t
  rw [cubeSlot, recordStars_slot, recordCode_slot, population_eq_card_P0Levels,
    leafAt_leafIndex, card_P0Levels_starsToP0]
  exact ⟨Nat.le_add_right _ _, hπ.1⟩

/-- A recovered key denotes precisely the original box. -/
theorem slotCube_cubeSlot {L m t : ℕ} {π : Cube L} (hπ : IsBox m t π) :
    slotCube L (cubeSlot π) = π := by
  rw [slotCube, cubeSlot, recordStars_slot, completionAt_slot, leafAt_leafIndex]
  exact (eq_starLowest_starsToP0 π hπ.2).symm

/-- The computed compact count is exactly the existing finite box-set cardinality. -/
theorem count_eligible_eq_card_boxes (L m t : ℕ) :
    Nat.count (Eligible L (m - t)) ((m - t + 1) * 10 ^ L) = (boxes L m t).card := by
  rw [Nat.count_eq_card_filter_range]
  exact card_bij (fun s _ => slotCube L s)
    (fun _ hs => mem_boxes.mpr (slotCube_isBox (mem_filter.mp hs).2))
    (fun _ hs _ hs' heq => by
      simpa only [cubeSlot_slotCube (mem_filter.mp hs).2,
        cubeSlot_slotCube (mem_filter.mp hs').2] using congrArg cubeSlot heq)
    fun π hπ => ⟨cubeSlot π, mem_filter.mpr ⟨mem_range.mpr (cubeSlot_lt (mem_boxes.mp hπ)),
      eligible_cubeSlot (mem_boxes.mp hπ)⟩, slotCube_cubeSlot (mem_boxes.mp hπ)⟩

/-- Every eligible slot below the directory bound has compact rank below `(boxes L m t).card`. -/
theorem count_lt_card_boxes {L m t s : ℕ} (hs : s < (m - t + 1) * 10 ^ L)
    (hv : Eligible L (m - t) s) :
    Nat.count (Eligible L (m - t)) s < (boxes L m t).card :=
  count_eligible_eq_card_boxes L m t ▸ Nat.count_strict_mono hv hs

/-- The native subtraction computes a replacement leaf's existing decimal index exactly. -/
theorem leafIndex_update_P0 {L : ℕ} (τ : Leaf L) (ℓ : Fin L) (d : Fin 10)
    (hτ : τ ℓ = .P0) :
    (Encoding.leafIndex (Function.update τ ℓ (DigitCodes.termDigits d))).val =
      (Encoding.leafIndex τ).val - (9 - d.val) * 10 ^ ℓ.val := by
  have hfun : (fun j => DigitCodes.termDigits.symm
      (Function.update τ ℓ (DigitCodes.termDigits d) j)) =
      Function.update (fun j => DigitCodes.termDigits.symm (τ j)) ℓ d := by
    funext j
    by_cases h : j = ℓ <;> simp [h]
  unfold Encoding.leafIndex
  rw [hfun]
  simpa [hτ, DigitCodes.termDigits] using Nat.finFunctionFinEquiv_update_of_le
    (fun j => DigitCodes.termDigits.symm (τ j)) ℓ d
    (by simpa [hτ, DigitCodes.termDigits] using Nat.le_of_lt_succ d.isLt)

/-- An eligible slot with a positive star count has a highest star. -/
theorem slotCube_stars_nonempty {L H s : ℕ} (hv : Eligible L H s)
    (he : 0 < recordStars L s) : (slotCube L s).starLevels.Nonempty :=
  card_pos.mp ((slotCube_star_count hv).symm ▸ he)

/-- The native child completion code obtained by replacing the selected P0 digit. -/
@[expose] def childCode (L s : ℕ) (d : Fin 10) : ℕ :=
  recordCode L s - (9 - d.val) * recordStride L s

/-- The actual child directory address before adding the directory base. -/
@[expose] def childSlot (L s : ℕ) (d : Fin 10) : ℕ :=
  (recordStars L s - 1) * 10 ^ L + childCode L s d

/-- The recorded place value is exactly that of the highest starred coordinate. -/
theorem recordStride_eq_pow_highest {L H s : ℕ} (hv : Eligible L H s)
    (he : 0 < recordStars L s) :
    recordStride L s = 10 ^ ((slotCube L s).starLevels.max'
      (slotCube_stars_nonempty hv he)).val := by
  let τ := completionAt L s
  let e := recordStars L s
  have hpop : e ≤ (P0Levels τ).card := by
    change recordStars L s ≤ (P0Levels (leafAt
      ⟨recordCode L s, Nat.mod_lt _ (pow_pos (by decide) L)⟩)).card
    rw [← population_eq_card_P0Levels]
    exact hv.1
  have hne : (lowest e (P0Levels τ)).Nonempty := by
    simpa only [slotCube, starLevels_starLowest] using slotCube_stars_nonempty hv he
  let q := (lowest e (P0Levels τ)).max' hne
  have hd : digitAt (recordCode L s) q.val = 9 :=
    (leafAt_eq_P0_iff _ q).mp (mem_P0Levels.mp (lowest_subset _ _ (max'_mem _ hne)))
  have hrank : population (recordCode L s) (q.val + 1) = e := by
    rw [population_succ, hd, ite_eq_left rfl, population_eq_card_P0Levels_filter
      (⟨recordCode L s, Nat.mod_lt _ (pow_pos (by decide) L)⟩ : Fin (10 ^ L)) q.isLt.le]
    exact card_filter_lt_max_lowest hpop hne
  change starStride (recordCode L s) (recordStars L s) L = _
  simpa only [slotCube, starLevels_starLowest] using starStride_of_rank q.isLt hd hrank

/-- Completion of a replacement changes exactly that completed-leaf coordinate. -/
theorem starsToP0_replace {L : ℕ} (π : Cube L) (q : Fin L)
    (lam : Term) : (π.replace q lam).starsToP0 = Function.update π.starsToP0 q lam := by
  funext ℓ
  by_cases h : ℓ = q <;> simp [Cube.replace, Cube.starsToP0, h]

/-- Native child arithmetic computes the exact canonical key of the replacement box. -/
theorem childSlot_eq_cubeSlot_replace {L H s : ℕ} (hv : Eligible L H s)
    (he : 0 < recordStars L s) (d : Fin 10) :
    childSlot L s d = cubeSlot ((slotCube L s).replace
      ((slotCube L s).starLevels.max' (slotCube_stars_nonempty hv he))
      (DigitCodes.termDigits d)) := by
  let π := slotCube L s
  let q := π.starLevels.max' (slotCube_stars_nonempty hv he)
  have hq : π q = .star := Cube.mem_starLevels.mp (max'_mem _ _)
  have hτ : π.starsToP0 q = .P0 := by simp [Cube.starsToP0, hq]
  change childSlot L s d = cubeSlot (π.replace q (DigitCodes.termDigits d))
  rw [cubeSlot, Cube.starLevels_replace, card_erase_of_mem (max'_mem _ _), slotCube_star_count hv,
    starsToP0_replace, leafIndex_update_P0 _ _ _ hτ, ← recordStride_eq_pow_highest hv he]
  simp only [π, starsToP0_slotCube, completionAt, leafIndex_leafAt, childSlot, childCode]

/-- A child is a genuine finite box with exactly one fewer star. -/
theorem replace_mem_boxesWithStars {L H s : ℕ} (hv : Eligible L H s)
    (he : 0 < recordStars L s) (d : Fin 10) :
    (slotCube L s).replace ((slotCube L s).starLevels.max'
      (slotCube_stars_nonempty hv he)) (DigitCodes.termDigits d) ∈
      boxesWithStars L H 0 (recordStars L s - 1) := by
  apply replace_highest_mem_boxesWithStars
  refine mem_boxesWithStars.mpr ⟨slotCube_isBox (by simpa using hv), ?_⟩
  rw [slotCube_star_count hv]
  omega

/-- Child directory lookups always address valid emitted entries. -/
theorem eligible_childSlot {L H s : ℕ} (hv : Eligible L H s)
    (he : 0 < recordStars L s) (d : Fin 10) : Eligible L H (childSlot L s d) := by
  rw [childSlot_eq_cubeSlot_replace hv he d]
  simpa using eligible_cubeSlot (mem_boxesWithStars.mp (replace_mem_boxesWithStars hv he d)).1

/-- The directory decoder returns the exact replacement cube required by the finite recurrence. -/
theorem slotCube_childSlot {L H s : ℕ} (hv : Eligible L H s)
    (he : 0 < recordStars L s) (d : Fin 10) :
    slotCube L (childSlot L s d) = (slotCube L s).replace
      ((slotCube L s).starLevels.max' (slotCube_stars_nonempty hv he))
      (DigitCodes.termDigits d) := by
  rw [childSlot_eq_cubeSlot_replace hv he d]
  exact slotCube_cubeSlot (mem_boxesWithStars.mp (replace_mem_boxesWithStars hv he d)).1

/-- The native replacement code remains an actual original encoding-array index. -/
theorem childCode_lt {L H s : ℕ} (hv : Eligible L H s)
    (he : 0 < recordStars L s) (d : Fin 10) : childCode L s d < 10 ^ L := by
  have hkey := childSlot_eq_cubeSlot_replace hv he d
  rw [childSlot, cubeSlot, (mem_boxesWithStars.mp (replace_mem_boxesWithStars hv he d)).2] at hkey
  exact Nat.add_left_cancel hkey ▸ (Encoding.leafIndex _).isLt

/-- Decreasing the exact star count puts every child before its parent in the raw catalogue. -/
theorem childSlot_lt {L H s : ℕ} (hv : Eligible L H s)
    (he : 0 < recordStars L s) (d : Fin 10) : childSlot L s d < s := by
  calc
    childSlot L s d < (recordStars L s - 1) * 10 ^ L + 10 ^ L :=
      Nat.add_lt_add_left (childCode_lt hv he d) _
    _ = recordStars L s * 10 ^ L := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel he]
    _ ≤ s := Nat.div_mul_le_self _ _

/-- Offset-one directory ranks point to values already written by the native e-major loop. -/
theorem child_rank_lt {L H s : ℕ} (hv : Eligible L H s)
    (he : 0 < recordStars L s) (d : Fin 10) :
    Nat.count (Eligible L H) (childSlot L s d) < Nat.count (Eligible L H) s :=
  Nat.count_strict_mono (eligible_childSlot hv he d) (childSlot_lt hv he d)

/-- The finite box-value recurrence reads precisely the ten earlier native child slots. -/
theorem boxValue_eq_sum_childSlots {L H s : ℕ} (hv : Eligible L H s)
    (he : 0 < recordStars L s) (encA encB : Leaf L → ℤ) :
    boxValue encA encB (recordStars L s) (slotCube L s) =
      ∑ d : Fin 10, boxValue encA encB (recordStars L s - 1)
        (slotCube L (childSlot L s d)) := by
  conv_lhs => rw [show recordStars L s = (recordStars L s - 1) + 1 by omega]
  rw [boxValue, dite_eq_left (slotCube_stars_nonempty hv he), ← DigitCodes.termDigits.sum_comp]
  exact sum_congr rfl fun d _ => by rw [slotCube_childSlot hv he d]

/-- The existing finite value associated to one actual directory slot. -/
@[expose] def slotValue {L : ℕ} (a b : Leaf L → ℤ) (s : ℕ) : ℤ :=
  boxValue a b (recordStars L s) (slotCube L s)

/-- Original-array bounds cover the complete finite recurrence at every cube. -/
theorem natAbs_boxValue_le {L A B : ℕ} (a b : Leaf L → ℤ)
    (ha : ∀ τ, (a τ).natAbs ≤ A) (hb : ∀ τ, (b τ).natAbs ≤ B)
    (e : ℕ) (π : Cube L) : (boxValue a b e π).natAbs ≤ 10 ^ e * (A * B) := by
  induction e generalizing π with
  | zero =>
    simpa only [boxValue, pow_zero, one_mul, Int.natAbs_mul] using
      Nat.mul_le_mul (ha π.starsToP0) (hb π.starsToP0)
  | succ e ih =>
    rw [boxValue]
    split
    · calc
        _ ≤ ∑ lam : Term, (boxValue a b e (π.replace _ lam)).natAbs := Int.natAbs_sum_le _ _
        _ ≤ ∑ _lam : Term, 10 ^ e * (A * B) := sum_le_sum fun _ _ => ih _
        _ = 10 ^ (e + 1) * (A * B) := by
          simp only [sum_const, card_univ, card_term, smul_eq_mul]
          ring
    · simp

/-- Every eligible slot's value fits the original full-depth magnitude envelope. -/
theorem natAbs_slotValue_le {L H A B s : ℕ} (a b : Leaf L → ℤ)
    (ha : ∀ τ, (a τ).natAbs ≤ A) (hb : ∀ τ, (b τ).natAbs ≤ B)
    (hs : Eligible L H s) : (slotValue a b s).natAbs ≤ 10 ^ L * (A * B) := by
  have he : recordStars L s ≤ L := hs.1.trans (population_le _ _)
  exact (natAbs_boxValue_le a b ha hb _ _).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) he))

/-- With the existing tensor encodings, the stored recurrence is the original signed cube sum. -/
theorem slotValue_encoding {L m t s : ℕ} (a : LeftStr L → ℤ) (b : RightStr L → ℤ)
    (hs : Eligible L (m - t) s) :
    slotValue (encodingL a) (encodingR b) s = Cube.val a b (slotCube L s) := by
  apply boxValue_eq_val
  exact mem_boxesWithStars.mpr ⟨slotCube_isBox hs, slotCube_star_count hs⟩

end

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxTable
