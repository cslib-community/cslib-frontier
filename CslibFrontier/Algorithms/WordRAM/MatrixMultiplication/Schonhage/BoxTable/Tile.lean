/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxTable.Geometry
public import CslibFrontier.Computability.WordRAM.InputArray
import CslibFrontier.Computability.GenericRAM.Signed.Fits
import CslibFrontier.Computability.WordRAM.Admission
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Computability.WordRAM.SymbolicExec.ListLoop
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Log

/-!
# Native tile value construction, input layout, and resource bounds

Verifies the compact per-tile value computation (`loadRecord`, `leafProduct`, `addChild`,
child summation loop, and `tile`), specifies the initialized flat input/memory layout, and
establishes separate geometry/tile time bounds and original-input width admission.

## Main definitions

* `BoxTable.input`: flat header and signed leaf-array input layout.
* `BoxTable.geometryTime`: charged instruction bound for shared geometry construction.
* `BoxTable.tileTime`: charged instruction bound for one compact value tile.
* `BoxTable.admissionWidth`: physical word-width bound determined by original inputs.

## Main results

* `BoxTable.exec_tile`: fills every compact signed box value from shared geometry.
* `BoxTable.geometryTime_le`: shared geometry within `64 * (L + 1) ^ 2 * 10 ^ L` for `m ≤ L`.
* `BoxTable.tileTime_le`: per-tile work bounded by the finite box-count law.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxTable

open Cslib.WordRAM

/-- Registers written while loading one three-word descriptor. -/
@[expose] def RecordLocal (i : Fin registers) : Prop :=
  i = Reg.address ∨ i = Reg.completion ∨ i = Reg.stars ∨ i = Reg.starPower

instance (i : Fin registers) : Decidable (RecordLocal i) :=
  inferInstanceAs (Decidable (i = Reg.address ∨ i = Reg.completion ∨
    i = Reg.stars ∨ i = Reg.starPower))

/-- Read the three actual descriptor cells within seven native instructions. -/
theorem exec_loadRecord {w R j c e p : ℕ} (x : Data registers)
    (hR : x.regs Reg.records = R) (hj : x.regs Reg.current = j)
    (h1 : x.regs Reg.one = 1) (h3 : x.regs Reg.three = 3)
    (hc : x.mem (R + j * 3) = c) (he : x.mem (R + j * 3 + 1) = e)
    (hp : x.mem (R + j * 3 + 2) = p) (hfit : Fits w (R + j * 3 + 2)) :
    ∃ y, ExecWithin w loadRecord x y 7 ∧ y.regs Reg.completion = c ∧
      y.regs Reg.stars = e ∧ y.regs Reg.starPower = p ∧ y.mem = x.mem ∧
      (∀ i, ¬RecordLocal i → y.regs i = x.regs i) := by
  have hp' : x.mem (R + j * 3 + 1 + 1) = p := by simpa only [Nat.add_assoc] using hp
  suffices ∃ y, ExecWithin w loadRecord x y 7 ∧ y.regs Reg.completion = c ∧
      y.regs Reg.stars = e ∧ y.regs Reg.starPower = p ∧ y.mem = x.mem by
    obtain ⟨y, hy, hc', he', hp'', hm⟩ := this
    exact ⟨y, hy, hc', he', hp'', hm,
      fun i hi => hy.regs_eq (by unfold RecordLocal at hi; decide +revert)⟩
  wram_exec * [loadRecord]
  wram_simp

/-- The signed workspace, indexed address and returned accumulator. -/
@[expose] def ProductLocal (i : Fin registers) : Prop :=
  i.val < 9 ∨ i = Reg.address ∨ i = Reg.accumulator

instance (i : Fin registers) : Decidable (ProductLocal i) :=
  inferInstanceAs (Decidable (i.val < 9 ∨ i = Reg.address ∨ i = Reg.accumulator))

/-- Actual encoded leaf loads, signed multiplication and result delivery cost nineteen. -/
theorem exec_leafProduct {w : ℕ} {a b : ℤ} (ha : GenericRAM.Signed.Fits w a)
    (hb : GenericRAM.Signed.Fits w b) (hab : GenericRAM.Signed.Fits w (a * b))
    (x : Data registers)
    (hleft : x.mem (x.regs Reg.arrayA + x.regs Reg.completion) = Signed.encode a)
    (hright : x.mem (x.regs Reg.arrayB + x.regs Reg.completion) = Signed.encode b)
    (hp : Fits (w + 2) (x.regs Reg.arrayA + x.regs Reg.completion))
    (hq : Fits (w + 2) (x.regs Reg.arrayB + x.regs Reg.completion)) :
    ∃ y, ExecWithin (w + 2) leafProduct x y 19 ∧
      y.regs Reg.accumulator = Signed.encode (a * b) ∧ y.mem = x.mem ∧
      (∀ i, ¬ProductLocal i → y.regs i = x.regs i) := by
  suffices ∃ y, ExecWithin (w + 2) leafProduct x y 19 ∧
      y.regs Reg.accumulator = Signed.encode (a * b) ∧ y.mem = x.mem by
    obtain ⟨y, hy, hacc, hm⟩ := this
    exact ⟨y, hy, hacc, hm,
      fun i hi => hy.regs_eq (by unfold ProductLocal at hi; decide +revert)⟩
  unfold leafProduct leafLoad leafFinish
  wram_exec [*]
  wram_call (Signed.exec_multiply (r := 55) ha hb hab _
    (by wram_simp) (by wram_simp)) with u ⟨hproduct, hframe⟩
  wram_exec [hproduct]
  exact ⟨by wram_simp; rfl, by simpa only [Data.set_mem] using hframe.1⟩

/-- The signed workspace and native directory/value-address temporaries of one child. -/
@[expose] def ChildLocal (i : Fin registers) : Prop :=
  i.val < 9 ∨ i = Reg.temporary ∨ i = Reg.childCode ∨ i = Reg.childSlot ∨
    i = Reg.address ∨ i = Reg.childRank ∨ i = Reg.accumulator ∨ i = Reg.term

instance (i : Fin registers) : Decidable (ChildLocal i) :=
  inferInstanceAs (Decidable (i.val < 9 ∨ i = Reg.temporary ∨ i = Reg.childCode ∨
    i = Reg.childSlot ∨ i = Reg.address ∨ i = Reg.childRank ∨
    i = Reg.accumulator ∨ i = Reg.term))

/-- Read the actual offset-one directory rank and child value, add it, and advance the term.
The caller supplies mathematical readback equalities, not an execution or time contract. -/
theorem exec_addChild {w D V c e T p d r : ℕ} {a b : ℤ}
    (ha : GenericRAM.Signed.Fits w a) (hb : GenericRAM.Signed.Fits w b)
    (x : Data registers)
    (hD : x.regs Reg.directory = D) (hV : x.regs Reg.values = V)
    (hc : x.regs Reg.completion = c) (he : x.regs Reg.stars = e)
    (hT : x.regs Reg.span = T) (hTpos : 0 < T) (hp : x.regs Reg.starPower = p)
    (hd : x.regs Reg.term = d) (hacc : x.regs Reg.accumulator = Signed.encode a)
    (h9 : x.regs Reg.nine = 9) (h1 : x.regs Reg.one = 1)
    (hrank : x.mem (D + ((e - 1) * T + (c - (9 - d) * p))) = r + 1)
    (hvalue : x.mem (V + r) = Signed.encode b)
    (hfit : Fits (w + 2) (D + V + c + e * T + 10 * p + r + d + 20)) :
    ∃ y, ExecWithin (w + 2) addChild x y 29 ∧
      y.regs Reg.accumulator = Signed.encode (a + b) ∧ y.regs Reg.term = d + 1 ∧
      y.mem = x.mem ∧ (∀ i, ¬ChildLocal i → y.regs i = x.regs i) := by
  have hmp : (9 - d) * p ≤ 10 * p := Nat.mul_le_mul_right p (by omega)
  have hmt : (e - 1) * T ≤ e * T := Nat.mul_le_mul_right T (Nat.sub_le ..)
  have heT : e ≤ e * T := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left e hTpos
  suffices ∃ y, ExecWithin (w + 2) addChild x y 29 ∧
      y.regs Reg.accumulator = Signed.encode (a + b) ∧ y.regs Reg.term = d + 1 ∧
      y.mem = x.mem by
    obtain ⟨y, hy, hacc', hterm, hm⟩ := this
    exact ⟨y, hy, hacc', hterm, hm,
      fun i hi => hy.regs_eq (by unfold ChildLocal at hi; decide +revert)⟩
  unfold addChild childLoad childFinish
  wram_exec [*]
  wram_call (Signed.exec_add (r := 55) ha hb _
    (by wram_simp) (by wram_simp)) with u ⟨hsum, hframe⟩
  obtain ⟨hud, hu1⟩ : u.regs Reg.term = d ∧ u.regs Reg.one = 1 := by regs_frame
  wram_exec *
  exact ⟨by wram_simp; rfl, by wram_simp, by simpa only [Data.set_mem] using hframe.1⟩

section

open scoped BigOperators

/-- All ten actual child additions, including loop tests and the final exit, cost at most 312. -/
theorem exec_childLoop {w D V c e T p R C : ℕ} (x : Data registers)
    (b : ℕ → ℤ) (rank : ℕ → ℕ)
    (hD : x.regs Reg.directory = D) (hV : x.regs Reg.values = V)
    (hc : x.regs Reg.completion = c) (he : x.regs Reg.stars = e)
    (hT : x.regs Reg.span = T) (hTpos : 0 < T) (hp : x.regs Reg.starPower = p)
    (hd : x.regs Reg.term = 0) (hacc : x.regs Reg.accumulator = 0)
    (h9 : x.regs Reg.nine = 9) (h1 : x.regs Reg.one = 1)
    (h10 : x.regs Reg.ten = 10)
    (hrank : ∀ d < 10,
      x.mem (D + ((e - 1) * T + (c - (9 - d) * p))) = rank d + 1)
    (hvalue : ∀ d < 10, x.mem (V + rank d) = Signed.encode (b d))
    (hrange : ∀ d < 10, rank d ≤ R)
    (hmag : ∀ d < 10, (b d).natAbs ≤ C)
    (hsigned : GenericRAM.Signed.Fits w (10 * C : ℕ))
    (hfit : Fits (w + 2) (D + V + c + e * T + 10 * p + R + 30)) :
    ∃ y, ExecWithin (w + 2) (.loop (.lt Reg.term Reg.ten) addChild) x y 312 ∧
      y.regs Reg.term = 10 ∧
      y.regs Reg.accumulator = Signed.encode (∑ d ∈ Finset.range 10, b d) ∧
      y.mem = x.mem ∧ (∀ i, ¬ChildLocal i → y.regs i = x.regs i) := by
  have hsum (k : ℕ) (hk : k ≤ 10) :
      (∑ d ∈ Finset.range k, b d).natAbs ≤ 10 * C := by
    calc
      _ ≤ ∑ d ∈ Finset.range k, (b d).natAbs := Int.natAbs_sum_le _ _
      _ ≤ ∑ _d ∈ Finset.range k, C := Finset.sum_le_sum fun d hd =>
        hmag d ((Finset.mem_range.mp hd).trans_le hk)
      _ = k * C := by simp
      _ ≤ 10 * C := Nat.mul_le_mul_right C hk
  let P (j : ℕ) (y : Data registers) : Prop :=
    y.regs Reg.accumulator = Signed.encode (∑ d ∈ Finset.range j, b d) ∧ y.mem = x.mem
  wram_loop_count P limit 10 cost 29 [hd, h10]
  · intro k hlt v m hk ⟨hsumy, hmem⟩
    have := hrange _ hlt
    refine WP.of_spec (exec_addChild (D := D) (V := V) (c := c) (e := e) (p := p) (d := k)
      (hsigned.of_natAbs_le (hsum _ hlt.le))
      (hsigned.of_natAbs_le ((hmag _ hlt).trans (by omega))) _
      (by wram_simp [hD]) (by wram_simp [hV]) (by wram_simp [hc]) (by wram_simp [he])
      (by wram_simp [hT]) hTpos (by wram_simp [hp]) (by wram_simp [hk]) (by wram_simp [hsumy])
      (by wram_simp [h9]) (by wram_simp [h1])
      (by wram_simp [hmem]; exact hrank _ hlt) (by wram_simp [hmem]; exact hvalue _ hlt)
      (by fits)) ?_
    rintro z ⟨hza, hzd, hzm, -⟩
    exact ⟨le_rfl, hzd, by simpa only [Finset.sum_range_succ] using hza,
      hzm.trans (by wram_simp [hmem])⟩
  · rintro v m hdone ⟨hya, hym⟩
    exact ⟨hdone, hya, hym, fun i hi =>
      Data.havoc_regs_of_preserves (by unfold ChildLocal at hi; decide +kernel +revert) _ _ _⟩

end

section

open Finset Cslib.Algorithms.MatrixMultiplication.Schonhage
open scoped BigOperators

private theorem exists_count_rank (p : ℕ → Prop) [DecidablePred p] {S j : ℕ}
    (hj : j < Nat.count p S) : ∃ s < S, p s ∧ Nat.count p s = j := by
  induction S with
  | zero => simp at hj
  | succ S ih =>
    by_cases hlt : j < Nat.count p S
    · obtain ⟨s, hs, hps, hr⟩ := ih hlt
      exact ⟨s, Nat.lt_succ_of_lt hs, hps, hr⟩
    · rw [Nat.count_succ] at hj
      split_ifs at hj with hp
      · exact ⟨S, Nat.lt_succ_self S, hp, by omega⟩
      · omega

private theorem child_stars {L H s : ℕ} (hv : Eligible L H s)
    (he : 0 < recordStars L s) (d : Fin 10) :
    recordStars L (childSlot L s d) = recordStars L s - 1 := by
  simpa only [childSlot] using recordStars_slot (recordStars L s - 1)
    (⟨childCode L s d, childCode_lt hv he d⟩ : Fin (10 ^ L))

private theorem slotValue_children {L H s : ℕ} (hv : Eligible L H s)
    (he : 0 < recordStars L s) (a b : Leaf L → ℤ) :
    slotValue a b s = ∑ d : Fin 10, slotValue a b (childSlot L s d) := by
  rw [slotValue, boxValue_eq_sum_childSlots hv he]
  exact sum_congr rfl fun d _ => by rw [slotValue, child_stars hv he]

/-- Registers that may change while constructing one tile's compact values. -/
@[expose] def TileLocal (i : Fin registers) : Prop :=
  RecordLocal i ∨ ProductLocal i ∨ ChildLocal i ∨ i = Reg.current ∨
    i = Reg.nil ∨ i = Reg.one ∨ i = Reg.ten ∨ i = Reg.nine ∨ i = Reg.three

instance (i : Fin registers) : Decidable (TileLocal i) :=
  inferInstanceAs (Decidable (RecordLocal i ∨ ProductLocal i ∨ ChildLocal i ∨
    i = Reg.current ∨ i = Reg.nil ∨ i = Reg.one ∨ i = Reg.ten ∨
    i = Reg.nine ∨ i = Reg.three))

/-- Evaluate one actual descriptor using the stored earlier children or two actual leaf words. -/
theorem exec_tileValue {w L H D V AA BB A B s : ℕ} (x : Data registers)
    (a b : Leaf L → ℤ) (hv : Eligible L H s)
    (ha : ∀ τ, (a τ).natAbs ≤ A) (hb : ∀ τ, (b τ).natAbs ≤ B)
    (hD : x.regs Reg.directory = D) (hV : x.regs Reg.values = V)
    (hAA : x.regs Reg.arrayA = AA) (hBB : x.regs Reg.arrayB = BB)
    (hc : x.regs Reg.completion = recordCode L s)
    (he : x.regs Reg.stars = recordStars L s)
    (hT : x.regs Reg.span = 10 ^ L) (hp : x.regs Reg.starPower = recordStride L s)
    (h0 : x.regs Reg.nil = 0) (h9 : x.regs Reg.nine = 9)
    (h1 : x.regs Reg.one = 1) (h10 : x.regs Reg.ten = 10)
    (hleft : x.mem (AA + recordCode L s) = Signed.encode (a (completionAt L s)))
    (hright : x.mem (BB + recordCode L s) = Signed.encode (b (completionAt L s)))
    (hrank : 0 < recordStars L s → ∀ d : Fin 10,
      x.mem (D + childSlot L s d) = Nat.count (Eligible L H) (childSlot L s d) + 1)
    (hvalue : 0 < recordStars L s → ∀ d : Fin 10, x.mem
      (V + Nat.count (Eligible L H) (childSlot L s d)) =
        Signed.encode (slotValue a b (childSlot L s d)))
    (hfit : Fits (w + 2)
      (D + V + AA + BB + 20 * ((H + 1) * 10 ^ L) + 20 * 10 ^ L + 30))
    (hsigned : GenericRAM.Signed.Fits w (A + B + 10 ^ L * (A * B) : ℕ)) :
    ∃ y, ExecWithin (w + 2) tileValue x y 316 ∧
      y.regs Reg.accumulator = Signed.encode (slotValue a b s) ∧ y.mem = x.mem ∧
      (∀ i, ¬(ProductLocal i ∨ ChildLocal i) → y.regs i = x.regs i) := by
  have hTpos : 0 < 10 ^ L := by positivity
  have hcode : recordCode L s < 10 ^ L := Nat.mod_lt _ hTpos
  have heL : recordStars L s ≤ L := hv.1.trans (population_le _ _)
  have hAB : A * B ≤ 10 ^ L * (A * B) := Nat.le_mul_of_pos_left _ hTpos
  suffices ∃ y, ExecWithin (w + 2) tileValue x y 316 ∧
      y.regs Reg.accumulator = Signed.encode (slotValue a b s) ∧ y.mem = x.mem by
    obtain ⟨y, hy', hyr, hym⟩ := this
    exact ⟨y, hy', hyr, hym,
      fun i hi => hy'.regs_eq (by unfold ProductLocal ChildLocal at hi; decide +revert)⟩
  refine WP.exists_execWithin ?_
  unfold tileValue
  refine WP.branch_eq he h0 (fun he0 => ?_) (fun he0 => ?_)
  · have ha0 : GenericRAM.Signed.Fits w (a (completionAt L s)) :=
      hsigned.of_natAbs_le ((ha _).trans (by omega))
    have hb0 : GenericRAM.Signed.Fits w (b (completionAt L s)) :=
      hsigned.of_natAbs_le ((hb _).trans (by omega))
    have hp0 : GenericRAM.Signed.Fits w (a (completionAt L s) * b (completionAt L s)) :=
      hsigned.of_natAbs_le ((Int.natAbs_mul ..).trans_le
        ((Nat.mul_le_mul (ha _) (hb _)).trans (hAB.trans (by omega))))
    wram_call (exec_leafProduct ha0 hb0 hp0 x ..) [hAA, hBB, hc] with y ⟨hyr, hym, _⟩
    exact ⟨by decide, by simpa only [slotValue, he0, boxValue, starsToP0_slotCube] using hyr, hym⟩
  · have hepos : 0 < recordStars L s := Nat.pos_of_ne_zero he0
    have hstar : recordStars L s ≤ H := hv.1.trans hv.2
    let val (d : ℕ) := slotValue a b (childSlot L s ⟨d % 10, Nat.mod_lt _ (by decide)⟩)
    let rank (d : ℕ) := Nat.count (Eligible L H)
      (childSlot L s ⟨d % 10, Nat.mod_lt _ (by decide)⟩)
    let C := 10 ^ (recordStars L s - 1) * (A * B)
    have hC : 10 * C ≤ 10 ^ L * (A * B) := by
      rw [← Nat.mul_assoc, ← pow_succ', Nat.sub_add_cancel hepos]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) heL)
    have hrange (d : ℕ) (_hd : d < 10) : rank d ≤ (H + 1) * 10 ^ L := by
      have hc' := childCode_lt hv hepos ⟨d % 10, Nat.mod_lt _ (by decide)⟩
      have hm := Nat.add_one_mul (recordStars L s - 1) (10 ^ L) ▸
        Nat.mul_le_mul_right (10 ^ L) (show recordStars L s - 1 + 1 ≤ H + 1 by omega)
      exact (Nat.count_le _).trans (by dsimp only [childSlot]; omega)
    have hchildRank (d : ℕ) (hd : d < 10) :
        x.mem (D + ((recordStars L s - 1) * 10 ^ L +
          (recordCode L s - (9 - d) * recordStride L s))) = rank d + 1 := by
      simpa only [childSlot, childCode, rank, Nat.mod_eq_of_lt hd] using hrank hepos ⟨d, hd⟩
    have hchildVal (d : ℕ) (hd : d < 10) : x.mem (V + rank d) = Signed.encode (val d) := by
      simpa only [val, rank, Nat.mod_eq_of_lt hd] using hvalue hepos (⟨d, hd⟩ : Fin 10)
    have hchildMag (d : ℕ) (_hd : d < 10) : (val d).natAbs ≤ C := by
      dsimp only [val, slotValue]; rw [child_stars hv hepos]; exact natAbs_boxValue_le a b ha hb _ _
    have hchildSigned : GenericRAM.Signed.Fits w (10 * C : ℕ) :=
      hsigned.of_natAbs_le (by simpa only [Int.natAbs_natCast] using hC.trans (Nat.le_add_left _ _))
    have hchildFit : Fits (w + 2) (D + V + recordCode L s + recordStars L s * 10 ^ L +
        10 * recordStride L s + (H + 1) * 10 ^ L + 30) := hfit.of_le (by
      have hp' := starStride_le (recordCode L s) (recordStars L s) L
      have hes : recordStars L s * 10 ^ L ≤ (H + 1) * 10 ^ L := Nat.mul_le_mul_right _ (by omega)
      dsimp only [recordStride] at *; omega)
    unfold children
    wram_exec [childrenStart]
    wram_call (exec_childLoop (R := (H + 1) * 10 ^ L) (C := C) _ val rank ..)
      [Data.set_mem, hchildRank, hchildVal, hrange, hchildMag, hchildSigned, hchildFit]
      with y ⟨_, hya, hym, _⟩
    refine ⟨by decide, ?_, by simpa only [Data.set_mem] using hym⟩
    rw [slotValue_children hv hepos a b, hya, ← Fin.sum_univ_eq_sum_range]
    exact congrArg Signed.encode (sum_congr rfl fun d _ => by simp [val, Nat.mod_eq_of_lt d.isLt])

/-- Load, evaluate and store one compact record with all native control and address work. -/
theorem exec_tileStep {w L H D R V AA BB A B s : ℕ} (x : Data registers)
    (a b : Leaf L → ℤ) (hv : Eligible L H s) (hs : s < (H + 1) * 10 ^ L)
    (ha : ∀ τ, (a τ).natAbs ≤ A) (hb : ∀ τ, (b τ).natAbs ≤ B)
    (hx : CatalogueParameters L H D R x)
    (hV : x.regs Reg.values = V) (hAA : x.regs Reg.arrayA = AA)
    (hBB : x.regs Reg.arrayB = BB)
    (hj : x.regs Reg.current = Nat.count (Eligible L H) s)
    (hcode : x.mem (R + 3 * Nat.count (Eligible L H) s) = recordCode L s)
    (hstars : x.mem (R + 3 * Nat.count (Eligible L H) s + 1) = recordStars L s)
    (hstride : x.mem (R + 3 * Nat.count (Eligible L H) s + 2) = recordStride L s)
    (hleft : x.mem (AA + recordCode L s) = Signed.encode (a (completionAt L s)))
    (hright : x.mem (BB + recordCode L s) = Signed.encode (b (completionAt L s)))
    (hrank : 0 < recordStars L s → ∀ d : Fin 10,
      x.mem (D + childSlot L s d) = Nat.count (Eligible L H) (childSlot L s d) + 1)
    (hvalue : 0 < recordStars L s → ∀ d : Fin 10,
      x.mem (V + Nat.count (Eligible L H) (childSlot L s d)) =
        Signed.encode (slotValue a b (childSlot L s d)))
    (hfit : Fits (w + 2)
      (D + R + V + AA + BB + 20 * ((H + 1) * 10 ^ L) + 20 * 10 ^ L + 30))
    (hsigned : GenericRAM.Signed.Fits w (A + B + 10 ^ L * (A * B) : ℕ)) :
    ∃ y, ExecWithin (w + 2) tileStep x y 326 ∧
      y.regs Reg.current = Nat.count (Eligible L H) s + 1 ∧
      y.mem = Function.update x.mem (V + Nat.count (Eligible L H) s)
        (Signed.encode (slotValue a b s)) := by
  have hjlt : Nat.count (Eligible L H) s < (H + 1) * 10 ^ L :=
    (Nat.count_le _).trans_lt hs
  rw [Nat.mul_comm 3] at hcode hstars hstride
  refine WP.exists_execWithin ?_
  unfold tileStep tileStore
  wram_call (exec_loadRecord x ..) [hx.records, hx.one, hx.three]
    with u ⟨uc, ue, up, um, uf⟩
  rw [← um] at hrank hvalue
  wram_call (exec_tileValue u a b hv ha hb ..)
    [hx.directory, hx.span, hx.nil, hx.nine, hx.one, hx.ten] with v ⟨vacc, vm, vf⟩
  obtain ⟨vV, vj, v1⟩ : v.regs Reg.values = V ∧
      v.regs Reg.current = Nat.count (Eligible L H) s ∧ v.regs Reg.one = 1 := by regs_frame
  wram_exec [vV, vj, v1, vacc]
  exact ⟨by wram_simp, by simp only [Data.set_mem, Data.write_mem, vm, um]⟩

/-- The native compact loop computes every eligible slot, preserving the catalogue and inputs. -/
theorem exec_tileLoop {w L H D R V AA BB A B : ℕ} {μ : ℕ → ℕ} (x : Data registers)
    (a b : Leaf L → ℤ)
    (ha : ∀ τ, (a τ).natAbs ≤ A) (hb : ∀ τ, (b τ).natAbs ≤ B)
    (hx : CatalogueParameters L H D R x)
    (hV : x.regs Reg.values = V) (hAA : x.regs Reg.arrayA = AA)
    (hBB : x.regs Reg.arrayB = BB)
    (hcount : x.regs Reg.count = Nat.count (Eligible L H) ((H + 1) * 10 ^ L))
    (hcurrent : x.regs Reg.current = 0)
    (hcat : CataloguePrefix L H D R ((H + 1) * 10 ^ L) μ x.mem)
    (hDR : D + (H + 1) * 10 ^ L ≤ R)
    (hRV : R + 3 * Nat.count (Eligible L H) ((H + 1) * 10 ^ L) ≤ V)
    (hAV : AA + 10 ^ L ≤ V) (hBV : BB + 10 ^ L ≤ V)
    (hleft : ∀ c : Fin (10 ^ L), x.mem (AA + c.val) = Signed.encode (a (leafAt c)))
    (hright : ∀ c : Fin (10 ^ L), x.mem (BB + c.val) = Signed.encode (b (leafAt c)))
    (hfit : Fits (w + 2)
      (D + R + V + AA + BB + 20 * ((H + 1) * 10 ^ L) + 20 * 10 ^ L + 30))
    (hsigned : GenericRAM.Signed.Fits w (A + B + 10 ^ L * (A * B) : ℕ)) :
    ∃ y, ExecWithin (w + 2) (.loop (.lt Reg.current Reg.count) tileStep) x y
        (328 * Nat.count (Eligible L H) ((H + 1) * 10 ^ L) + 2) ∧
      (∀ s < (H + 1) * 10 ^ L, Eligible L H s →
        y.mem (V + Nat.count (Eligible L H) s) = Signed.encode (slotValue a b s)) ∧
      (∀ q, ¬(V ≤ q ∧ q < V + Nat.count (Eligible L H) ((H + 1) * 10 ^ L)) →
        y.mem q = x.mem q) := by
  wram_fold (fun rest y => y.regs Reg.current + rest.length =
        Nat.count (Eligible L H) ((H + 1) * 10 ^ L) ∧
      (∀ s < (H + 1) * 10 ^ L, Eligible L H s → Nat.count (Eligible L H) s < y.regs Reg.current →
        y.mem (V + Nat.count (Eligible L H) s) = Signed.encode (slotValue a b s)) ∧
      (∀ q, ¬(V ≤ q ∧ q < V + y.regs Reg.current) → y.mem q = x.mem q))
    over (List.replicate (Nat.count (Eligible L H) ((H + 1) * 10 ^ L)) ()) cost (fun _ => 326)
  case init => exact ⟨by simp [hcurrent], by simp [hcurrent], fun _ _ => rfl⟩
  case exit => rintro v m ⟨hj, -⟩; rw [hcount]; omega
  case step =>
    rintro _ as v m ⟨hj, yvalues, yframe⟩
    refine ⟨by rw [hcount]; omega, ?_⟩
    obtain ⟨s, hs, hvs, hsj⟩ := exists_count_rank (Eligible L H)
      (S := (H + 1) * 10 ^ L) (j := v Reg.current) (by omega)
    have hlow (q : ℕ) (hq : q < V) : m q = x.mem q := yframe q (by omega)
    have hsK := Nat.count_strict_mono hvs hs
    have hcode : recordCode L s < 10 ^ L := Nat.mod_lt _ (by positivity)
    wram_call (exec_tileStep (x.havoc tileStep v m) a b hvs hs ha hb (by regs_frame)
      (by regs_frame) (by regs_frame) (by regs_frame) (by wram_simp [hsj])
      (Data.havoc_mem .. ▸ (hlow _ (by omega)).trans (hcat.code s hs hvs))
      (Data.havoc_mem .. ▸ (hlow _ (by omega)).trans (hcat.stars s hs hvs))
      (Data.havoc_mem .. ▸ (hlow _ (by omega)).trans (hcat.stride s hs hvs))
      (Data.havoc_mem .. ▸ (hlow _ (by omega)).trans (hleft ⟨recordCode L s, hcode⟩))
      (Data.havoc_mem .. ▸ (hlow _ (by omega)).trans (hright ⟨recordCode L s, hcode⟩))
      (fun he d => by
        have hchild := (childSlot_lt hvs he d).trans hs
        rw [Data.havoc_mem, hlow _ (by omega), hcat.directory _ hchild,
          directoryWord, ite_eq_left (eligible_childSlot hvs he d)])
      (fun he d => Data.havoc_mem .. ▸ yvalues _ ((childSlot_lt hvs he d).trans hs)
        (eligible_childSlot hvs he d) ((child_rank_lt hvs he d).trans_eq hsj))
      hfit hsigned) with z ⟨hzj, hzm⟩
    refine ⟨le_rfl, by omega, fun i hi hvi hji => ?_, fun q hq => ?_⟩
    · rw [hzm]
      by_cases hij : Nat.count (Eligible L H) i = Nat.count (Eligible L H) s
      · exact Nat.count_injective hvi hvs hij ▸ Function.update_self ..
      · rw [Function.update_of_ne (by omega), Data.havoc_mem]; exact yvalues i hi hvi (by omega)
    · rw [hzm, Function.update_of_ne (by omega), Data.havoc_mem]; exact yframe q (by omega)
  case post =>
    rintro v m ⟨hj, yvalues, yframe⟩
    refine ⟨?_, fun s hs hv => yvalues s hs hv (by have := Nat.count_strict_mono hv hs; omega),
      fun q hq => yframe q (by omega)⟩
    simp only [List.map_const', List.sum_replicate, List.length_replicate, smul_eq_mul]; omega

/-- Complete one-tile execution, including actual constant/counter setup, with no dirty-memory
restriction. The catalogue and both input arrays lie below the value-table base. -/
theorem exec_tile {w L H D R V AA BB A B : ℕ} {μ : ℕ → ℕ} (x : Data registers)
    (a b : Leaf L → ℤ)
    (ha : ∀ τ, (a τ).natAbs ≤ A) (hb : ∀ τ, (b τ).natAbs ≤ B)
    (hx : CatalogueParameters L H D R x)
    (hV : x.regs Reg.values = V) (hAA : x.regs Reg.arrayA = AA)
    (hBB : x.regs Reg.arrayB = BB)
    (hcount : x.regs Reg.count = Nat.count (Eligible L H) ((H + 1) * 10 ^ L))
    (hcat : CataloguePrefix L H D R ((H + 1) * 10 ^ L) μ x.mem)
    (hDR : D + (H + 1) * 10 ^ L ≤ R)
    (hRV : R + 3 * Nat.count (Eligible L H) ((H + 1) * 10 ^ L) ≤ V)
    (hAV : AA + 10 ^ L ≤ V) (hBV : BB + 10 ^ L ≤ V)
    (hleft : ∀ c : Fin (10 ^ L), x.mem (AA + c.val) = Signed.encode (a (leafAt c)))
    (hright : ∀ c : Fin (10 ^ L), x.mem (BB + c.val) = Signed.encode (b (leafAt c)))
    (hfit : Fits (w + 2)
      (D + R + V + AA + BB + 20 * ((H + 1) * 10 ^ L) + 20 * 10 ^ L + 30))
    (hsigned : GenericRAM.Signed.Fits w (A + B + 10 ^ L * (A * B) : ℕ)) :
    ∃ y, ExecWithin (w + 2) tile x y
        (328 * Nat.count (Eligible L H) ((H + 1) * 10 ^ L) + 8) ∧
      (∀ s < (H + 1) * 10 ^ L, Eligible L H s →
        y.mem (V + Nat.count (Eligible L H) s) = Signed.encode (slotValue a b s)) ∧
      (∀ q, ¬(V ≤ q ∧ q < V + Nat.count (Eligible L H) ((H + 1) * 10 ^ L)) →
        y.mem q = x.mem q) ∧ (∀ i, ¬TileLocal i → y.regs i = x.regs i) := by
  suffices ∃ y, ExecWithin (w + 2) tile x y
        (328 * Nat.count (Eligible L H) ((H + 1) * 10 ^ L) + 8) ∧
      (∀ s < (H + 1) * 10 ^ L, Eligible L H s →
        y.mem (V + Nat.count (Eligible L H) s) = Signed.encode (slotValue a b s)) ∧
      (∀ q, ¬(V ≤ q ∧ q < V + Nat.count (Eligible L H) ((H + 1) * 10 ^ L)) →
        y.mem q = x.mem q) by
    obtain ⟨y, he, hvalues, hframe⟩ := this
    exact ⟨y, he, hvalues, hframe, fun i hi =>
      he.regs_eq (by unfold TileLocal RecordLocal ProductLocal ChildLocal at hi; decide +revert)⟩
  refine WP.exists_execWithin ?_
  unfold tile tileSetup
  wram_call (exec_constants x ..) with u ⟨u0, u1, u10, u9, u3, um, uf⟩
  wram_exec
  wram_call (exec_tileLoop _ a b ha hb ..) [Data.set_mem, um] with y ⟨hvalues, hframe⟩
  · exact ⟨by omega, hvalues, by simpa only [Data.set_mem, um] using hframe⟩
  · simpa only [Data.set_mem, um] using hleft
  · simpa only [Data.set_mem, um] using hright

end

section

open Cslib.Algorithms.MatrixMultiplication.Schonhage

/-- Ordinary scalar headers and two actual canonical signed encoding arrays. -/
@[expose] def input (L m t : ℕ) (a b : Fin (10 ^ L) → ℤ) : List ℕ :=
  [L, m, t] ++ List.ofFn (fun i => Signed.encode (a i)) ++
    List.ofFn (fun i => Signed.encode (b i))

/-- The directory starts immediately after the original input. -/
@[expose] def directoryBase (L : ℕ) : ℕ := 4 + 2 * 10 ^ L

/-- The compact descriptors follow the complete shared directory. -/
@[expose] def recordBase (L m t : ℕ) : ℕ :=
  directoryBase L + (m - t + 1) * 10 ^ L

/-- The actual value array follows three words per emitted record. -/
@[expose] def valueBase (L m t : ℕ) : ℕ := recordBase L m t + 3 * (boxes L m t).card

/-- End of the shared directory, compact descriptors and one complete value table. -/
@[expose] def memoryEnd (L m t : ℕ) : ℕ := valueBase L m t + (boxes L m t).card

/-- One original-input scalar envelope covers all address arithmetic of construction. -/
@[expose] def addressBound (L m t : ℕ) : ℕ :=
  100 * (L + m + t + (m - t + 1) * 10 ^ L + 10)

/-- One signed envelope covers operands even when their opposite array is identically zero. -/
@[expose] def magnitudeBound (L A B : ℕ) : ℕ := A + B + 10 ^ L * (A * B)

@[simp] theorem length_input (L m t : ℕ) (a b : Fin (10 ^ L) → ℤ) :
    (input L m t a b).length = 3 + 2 * 10 ^ L := by simp [input]; omega

/-- The actual input fits under the same original scalar and signed envelopes as execution. -/
theorem input_fits {w L m t A B : ℕ} (a b : Fin (10 ^ L) → ℤ)
    (ha : ∀ i, (a i).natAbs ≤ A) (hb : ∀ i, (b i).natAbs ≤ B)
    (haddr : Fits (w + 2) (addressBound L m t))
    (hmag : GenericRAM.Signed.Fits w (magnitudeBound L A B : ℕ)) :
    InputFits (w + 2) (input L m t a b) := by
  have hp : 1 ≤ 10 ^ L := Nat.one_le_pow L _ (by decide)
  have hS : 10 ^ L ≤ (m - t + 1) * 10 ^ L := Nat.le_mul_of_pos_left _ (by omega)
  constructor
  · rw [length_input]
    exact haddr.of_le (by unfold addressBound; omega)
  · intro v hv
    simp only [input, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with (h | hv) | hv
    · rcases h with rfl | rfl | rfl <;> exact haddr.of_le (by dsimp only [addressBound]; omega)
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
      exact (Signed.encode_fits (hmag.of_natAbs_le ((ha i).trans
        (by unfold magnitudeBound; omega)))).mono (by omega)
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
      exact (Signed.encode_fits (hmag.of_natAbs_le ((hb i).trans
        (by unfold magnitudeBound; omega)))).mono (by omega)

/-- Actual initialized words contain the two original signed arrays at their computed bases. -/
theorem input_readback (L m t : ℕ) (a b : Fin (10 ^ L) → ℤ) :
    let x : Data registers := (State.init (input L m t a b)).data
    x.mem 1 = L ∧ x.mem 2 = m ∧ x.mem 3 = t ∧
      (∀ i : Fin (10 ^ L), x.mem (4 + i.val) = Signed.encode (a i)) ∧
      (∀ i : Fin (10 ^ L), x.mem (4 + 10 ^ L + i.val) = Signed.encode (b i)) := by
  dsimp only
  refine ⟨by simp [State.init, Data.init, input], by simp [State.init, Data.init, input],
    by simp [State.init, Data.init, input], fun i => ?_, fun i => ?_⟩
  · simpa [State.init, input, Block.read, List.append_assoc] using
      Data.init_realizes_append (r := registers) [L, m, t]
        (List.ofFn fun j => Signed.encode (a j)) (List.ofFn fun j => Signed.encode (b j))
        ⟨i.val, by simp⟩
  · have hfour (n : ℕ) : 1 + (1 + (1 + (1 + n))) = 4 + n := by omega
    simpa [State.init, input, Block.read, List.append_assoc, Nat.add_assoc,
      Nat.add_comm, Nat.add_left_comm, hfour] using
      Data.init_realizes_append (r := registers)
        ([L, m, t] ++ List.ofFn fun j => Signed.encode (a j))
        (List.ofFn fun j => Signed.encode (b j)) [] ⟨i.val, by simp⟩

/-- Shared scalar/directory/descriptor setup; this cost is paid once across tiles. -/
@[expose] def geometryTime (L m t : ℕ) : ℕ :=
  4 * L + 20 + (11 * L + 28) * ((m - t + 1) * 10 ^ L)

/-- One compact value-table construction, with dirty-memory-safe scalar setup. -/
@[expose] def tileTime (L m t : ℕ) : ℕ := 328 * (boxes L m t).card + 8

/-- Original input adaptation, shared setup, one tile, and the final halt are charged. -/
@[expose] def timeBound (L m t : ℕ) : ℕ := 4 * L + 19 + geometryTime L m t + tileTime L m t + 1

/-- The physical width threshold uses only original scalar and magnitude parameters. -/
@[expose] def admissionWidth (L m t A B : ℕ) : ℕ :=
  Nat.clog 2 (magnitudeBound L A B + addressBound L m t + 1) + 3

/-- Width admission remains positive at zero depth and zero operands. -/
theorem admissionWidth_pos (L m t A B : ℕ) : 0 < admissionWidth L m t A B := by
  unfold admissionWidth
  omega

/-- The same original-input threshold derives unsigned addresses and signed operand bounds. -/
theorem admission_bounds {W L m t A B : ℕ} (hW : admissionWidth L m t A B ≤ W) :
    0 < W - 2 ∧ Fits W (addressBound L m t) ∧
      GenericRAM.Signed.Fits (W - 2) (magnitudeBound L A B : ℕ) := by
  unfold admissionWidth at hW
  have hs : Nat.clog 2 (magnitudeBound L A B + addressBound L m t + 1) ≤ (W - 2) - 1 := by omega
  have hmag : magnitudeBound L A B < 2 ^ ((W - 2) - 1) := fits_of_lt_clog_le (by omega) hs
  refine ⟨by omega, fits_of_lt_clog_le (by omega) (hs.trans (by omega)), by omega, ?_,
    by exact_mod_cast hmag⟩
  have : 0 ≤ (2 : ℤ) ^ ((W - 2) - 1) := by positivity
  omega

/-- The existing finite cardinality law controls the per-tile memoization cost. -/
theorem tileTime_le (L m t : ℕ) (hm : m ≤ L) (ht : t ≤ m) :
    tileTime L m t ≤ 328 * (m + 1) * ∑ d ∈ Finset.Icc t m, beta L m d + 8 := by
  unfold tileTime
  nlinarith only [card_boxes_le L m t hm ht]

/-- Under the usual depth bound, shared geometry is polynomial-depth times the existing
encoding-array length. This setup is independent of the number of tiles. -/
theorem geometryTime_le (L m t : ℕ) (hm : m ≤ L) :
    geometryTime L m t ≤ 64 * (L + 1) ^ 2 * 10 ^ L := by
  have hp : 1 ≤ 10 ^ L := Nat.one_le_pow L _ (by decide)
  calc
    geometryTime L m t ≤ (4 * L + 20) * 10 ^ L + (11 * L + 28) * ((L + 1) * 10 ^ L) :=
        Nat.add_le_add (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (4 * L + 20) hp)
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega)))
    _ = (4 * L + 20 + (11 * L + 28) * (L + 1)) * 10 ^ L := by ring
    _ ≤ 64 * (L + 1) ^ 2 * 10 ^ L := Nat.mul_le_mul_right _ (by nlinarith)

/-- The directory and descriptors are shared; a retained tile adds exactly one word per box. -/
theorem allocation_le (L m t : ℕ) :
    memoryEnd L m t - directoryBase L ≤ 5 * ((m - t + 1) * 10 ^ L) := by
  have hk := count_eligible_eq_card_boxes L m t ▸
    Nat.count_le (Eligible L (m - t)) (n := (m - t + 1) * 10 ^ L)
  unfold memoryEnd valueBase recordBase
  omega

/-- A fixed constructor bank and constant flat code bound, including its final halt. -/
theorem program_size_le : program.size + 1 ≤ 1024 := by decide

/-- Lookup uses the same fixed bank and bounded code, independently of the depth. -/
theorem lookup_size_le : lookup.size + 1 ≤ 256 := by decide

/-- Construction never inspects the physical width. -/
theorem not_readsWidth : ¬program.ReadsWidth := by decide

/-- Lookup never inspects the physical width. -/
theorem lookup_not_readsWidth : ¬lookup.ReadsWidth := by decide

end

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxTable
