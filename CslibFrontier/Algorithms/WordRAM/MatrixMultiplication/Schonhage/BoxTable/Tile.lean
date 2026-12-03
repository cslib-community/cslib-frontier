/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxTable.TileChildren
public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxTable.Values
public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxTable.Geometry
import Mathlib.Algebra.BigOperators.Fin
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.ListLoop

/-!
# Complete native compact box-value table

The native e-major loop writes one signed value per computed catalogue record. Its
children have smaller actual compact ranks, so no value-table clearing or assumed
table construction is used. Original encoding-array bounds cover all signed partials.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxTable

open Cslib.WordRAM Finset Cslib.Algorithms.MatrixMultiplication.Schonhage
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

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxTable
