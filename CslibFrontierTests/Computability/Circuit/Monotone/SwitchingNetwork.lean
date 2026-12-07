/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Monotone.SwitchingNetwork
import CslibFrontier.Computability.Circuit.Unfolding

/-!
# Smoke Tests for Monotone Switching Networks (`mL ⊊ mNL`)

Concrete finite witnesses for monotone switching edges/networks, series-parallel formula
simulation, directed `s-t` connectivity evaluation, structural inclusions, and Potechin finite/log
lower-bound instantiations for `CslibFrontier.Computability.Circuit.Monotone.SwitchingNetwork`.
-/

@[expose] public section

namespace CslibFrontierTests.Computability.Circuit.Monotone.SwitchingNetwork

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Monotone

/-- Sample variable-labeled contact edge for concrete switching-network smoke tests. -/
def sampleEdge : MonotoneSwitchingEdge 3 2 := ⟨0, 2, some 1⟩

/-- Sample always-active rectifier edge for concrete switching-network smoke tests. -/
def sampleRectifier : MonotoneSwitchingEdge 3 2 := ⟨0, 1, none⟩

example : sampleEdge.active ![false, true] = true := rfl
example : sampleEdge.active ![true, false] = false := rfl
example : sampleRectifier.active ![false, false] = true := rfl

example :
    ((⟨0, 1, some 0⟩ : MonotoneSwitchingEdge 2 3).mapFin Fin.castSucc).active
      ![true, false, false] = true := rfl

example : (MonotoneSwitchingNetwork.const 2 true).evalUndir ![false, false] = true := by
  rw [MonotoneSwitchingNetwork.evalUndir_const]

example : (MonotoneSwitchingNetwork.const 2 false).evalUndir ![true, true] = false := by
  rw [MonotoneSwitchingNetwork.evalUndir_const]

example : (MonotoneSwitchingNetwork.input 2 1).evalUndir ![false, true] = true := by
  rw [MonotoneSwitchingNetwork.evalUndir_input]; rfl

example : (MonotoneSwitchingNetwork.input 2 1).toDir.evalDir ![false, true] = true := by
  rw [MonotoneSwitchingNetwork.evalDir_toDir, MonotoneSwitchingNetwork.evalUndir_input]; rfl

private def sampleFormula : Formula Monotone.signature 3 :=
  Monotone.and (.input 0) (Monotone.or (.input 1) (.input 2))

example :
    (MonotoneSwitchingNetwork.ofFormula sampleFormula).evalUndir ![true, false, true] = true := by
  rw [MonotoneSwitchingNetwork.evalUndir_ofFormula]
  rfl

example :
    (MonotoneSwitchingNetwork.ofFormula sampleFormula).evalUndir
      ![false, true, true] = false := by
  rw [MonotoneSwitchingNetwork.evalUndir_ofFormula]
  rfl

example : (MonotoneSwitchingNetwork.ofFormula sampleFormula).size ≤ 8 :=
  (MonotoneSwitchingNetwork.size_ofFormula_le_leafSize sampleFormula).trans (by decide)

private def path012 : BitString (3 * 3) := fun e => decide (e.val = 1 ∨ e.val = 5)
private def rev210 : BitString (3 * 3) := fun e => decide (e.val = 7 ∨ e.val = 3)

example : dirDistStConnectivity 3 1 path012 = false := by
  rw [Bool.eq_false_iff, ne_eq, dirDistStConnectivity_eq_true (by omega)]
  rintro ⟨w, hw0, hw2⟩
  change ⟨0, by omega⟩ = w at hw0
  subst hw0
  rcases hw2 with h02 | hadj
  · exact absurd (congrArg Fin.val h02) (by decide)
  · simp only [dirAdj, path012, decide_eq_true_eq] at hadj
    revert hadj
    decide

example : dirDistStConnectivity 3 2 path012 = true := by
  rw [dirDistStConnectivity_eq_true (by omega)]
  refine ⟨⟨1, by omega⟩, ⟨⟨0, by omega⟩, rfl, Or.inr ?_⟩, Or.inr ?_⟩ <;>
    · simp only [dirAdj, path012, decide_eq_true_eq]
      decide

example : (dirStConnSwitchingNetwork 3).size = 3 := rfl

example : (dirStConnSwitchingNetwork 3).evalDir path012 = true := by
  rw [computes_dirStConnSwitchingNetwork]
  refine dirDistStConnectivity_imp_dirStConnectivity (k := 2) ?_
  rw [dirDistStConnectivity_eq_true (by omega)]
  refine ⟨⟨1, by omega⟩, ⟨⟨0, by omega⟩, rfl, Or.inr ?_⟩, Or.inr ?_⟩ <;>
    · simp only [dirAdj, path012, decide_eq_true_eq]
      decide

example : dirStConnBitsLang.slice (3 * 3) path012 = true := by
  rw [slice_dirStConnBitsLang_sq (m := 3) (by omega)]
  refine dirDistStConnectivity_imp_dirStConnectivity (k := 2) ?_
  rw [dirDistStConnectivity_eq_true (by omega)]
  refine ⟨⟨1, by omega⟩, ⟨⟨0, by omega⟩, rfl, Or.inr ?_⟩, Or.inr ?_⟩ <;>
    · simp only [dirAdj, path012, decide_eq_true_eq]
      decide

example : (dirStConnSwitchingNetwork 3).evalDir rev210 = false := by
  rw [computes_dirStConnSwitchingNetwork, Bool.eq_false_iff, ne_eq,
    dirStConnectivity_eq_true (by omega)]
  intro hreach
  rcases hreach.cases_head with h02 | ⟨w, hw, _⟩
  · exact absurd (congrArg Fin.val h02) (by decide)
  · simp only [dirAdj, rev210, decide_eq_true_eq] at hw
    revert hw
    fin_cases w <;> decide

example (N : ℕ) :
    ∃ N' : MonotoneSwitchingNetwork (N * N), N'.UndirComputes (dirStConnectivity N) := by
  by_cases hN : 0 < N
  · obtain ⟨s, -, hC⟩ := MonotoneNL_subset_MonotonePPoly dirStConnBitsLang_mem_MonotoneNL
    obtain ⟨C, hCc, -⟩ := hC (N * N)
    refine ⟨MonotoneSwitchingNetwork.ofFormula (C.toFormula 0), fun x => ?_⟩
    rw [MonotoneSwitchingNetwork.evalUndir_ofFormula]
    have h1 := Circuit.Computes.toFormula hCc 0 x
    simpa only [single, slice_dirStConnBitsLang_sq hN] using h1
  · have hN0 : N = 0 := by omega
    subst hN0
    refine ⟨MonotoneSwitchingNetwork.const (0 * 0) false, fun x => ?_⟩
    rw [MonotoneSwitchingNetwork.evalUndir_const]
    rfl

example (N' : MonotoneSwitchingNetwork ((2 + 6 * 2 ^ 20) * (2 + 6 * 2 ^ 20)))
    (hN' : N'.UndirComputes (dirDistStConnectivity (2 + 6 * 2 ^ 20) 7)) :
    2 ^ 9 ≤ N'.size ^ 2 ∧ 23 ≤ N'.size := by
  have h := pow_le_size_undir_dirDistStConnectivity (r := 1) (m := 2 ^ 20)
    (N := 2 + 6 * 2 ^ 20) (k := 7) (by omega) (by decide) (by decide) hN'
  have hnorm : 2 ^ 9 * 2 ^ 31 ≤ N'.size ^ 2 * 2 ^ 31 := by
    have heq1 : (2 ^ 20) ^ (1 + 1) = 2 ^ 9 * 2 ^ 31 := by decide
    have heq2 : 2 ^ (3 * (1 + 2) ^ 2 + 4) = 2 ^ 31 := by decide
    rw [heq1, heq2] at h
    exact h
  have hsq : 2 ^ 9 ≤ N'.size ^ 2 := Nat.le_of_mul_le_mul_right hnorm (by decide)
  refine ⟨hsq, ?_⟩
  by_contra hlt
  have hle : N'.size ≤ 22 := by omega
  have hpow : N'.size ^ 2 ≤ 22 ^ 2 := Nat.pow_le_pow_left hle 2
  omega

example : dirStConnBitsLang ∉ MonotoneNC 1 :=
  fun h => dirStConnBitsLang_notMem_MonotoneL (MonotoneNC_one_subset_MonotoneL h)

end CslibFrontierTests.Computability.Circuit.Monotone.SwitchingNetwork
