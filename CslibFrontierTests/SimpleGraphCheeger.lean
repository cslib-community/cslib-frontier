/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Init
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Cheeger
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for Normalized and Combinatorial Graph Laplacian Cheeger Inequalities

Non-vacuous concrete witnesses exercising
`CslibFrontier.Foundations.Combinatorics.SimpleGraph.Cheeger`:

1. **4-cycle `C_4` (`cycleGraph 4`)**: exact conductance `h_{C_4} = 1 / 2`, exact isoperimetric
   number `h'_{C_4} = 1`, exact normalized spectral gap `λ_{C_4} = 1 = 2 h_{C_4}` (tightness of
   [Chung1997], Lemma 2.1), exact algebraic connectivity `λ'_1(C_4) = 2`, and strict Cheeger lower
   bound `1 / 8 < (cycleGraph 4).normSpectralGap`.
2. **Isolated-vertex model boundary (`edgePlusIsolated` on `Fin 3`)**: single edge `{0, 1}` plus
   isolated vertex `2` (`degree 2 = 0`), which is disconnected with
   `isoperimetricNum = algConnectivity = 0` yet has `conductance = 1 > 0`, witnessing why
   `∀ v, 0 < G.degree v` is required in `connected_iff_conductance_pos` and
   `connected_iff_normSpectralGap_pos`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.SimpleGraphCheeger

open Finset Matrix SimpleGraph

/-! ### 1. Exact conductance and spectral gap of `C_4` -/

theorem cycleGraph_four_isRegular : (cycleGraph 4).IsRegularOfDegree 2 :=
  fun v => cycleGraph_degree_three_le (n := 1) (v := v)

theorem cycleGraph_four_conductance : (cycleGraph 4).conductance = 1 / 2 := by
  have hne_bot : cycleGraph 4 ≠ ⊥ := by
    intro h
    have hadj : (cycleGraph 4).Adj 0 1 := by decide
    rw [h] at hadj
    exact hadj
  refine le_antisymm ?_ ?_
  · let S₀ : Finset (Fin 4) := {0, 1}
    have hvol : (cycleGraph 4).vol S₀ = 4 := by
      rw [cycleGraph_four_isRegular.vol_eq]; decide
    have htot : (cycleGraph 4).totalVol = 8 := by
      rw [totalVol, cycleGraph_four_isRegular.vol_eq]; decide
    have hinter : #((cycleGraph 4).interedges S₀ S₀ᶜ) = 2 := by decide
    have hle := (cycleGraph 4).conductance_le_setConductance (S := S₀) (by
      have hc := (cycleGraph 4).vol_add_vol_compl S₀; omega)
    rw [(cycleGraph 4).setConductance_eq_of_two_mul_vol_le (by omega), hinter, hvol] at hle
    norm_num at hle
    exact hle
  · refine ((cycleGraph 4).le_conductance_iff hne_bot).2 fun S hpos h2 => ?_
    have hcheck : ∀ T : Finset (Fin 4),
        0 < 2 * #T → 2 * (2 * #T) ≤ 2 * #(univ : Finset (Fin 4)) →
          2 * #T ≤ 2 * #((cycleGraph 4).interedges T Tᶜ) := by decide
    rw [cycleGraph_four_isRegular.vol_eq] at hpos h2 ⊢
    rw [totalVol, cycleGraph_four_isRegular.vol_eq] at h2
    have hnat : ((2 * #S : ℕ) : ℝ) ≤ 2 * #((cycleGraph 4).interedges S Sᶜ) := by
      exact_mod_cast hcheck S hpos h2
    push_cast at hnat ⊢
    linarith

theorem cycleGraph_four_isoperimetricNum : (cycleGraph 4).isoperimetricNum = 1 := by
  have h := cycleGraph_four_isRegular.conductance_eq zero_lt_two
  rw [cycleGraph_four_conductance] at h
  linarith

theorem cycleGraph_four_normSpectralGap : (cycleGraph 4).normSpectralGap = 1 := by
  have hle : (cycleGraph 4).normSpectralGap ≤ 1 := by
    have h := (cycleGraph 4).normSpectralGap_le_two_mul_conductance
    rw [cycleGraph_four_conductance] at h
    linarith
  have hne_bot : cycleGraph 4 ≠ ⊥ := by
    intro h
    have hadj : (cycleGraph 4).Adj 0 1 := by decide
    rw [h] at hadj
    exact hadj
  refine le_antisymm hle
    (((cycleGraph 4).le_normSpectralGap_iff hne_bot).2 fun f horth hpos => ?_)
  rw [(cycleGraph 4).normRayleigh_def]
  simp only [cycleGraph_four_isRegular.degree_eq, Nat.cast_ofNat] at horth hpos ⊢
  rw [le_div_iff₀ hpos, one_mul, ← toLinearMap₂'_apply',
    (cycleGraph 4).lapMatrix_toLinearMap₂' ℝ f]
  have hsum4 : f 0 + f 1 + f 2 + f 3 = 0 := by
    rw [Fin.sum_univ_four] at horth
    linarith
  have hdenom4 : ∑ v : Fin 4, f v ^ 2 * 2 = 2 * (f 0 ^ 2 + f 1 ^ 2 + f 2 ^ 2 + f 3 ^ 2) := by
    rw [Fin.sum_univ_four]; ring
  have hnum4 : (∑ i : Fin 4, ∑ j : Fin 4, if (cycleGraph 4).Adj i j then (f i - f j) ^ 2 else 0) =
      2 * ((f 0 - f 1) ^ 2 + (f 1 - f 2) ^ 2 + (f 2 - f 3) ^ 2 + (f 3 - f 0) ^ 2) := by
    simp only [Fin.sum_univ_four]
    have h00 : ¬ (cycleGraph 4).Adj 0 0 := by decide
    have h01 : (cycleGraph 4).Adj 0 1 := by decide
    have h02 : ¬ (cycleGraph 4).Adj 0 2 := by decide
    have h03 : (cycleGraph 4).Adj 0 3 := by decide
    have h10 : (cycleGraph 4).Adj 1 0 := by decide
    have h11 : ¬ (cycleGraph 4).Adj 1 1 := by decide
    have h12 : (cycleGraph 4).Adj 1 2 := by decide
    have h13 : ¬ (cycleGraph 4).Adj 1 3 := by decide
    have h20 : ¬ (cycleGraph 4).Adj 2 0 := by decide
    have h21 : (cycleGraph 4).Adj 2 1 := by decide
    have h22 : ¬ (cycleGraph 4).Adj 2 2 := by decide
    have h23 : (cycleGraph 4).Adj 2 3 := by decide
    have h30 : (cycleGraph 4).Adj 3 0 := by decide
    have h31 : ¬ (cycleGraph 4).Adj 3 1 := by decide
    have h32 : (cycleGraph 4).Adj 3 2 := by decide
    have h33 : ¬ (cycleGraph 4).Adj 3 3 := by decide
    simp only [h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33,
      ↓reduceIte]
    ring
  rw [hdenom4, hnum4, mul_div_cancel_left₀ _ two_ne_zero]
  have hid : ((f 0 - f 1) ^ 2 + (f 1 - f 2) ^ 2 + (f 2 - f 3) ^ 2 + (f 3 - f 0) ^ 2) -
      2 * (f 0 ^ 2 + f 1 ^ 2 + f 2 ^ 2 + f 3 ^ 2) =
        2 * (f 0 + f 2) ^ 2 - 2 * (f 0 + f 2) * (f 0 + f 1 + f 2 + f 3) := by ring
  rw [hsum4, mul_zero, sub_zero] at hid
  linarith [sq_nonneg (f 0 + f 2)]

theorem cycleGraph_four_algConnectivity : (cycleGraph 4).algConnectivity = 2 := by
  have h := cycleGraph_four_isRegular.normSpectralGap_eq zero_lt_two
  rw [cycleGraph_four_normSpectralGap] at h
  linarith

theorem cycleGraph_four_strict_cheeger : 1 / 8 < (cycleGraph 4).normSpectralGap := by
  have h := (cycleGraph 4).conductance_sq_div_two_lt_normSpectralGap
    (by rw [cycleGraph_four_conductance]; norm_num)
  rw [cycleGraph_four_conductance] at h
  norm_num at h
  exact h

/-! ### 2. Isolated-vertex model boundary (`edgePlusIsolated` on `Fin 3`) -/

/-- Graph on `Fin 3` with a single edge `{0, 1}` and isolated vertex `2`. -/
def edgePlusIsolated : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩⟩
  loopless := ⟨fun _ h => by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)⟩

instance : DecidableRel edgePlusIsolated.Adj :=
  fun u v => inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)))

theorem edgePlusIsolated_degree_two : edgePlusIsolated.degree 2 = 0 := by decide

theorem edgePlusIsolated_not_connected : ¬ edgePlusIsolated.Connected := by
  intro hconn
  obtain ⟨p⟩ := hconn 2 0
  obtain ⟨d, -, hd2, _⟩ := p.exists_boundary_dart ({2} : Set (Fin 3)) rfl (by decide)
  have hadj := d.adj
  rw [Set.mem_singleton_iff] at hd2
  rw [hd2] at hadj
  rcases hadj with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)

theorem edgePlusIsolated_isoperimetricNum : edgePlusIsolated.isoperimetricNum = 0 := by
  refine le_antisymm ?_ edgePlusIsolated.isoperimetricNum_nonneg
  have hmul :=
    edgePlusIsolated.isoperimetricNum_mul_card_le (S := ({2} : Finset (Fin 3))) (by decide)
  have hinter : #(edgePlusIsolated.interedges ({2} : Finset (Fin 3)) ({2} : Finset (Fin 3))ᶜ) = 0 :=
    by decide
  rw [card_singleton, Nat.cast_one, mul_one, hinter, Nat.cast_zero] at hmul
  exact hmul

theorem edgePlusIsolated_algConnectivity : edgePlusIsolated.algConnectivity = 0 := by
  have hle := edgePlusIsolated.algConnectivity_le_two_mul_isoperimetricNum
  rw [edgePlusIsolated_isoperimetricNum, mul_zero] at hle
  exact le_antisymm hle edgePlusIsolated.algConnectivity_nonneg

/-- Despite being disconnected, `edgePlusIsolated` has `conductance = 1` because `vol {2} = 0`
excludes `{2}` from positive-volume cuts, demonstrating why `∀ v, 0 < G.degree v` is necessary in
`SimpleGraph.connected_iff_conductance_pos`. -/
theorem edgePlusIsolated_conductance : edgePlusIsolated.conductance = 1 := by
  have hne_bot : edgePlusIsolated ≠ ⊥ := by
    intro h
    have hadj : edgePlusIsolated.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
    rw [h] at hadj
    exact hadj
  refine le_antisymm edgePlusIsolated.conductance_le_one ?_
  refine (edgePlusIsolated.le_conductance_iff hne_bot).2 fun S hpos h2 => ?_
  rw [one_mul]
  have hcheck : ∀ T : Finset (Fin 3),
      0 < edgePlusIsolated.vol T → 2 * edgePlusIsolated.vol T ≤ edgePlusIsolated.totalVol →
        edgePlusIsolated.vol T ≤ #(edgePlusIsolated.interedges T Tᶜ) := by
    simp only [vol, totalVol]
    decide
  exact_mod_cast hcheck S hpos h2

end CslibFrontierTests.SimpleGraphCheeger
