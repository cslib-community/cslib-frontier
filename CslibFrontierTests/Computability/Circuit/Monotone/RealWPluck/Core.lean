/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.Bernoulli
import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.Defs
import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.SpreadLemma
import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.TriangleDAG
import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.WPluck
import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.WPluckCore
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# Core tests for `RealWPluck` (Bernoulli, spreadness, weighted plucking, and Triangle-DAGs)

Concrete boundary and non-vacuity checks for `bernoulliProb`, `IsSpread` / `IsUnspread` (including
the sharp `r = 0` failure on `∅`), `WeightedFamily.combine`, `pruneFamily`, `exists_wpluck_step`,
`lemma2_wpluck`, `lemma0_spread_eps`, `circuit_to_triangleDAG`, `triangleDAG_to_circuit` (including
empty `U = ∅`), and `circuitOfMonRealDAG`.
-/

namespace CslibFrontierTests.Computability.Circuit.Monotone.RealWPluck.Core

open Cslib.Circuits.Monotone.RealWPluck

/-! ### Bernoulli measure and spreadness boundaries -/

example :
    bernoulliProb (1 / 3 : ℝ)
        (fun Y : Finset (Fin 2) =>
          ({0} : Finset (Fin 2)) ⊆ Y ∧
            ∀ A ∈ ({({1} : Finset (Fin 2))} : Finset (Finset (Fin 2))), ¬ A ⊆ Y) = 2 / 9 ∧
    bernoulliProb (1 / 4 : ℝ) (fun Y : Finset (Fin 2) => Y.Nonempty) ≤
      bernoulliProb (1 / 2 : ℝ) (fun Y : Finset (Fin 2) => Y.Nonempty) ∧
    bernoulliProb (1 / 2 : ℝ) (fun Y : Finset (Fin 2) => Y.Nonempty) = 3 / 4 := by
  refine ⟨?_, bernoulliProb_mono_param (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ hAB hA => hA.mono hAB), ?_⟩
  · rw [bernoulliProb_factor_disjoint (1 / 3 : ℝ) ({0} : Finset (Fin 2))
      {({1} : Finset (Fin 2))} (by simp)]
    have hev : (fun Y : Finset (Fin 2) =>
        ∀ A ∈ ({({1} : Finset (Fin 2))} : Finset (Finset (Fin 2))), ¬ A ⊆ Y) =
        (fun Y : Finset (Fin 2) => ¬ ({1} : Finset (Fin 2)) ⊆ Y) := by funext Y; simp
    rw [hev, bernoulliProb_compl, bernoulliProb_subset]; norm_num
  · have hne : (fun Y : Finset (Fin 2) => Y.Nonempty) = fun Y => ¬ Y = ∅ := by
      funext Y; exact propext Finset.ne_empty_iff_nonempty.symm
    rw [hne, bernoulliProb_compl]
    have h0 : bernoulliProb (1 / 2 : ℝ) (fun Y : Finset (Fin 2) => Y = ∅) = 1 / 4 := by
      unfold bernoulliProb bernoulliWeight
      rw [Finset.sum_eq_single (∅ : Finset (Fin 2))]
      · norm_num
      · intro Y _ hY; simp [hY]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h0]; norm_num

-- Sharp `r = 0` boundary for `IsUnspread` on `∅`, plus concrete `interBoundA` values.
example :
    IsUnspread (1 / 2 : ℝ) 1 (∅ : Finset (Finset (Fin 2))) ∧
    ¬ IsUnspread (0 : ℝ) 1 (∅ : Finset (Finset (Fin 2))) ∧
    interBoundA 1 1 1 = 1 ∧ interBoundA 1 2 1 = 3 := by
  refine ⟨isUnspread_empty (by norm_num), fun h => ?_, by decide, by decide⟩
  have hlt := h.right ∅ 1 (by simp) le_rfl
  simp at hlt

-- `lemma0_spread_eps` on the 36-spread family of singletons in `Fin 36`.
example :
    let H : Finset (Finset (Fin 36)) :=
      Finset.univ.image (fun i : Fin 36 => ({i} : Finset (Fin 36)))
    (3 : ℝ) / 4 < bernoulliProb (1 / 2 : ℝ) (fun Y => ∃ A ∈ H, A ⊆ Y) := by
  intro H
  have hsp : IsSpread (36 : ℝ) 1 H := by
    have hHcard : H.card = 36 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_injective h),
        Finset.card_univ, Fintype.card_fin]
    have hwidth : ∀ A ∈ H, A.card ≤ 1 := fun A hA => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA; simp
    refine ⟨⟨{0}, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩, hwidth, fun S => ?_⟩
    rw [hHcard]
    by_cases hS : S = ∅
    · subst hS
      have hleR : ((H.filter (fun A => ∅ ⊆ A)).card : ℝ) ≤ 36 := by
        exact_mod_cast (Finset.card_filter_le _ _).trans_eq hHcard
      simpa using hleR
    · by_cases hS1 : S.card = 1
      · have hle : (H.filter (fun A => S ⊆ A)).card ≤ 1 := by
          have hsub : H.filter (fun A => S ⊆ A) ⊆ {S} := fun A hA => by
            obtain ⟨hAH, hSA⟩ := Finset.mem_filter.mp hA
            rw [Finset.mem_singleton]
            exact (Finset.eq_of_subset_of_card_le hSA (by have := hwidth A hAH; omega)).symm
          exact (Finset.card_le_card hsub).trans (by simp)
        have hleR : ((H.filter (fun A => S ⊆ A)).card : ℝ) ≤ 1 := by exact_mod_cast hle
        rw [hS1, pow_one]; linarith
      · have hemp : H.filter (fun A => S ⊆ A) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro A hA hSA
          have h1 := hwidth A hA; have h2 := Finset.card_le_card hSA
          have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hS)
          omega
        rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
  have hceil : Nat.ceil (1 / (1 / 4 : ℝ)) = 4 := by
    have h4 : (1 : ℝ) / (1 / 4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
    rw [h4, Nat.ceil_natCast]
  have hlog : Nat.log 2 (Nat.ceil (1 / (1 / 4 : ℝ)) * 1) = 2 := by rw [hceil]; decide
  have hr : 6 * ((Nat.log 2 (Nat.ceil (1 / (1 / 4 : ℝ)) * 1) + 1 : ℕ) : ℝ) / (1 / 2 : ℝ) ≤
      (36 : ℝ) := by rw [hlog]; norm_num
  have h := lemma0_spread_eps (p := 1 / 2) (ε := 1 / 4) (by norm_num) (by norm_num)
    (by norm_num) hsp hr
  norm_num at h
  exact h

/-! ### Pruning, weighted plucking, and gate combination -/

example :
    let F : WeightedFamily (Fin 2) :=
      { dom := {∅, {0}}, empty_mem := by simp, weight := fun T => if T = ∅ then 2 else 1 }
    (pruneFamily F).dom = {∅} ∧ (pruneFamily F).IsPruned ∧
      (pruneFamily F).eval {0} = F.eval {0} := by
  intro F
  refine ⟨?_, pruneFamily_isPruned F, pruneFamily_eval F {0}⟩
  ext T
  simp only [pruneFamily, F, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl, hdom⟩
    · rfl
    · have hlt := hdom ∅ (Or.inl rfl) (Finset.empty_ssubset.mpr (Finset.singleton_nonempty 0))
      norm_num at hlt
  · rintro rfl
    exact ⟨Or.inl rfl, fun K _ hK => absurd hK (Finset.not_ssubset_empty K)⟩

example :
    let F : WeightedFamily (Fin 2) :=
      { dom := {∅, {0}, {1}}, empty_mem := by simp, weight := fun T => if T = ∅ then 0 else 1 }
    (∃ st : StepData (Fin 2) 1 (2 : ℝ),
      st.famBefore = F ∧ familyPotential st.famAfter.dom < familyPotential F.dom) ∧
    (∃ tr : WPluckTrace 1 (2 : ℝ) F,
      tr.steps ≤ 2 ∧
      (∀ x : Finset (Fin 2), F.eval x ≤ (tr.seq ⟨tr.steps, Nat.lt_succ_self _⟩).eval x)) := by
  intro F
  have hwidth : ∀ T ∈ F.dom, T.card ≤ 1 := fun T hT => by
    rcases Finset.mem_insert.mp hT with rfl | hT'
    · simp
    · rcases Finset.mem_insert.mp hT' with rfl | hT''
      · simp
      · rw [Finset.mem_singleton.mp hT'']; simp
  have hpruned : F.IsPruned := fun K hK T hT hKT => by
    have hKcard : K.card < T.card := Finset.card_lt_card hKT
    have hTle := hwidth T hT
    have hK0 : K = ∅ := Finset.card_eq_zero.mp (by omega)
    have hTne : T ≠ ∅ := (Finset.card_pos.mp (by omega)).ne_empty
    subst hK0; simp [F, hTne]
  have hnot : ¬ IsUnspread (2 : ℝ) 1 F.dom := fun hun => by
    have hlt := hun.right ∅ 1 (by simp) le_rfl
    have hfilt : F.dom.filter (fun T => T.card = 1 ∧ ∅ ⊆ T) = {{0}, {1}} := by
      ext T
      simp only [F, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Finset.empty_subset, and_true]
      constructor
      · rintro ⟨rfl | rfl | rfl, hc⟩
        · simp at hc
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), by simp⟩
        · exact ⟨Or.inr (Or.inr rfl), by simp⟩
    rw [hfilt] at hlt
    have hcard : ({({0} : Finset (Fin 2)), {1}} : Finset (Finset (Fin 2))).card = 2 := by decide
    rw [hcard, Finset.card_empty] at hlt
    norm_num at hlt
  obtain ⟨st, hst⟩ := exists_wpluck_step (by norm_num : (0 : ℝ) < 2) F hpruned hwidth hnot
  obtain ⟨tr, hmono, _⟩ := lemma2_wpluck (by norm_num : (0 : ℝ) < 2) F hwidth
  have hpot : familyPotential F.dom = 2 := by decide
  exact ⟨⟨st, hst, by have := st.pot_drop; rw [hst] at this; omega⟩,
    ⟨tr, tr.steps_le.trans_eq hpot, hmono⟩⟩

/-! ### Triangle-DAG, MonRealDAG, and empty-domain boundary -/

example :
    let U : Finset (Finset (Fin 1)) := {{0}}
    let V : Finset (Finset (Fin 1)) := {∅}
    minMonotoneRealCircuitSize U V = 0 ∧ minTriangleDAGSize U V = 0 ∧
    (∃ C : MonotoneRealCircuit 2 1 0, Separates C ∅ V) := by
  intro U V
  let C0 : MonotoneRealCircuit 2 1 0 :=
    { gateFn := Fin.elim0, gateMono := fun g => Fin.elim0 g,
      gateIn := fun g => Fin.elim0 g, out := Wire.input 0 }
  let T : TriangleDAG 1 0 U V :=
    { left := fun g => Fin.elim0 g, right := fun g => Fin.elim0 g,
      upper := Fin.elim0, lower := Fin.elim0, out := Sum.inl 0,
      cover_step := fun g => Fin.elim0 g, cover_root := fun x hx y hy => by simp_all [U, V] }
  let Tempty : TriangleDAG 1 0 (∅ : Finset (Finset (Fin 1))) V :=
    { left := fun g => Fin.elim0 g, right := fun g => Fin.elim0 g,
      upper := Fin.elim0, lower := Fin.elim0, out := Sum.inl 0,
      cover_step := fun g => Fin.elim0 g,
      cover_root := fun _ hx => absurd hx (Finset.notMem_empty _) }
  refine ⟨Nat.eq_zero_of_le_zero (minMonotoneRealCircuitSize_le C0 fun x hx y hy => by
      simp_all [C0, U, V, MonotoneRealCircuit.eval, MonotoneRealCircuit.evalWire]),
    Nat.eq_zero_of_le_zero (minTriangleDAGSize_le T),
    triangleDAG_to_circuit Tempty⟩

example :
    let D : Cslib.Logic.PL.CuttingPlanes.MonRealDAG 2 ℝ :=
      { size := 3, hPos := by decide,
        gates := fun t =>
          if h0 : t.val = 0 then .var 0 0 1 (by norm_num)
          else if h1 : t.val = 1 then .var 1 0 1 (by norm_num)
          else .bin ⟨0, by omega⟩ ⟨1, by omega⟩ min
            (fun _ _ _ _ h1 h2 => min_le_min h1 h2) }
    (circuitOfMonRealDAG D).eval {0, 1} = 1 ∧ (circuitOfMonRealDAG D).eval {0} = 0 := by
  intro D
  rw [eval_circuitOfMonRealDAG, eval_circuitOfMonRealDAG]
  have heval : ∀ (x : Fin 2 → Bool),
      D.eval x = min (if x 0 then (1 : ℝ) else 0) (if x 1 then (1 : ℝ) else 0) := fun x => by
    have hroot : D.eval x = D.evalWire x ⟨2, by dsimp only [D]; decide⟩ := rfl
    have hbin := D.evalWire_bin x ⟨2, by dsimp only [D]; decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩
      min (fun _ _ _ _ h1 h2 => min_le_min h1 h2) (by dsimp only [D]; rfl)
    have hv0 := D.evalWire_var x ⟨0, by dsimp only [D]; decide⟩ 0 0 1 (by norm_num)
      (by dsimp only [D]; rfl)
    have hv1 := D.evalWire_var x ⟨1, by dsimp only [D]; decide⟩ 1 0 1 (by norm_num)
      (by dsimp only [D]; rfl)
    rw [hroot, hbin, hv0, hv1]
  rw [heval, heval]; simp

end CslibFrontierTests.Computability.Circuit.Monotone.RealWPluck.Core
