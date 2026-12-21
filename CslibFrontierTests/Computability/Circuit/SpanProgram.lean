/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.SpanProgram.EqualityLifting
import CslibFrontier.Computability.Circuit.SpanProgram.RankLowerBound
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for monotone span programs (equality lifting and rank lower bounds)

Concrete witnesses for monotone formula compilation, `stConnectivity` incidence span programs,
non-vacuous `MonotoneSpanProgram` witnesses computing `GenReachable 2` over `ZMod 2` and `ℚ`,
positive/negative/empty `GenReachable 3` boundaries, and quantitative `GenReachable` bounds.
-/

namespace CslibFrontierTests.Computability.Circuit.SpanProgram

open Cslib Cslib.Circuits Cslib.Circuits.MonotoneSpanProgram

/-! ### Formula compilation and `stConnectivity` incidence span program -/

example :
    ∃ P : MonotoneSpanProgram ℝ (Fin 2),
      P.size ≤ 2 ∧ ¬ P.Accepts ∅ ∧ P.Accepts {0} := by
  let φ : Formula Monotone.signature 2 := Monotone.or (.input 0) (.input 1)
  obtain ⟨P, hsz, hacc⟩ := exists_monotoneSpanProgram_of_formula ℝ φ (by decide)
  refine ⟨P, by simpa [φ, Monotone.or, Fin.sum_univ_two] using hsz, ?_, ?_⟩
  · simpa [φ] using hacc (fun _ => false)
  · have h1 := hacc (fun i => decide (i = 0))
    have hfilt : (Finset.univ.filter fun i : Fin 2 => decide (i = 0) = true) = {0} := by decide
    rw [hfilt] at h1
    exact h1.mpr (by decide)

example :
    ∃ P : MonotoneSpanProgram ℝ (Fin (BitString.Graph.edgeCount 3)),
      P.size = 3 ∧ ¬ P.Accepts ∅ ∧ P.Accepts Finset.univ := by
  obtain ⟨P, hsz, hacc⟩ :=
    exists_monotoneSpanProgram_stConnectivity ℝ (s := (0 : Fin 3)) (t := (2 : Fin 3)) (by decide)
  refine ⟨P, by rw [hsz, BitString.Graph.edgeCount_eq_choose]; decide, ?_, ?_⟩
  · have h0 := hacc (fun _ => false)
    have hnr :
        ¬ (BitString.Graph.graph (fun _ : Fin (BitString.Graph.edgeCount 3) => false)).Reachable
          (0 : Fin 3) (2 : Fin 3) := by
      rintro ⟨w⟩
      cases w with
      | cons hab _ =>
        have hbit := (BitString.Graph.graph_adj hab.ne).mp hab
        simp at hbit
    have hf : BitString.Graph.stConnectivity (0 : Fin 3) (2 : Fin 3) (fun _ => false) ≠ true := by
      rw [Ne, BitString.Graph.stConnectivity_eq_true]; exact hnr
    simpa using mt h0.mp hf
  · have h1 := hacc (fun _ => true)
    have hr :
        (BitString.Graph.graph (fun _ : Fin (BitString.Graph.edgeCount 3) => true)).Reachable
          (0 : Fin 3) (2 : Fin 3) :=
      SimpleGraph.Adj.reachable ((BitString.Graph.graph_adj (by decide : (0 : Fin 3) ≠ 2)).mpr rfl)
    simpa using h1.mpr (BitString.Graph.stConnectivity_eq_true.mpr hr)

/-! ### `GenReachable` span program witnesses and boundaries -/

example :
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    (∃ P : MonotoneSpanProgram (ZMod 2) (Fin 2 × Fin 2 × Fin 2),
      P.size = 1 ∧ ∀ S, P.Accepts S ↔ GenReachable 2 S) ∧
    (∃ P : MonotoneSpanProgram ℚ (Fin 2 × Fin 2 × Fin 2),
      P.size = 1 ∧ ∀ S, P.Accepts S ↔ GenReachable 2 S) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hgenTwo : ∀ (K : Type) [Field K],
      ∃ P : MonotoneSpanProgram K (Fin 2 × Fin 2 × Fin 2),
        P.size = 1 ∧ ∀ S, P.Accepts S ↔ GenReachable 2 S := by
    intro K _
    let P : MonotoneSpanProgram K (Fin 2 × Fin 2 × Fin 2) :=
      { tailDim := 0, rowDim := fun e => if e = (0, 0, 1) then 1 else 0,
        matrix := fun _ => Matrix.of fun _ _ => 1 }
    refine ⟨P, by simp [size, P], fun S => ?_⟩
    have hgen : GenReachable 2 S ↔ ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2) ∈ S := by
      constructor
      · rintro ⟨_, hreach⟩
        by_contra hnot
        have hclosed : IsGenClosed S ({0} : Finset (Fin 2)) := fun u v w hmem hu hv => by
          rw [Finset.mem_singleton] at hu hv ⊢
          subst hu
          subst hv
          fin_cases w
          · rfl
          · exact absurd hmem hnot
        have h1 : (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) :=
          hreach {0} (Finset.mem_singleton_self 0) hclosed
        simp at h1
      · intro hmem
        exact ⟨by omega, fun C h0C hclosed => hclosed 0 0 1 hmem h0C h0C⟩
    rw [hgen]
    constructor
    · intro hacc
      by_contra hnot
      refine P.not_accepts_of_exists_nullVector (fun _ => 1) rfl (fun e he => ?_) hacc
      have hne : e ≠ (0, 0, 1) := fun h => hnot (h ▸ he)
      ext r
      exact absurd (by simpa [P, hne] using r.isLt : r.val < 0) (Nat.not_lt_zero _)
    · intro hmem
      rw [P.accepts_iff_exists_vecMul]
      refine ⟨fun e _ => if e.val = (0, 0, 1) then 1 else 0, ?_⟩
      rw [Finset.sum_eq_single ⟨(0, 0, 1), hmem⟩]
      · ext j
        obtain rfl : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
        rw [target_zero]
        change (∑ _ : Fin 1, (1 : K) * 1) = 1
        simp
      · intro e _ hne
        have hne' : e.val ≠ (0, 0, 1) := fun h => hne (Subtype.ext h)
        ext j
        simp [Matrix.vecMul, dotProduct, hne']
      · intro h
        exact absurd (Finset.mem_univ _) h
  exact ⟨hgenTwo (ZMod 2), hgenTwo ℚ⟩

example :
    GenReachable 3 ({(0, 0, 1), (0, 1, 2)} : Finset (Fin 3 × Fin 3 × Fin 3)) ∧
    ¬ GenReachable 3 ({(0, 0, 1), (1, 2, 2)} : Finset (Fin 3 × Fin 3 × Fin 3)) ∧
    ¬ GenReachable 3 ∅ := by
  refine ⟨?_, ?_, not_genReachable_empty (by omega)⟩
  · refine ⟨by omega, fun C h0C hclosed => ?_⟩
    exact hclosed 0 1 2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) h0C
      (hclosed 0 0 1 (Finset.mem_insert_self _ _) h0C h0C)
  · rintro ⟨_, hreach⟩
    have hclosed :
        IsGenClosed ({(0, 0, 1), (1, 2, 2)} : Finset (Fin 3 × Fin 3 × Fin 3))
          ({0, 1} : Finset (Fin 3)) := fun u v w hmem hu hv => by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · simp
      · simp at hv
    have h2 : (2 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := hreach {0, 1} (by simp) hclosed
    simp at h2

example (P : MonotoneSpanProgram ℚ (Fin 158 × Fin 158 × Fin 158))
    (hP : ∀ S, P.Accepts S ↔ GenReachable 158 S) : 3 ≤ P.size := by
  have h := three_mul_four_pow_le_four_mul_size_of_separates_gen (h := 2) (by omega)
    (by norm_num) P (fun S hS => (hP S).mpr hS) (fun S hS hA => hS ((hP S).mp hA))
  omega

end CslibFrontierTests.Computability.Circuit.SpanProgram
