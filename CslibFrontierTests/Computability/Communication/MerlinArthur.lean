/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Communication.MerlinArthur
import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Tactic.NormNum

/-!
# Client tests for Merlin–Arthur communication complexity

Verifies concrete non-vacuity witnesses for `MAProtocol` (both an explicit 1-proof-bit, 2-comm-bit
zero-error protocol for 2-bit set intersection and a soundness counterexample for an always-accept
protocol), Klauck's disjointness tradeoff, Aaronson–Wigderson upper bounds, and the equality bound.
-/

open Cslib Cslib.Communication

public section

namespace CslibFrontierTests.Computability.Communication.MerlinArthur

/-- Explicit 1-proof-bit, 2-comm-bit zero-error `MA₁` protocol for 2-bit set intersection
`fun x y => !disjointness x y`: Merlin sends the intersecting coordinate `w 0`, Alice and Bob each
send their bit at that coordinate. -/
noncomputable def intersect2MA : MAProtocol (BitString 2) (BitString 2) where
  proofBits := 1
  verifier w :=
    let idx : Fin 2 := if w 0 then 1 else 0
    PMF.pure <|
      Protocol.alice (fun x => x idx) (.output false)
        (Protocol.bob (fun y => y idx) (.output false) (.output true))

example :
    intersect2MA.SolvesOneSided 0 (fun x y => !disjointness x y) ∧
    intersect2MA.totalCost ≤ 3 := by
  have hrun (w : BitString 1) (x y : BitString 2) :
      (Protocol.alice (fun x => x (if w 0 then 1 else 0)) (.output false)
        (Protocol.bob (fun y => y (if w 0 then 1 else 0)) (.output false) (.output true))).run x y =
        (x (if w 0 then 1 else 0) && y (if w 0 then 1 else 0)) := by
    simp only [Protocol.run_alice, Protocol.run_bob, Protocol.run_output]
    cases x (if w 0 then 1 else 0) <;> cases y (if w 0 then 1 else 0) <;> rfl
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x y hxy
    simp only [disjointness, Bool.not_eq_true', decide_eq_false_iff_not, not_forall] at hxy
    obtain ⟨i, hi⟩ := hxy
    have hxi : x i = true := by cases hx : x i <;> simp_all
    have hyi : y i = true := by cases hy : y i <;> simp_all
    let w : BitString 1 := fun _ => decide (i = 1)
    refine ⟨w, ?_⟩
    dsimp only [MAProtocol.acceptProb, intersect2MA]
    rw [PMF.toOuterMeasure_pure_apply]
    have hmem :
        (Protocol.alice (fun x => x (if w 0 then 1 else 0)) (.output false)
          (Protocol.bob (fun y => y (if w 0 then 1 else 0))
            (.output false) (.output true))) ∈
          {p : Protocol (BitString 2) (BitString 2) Bool | p.run x y = true} := by
      change (Protocol.alice (fun x => x (if w 0 then 1 else 0)) (.output false)
          (Protocol.bob (fun y => y (if w 0 then 1 else 0))
            (.output false) (.output true))).run x y = true
      rw [hrun w x y]
      have hidx : (if w 0 then (1 : Fin 2) else 0) = i := by
        dsimp only [w]
        fin_cases i <;> rfl
      rw [hidx, hxi, hyi]
      rfl
    rw [ite_eq_left hmem, ENNReal.toReal_one]
  · intro x y hxy w
    change BitString 1 at w
    simp only [disjointness, Bool.not_eq_false', decide_eq_true_eq] at hxy
    dsimp only [MAProtocol.acceptProb, intersect2MA]
    rw [PMF.toOuterMeasure_pure_apply]
    have hnmem :
        (Protocol.alice (fun x => x (if w 0 then 1 else 0)) (.output false)
          (Protocol.bob (fun y => y (if w 0 then 1 else 0))
            (.output false) (.output true))) ∉
          {p : Protocol (BitString 2) (BitString 2) Bool | p.run x y = true} := by
      change ¬ (Protocol.alice (fun x => x (if w 0 then 1 else 0)) (.output false)
          (Protocol.bob (fun y => y (if w 0 then 1 else 0))
            (.output false) (.output true))).run x y = true
      rw [hrun w x y, hxy (if w 0 then 1 else 0)]
      exact Bool.false_ne_true
    simp [hnmem]
  · have hcomm : intersect2MA.commCost ≤ 2 :=
      MAProtocol.commCost_le_iff.mpr fun w => by
        simp only [intersect2MA, PublicCoin.depth_pure]
        exact Nat.cast_le.mpr (by simp)
    have hproof : (intersect2MA.proofBits : ENat) = 1 := by simp [intersect2MA]
    rw [MAProtocol.totalCost, hproof]
    exact (add_le_add le_rfl hcomm).trans (by norm_num)

/-- Negative witness: an always-accept protocol fails `Solves (1 / 3) disjointness` on `BitString 1`
because `(fun _ => true, fun _ => true)` is a `0`-input accepted with probability `1 > 1 / 3`. -/
example :
    let M : MAProtocol (BitString 1) (BitString 1) := ⟨0, fun _ => PMF.pure (.output true)⟩
    ¬ M.Solves (1 / 3) (disjointness : BitString 1 → BitString 1 → Bool) := by
  intro M hsol
  have hfalse : disjointness (fun _ : Fin 1 => true) (fun _ : Fin 1 => true) = false := by decide
  have hle := hsol.2 (fun _ => true) (fun _ => true) hfalse Fin.elim0
  have hacc : M.acceptProb Fin.elim0 (fun _ => true) (fun _ => true) = 1 := by
    simp [M, MAProtocol.acceptProb, PMF.toOuterMeasure_pure_apply]
  rw [hacc] at hle
  norm_num at hle

/-- Concrete instantiation of the Aaronson–Wigderson `MA₁` upper bound and `MA` equality bound. -/
example :
    MAProtocol.ecomplexity (1 / 3) (equality : BitString 1 → BitString 1 → Bool) ≤ 2 ∧
    MAProtocol.ecomplexityOneSided (1 / 3)
      (disjointness : BitString 4 → BitString 4 → Bool) ≤ 64 ∧
    MAProtocol.coEcomplexity (1 / 3)
      (disjointness : BitString 8 → BitString 8 → Bool) ≤ 5 := by
  refine ⟨MAProtocol.ecomplexity_equality_le 1, ?_, ?_⟩
  · have hs : Nat.sqrt 4 = 2 := by rw [show (4 : ℕ) = 2 * 2 from rfl, Nat.sqrt_eq]
    have hc : Nat.clog 2 5 = 3 := by decide
    exact (MAProtocol.ecomplexityOneSided_disjointness_le 4).trans (by rw [hs, hc]; norm_num)
  · have hc : Nat.clog 2 8 = 3 := by decide
    exact (MAProtocol.coEcomplexity_disjointness_le (by norm_num) 8).trans (by rw [hc]; norm_num)

end CslibFrontierTests.Computability.Communication.MerlinArthur
