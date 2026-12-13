/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Lifting.Balanced16
public import CslibFrontier.Computability.Communication.Lifting.Multilinear
public import Mathlib.Algebra.Field.Defs
import CslibFrontier.Computability.Communication.Lifting.RealDegree
import CslibFrontier.Computability.Communication.Lifting.DegreeDuality
import CslibFrontier.Computability.Communication.Lifting.ProtocolRank
import CslibFrontier.Computability.Communication.Lifting.SpacedRankGap

/-!
# Constant-size lifting of Boolean-cube Nullstellensatz degree to real communication

The balanced sixteen-letter comparison simulation gives a bit protocol on
balanced eight-letter inputs. The spaced tree supplies a rank witness on exactly
that domain. A depth-zero protocol has a constant answer valid on the entire cube.
-/

public section

namespace Cslib.Communication.Lifting.Spaced

open Cslib.Logic.PL.StabbingPlanes

variable {ι I : Type*} [Fintype ι]

/-- Over any field, a gap of `d` between a full-degree polynomial and its local
representatives forces at least `d / 608136` comparisons. -/
theorem le_real_depth_of_degree_gap {F : Type*} [Field F] {d : ℕ}
    (r : (ι → Bool) → I → Prop) (c : Finset ι → F) (e : I → Finset ι → F)
    (hc : c Finset.univ ≠ 0) (he : ∀ i S, Fintype.card ι < S.card + d → e i S = 0)
    (hr : ∀ z i, r z i → evalMultilinear c z = evalMultilinear (e i) z)
    (p : RealProtocol (ι → Fin 16) (ι → BalancedTable (Fin 16)) I)
    (hp : ∀ x y, r (fun j => decide (x j ∈ (y j).val)) (p.run x y)) : d ≤ 608136 * p.depth := by
  classical
  by_cases hzero : p.depth = 0
  · cases p with
    | output i =>
      let t : BalancedTable (Fin 16) := ⟨{0,1,2,3,4,5,6,7}, by decide⟩
      have hall (z : ι → Bool) : r z i := by
        let x (j : ι) : Fin 16 := if z j then 0 else 8
        have h (j : ι) : decide (x j ∈ t.val) = z j := by
          change decide ((if z j then (0 : Fin 16) else 8) ∈ t.val) = z j
          cases z j <;> decide
        simpa only [h, RealProtocol.run] using hp x (fun _ => t)
      have h := Cslib.Communication.Lifting.le_real_depth_of_degree_gap r c e hc he hr
        (.output i) (fun _ _ => hall _)
      simpa [RealProtocol.depth] using h
    | query => simp [RealProtocol.depth] at hzero
  obtain ⟨P, hP, hrun⟩ := exists_balanced16_protocol r p hp
  obtain ⟨A, hA, x, y, M, N, t, hMN, hN, hgap⟩ := exists_rank_gap c e hc he
  have hle : M.rank ≤ P.leafCount * t := by
    apply P.rank_le_leafCount_mul x y M N _ hN
    intro a b
    apply hMN
    exact hr _ _ (hrun (x a) (y b))
  have hpow : 2 ^ (d / 12) ≤ 2 ^ (5 + P.depth) := by
    rw [pow_add]
    exact (hgap _ hle).trans (Nat.mul_le_mul (by decide) P.leafCount_le_two_pow_depth)
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  omega

/-- A real comparison protocol for the lookup lift of a relation gives one polynomial
per answer, supported on its valid inputs. Their sum is one everywhere and the degrees
are bounded by `608136` times the depth. Encode a promise by allowing all answers outside it. -/
theorem exists_partition_of_real_protocol (F : Type*) [Field F] [Fintype I]
    (r : (ι → Bool) → I → Prop)
    (p : RealProtocol (ι → Fin 16) (ι → BalancedTable (Fin 16)) I)
    (hp : ∀ x y, r (fun j => decide (x j ∈ (y j).val)) (p.run x y)) :
    ∃ e : I → Finset ι → F, (∀ i S, 608136 * p.depth < S.card → e i S = 0) ∧
      (∀ z i, ¬ r z i → evalMultilinear (e i) z = 0) ∧
      ∀ z, (∑ i, evalMultilinear (e i) z) = 1 := by
  by_contra h
  obtain ⟨c, e, hc, he, hr⟩ :=
    exists_degree_gap_of_no_partition (d := 608136 * p.depth + 1) (r := r) (F := F) h
  exact Nat.not_succ_le_self _ (le_real_depth_of_degree_gap r c e hc he hr p hp)

/-- The same degree bound for unrestricted sixteen-entry tables follows by
restricting Bob's inputs to the middle layer. -/
theorem exists_partition_of_index16_protocol (F : Type*) [Field F] [Fintype I]
    (r : (ι → Bool) → I → Prop)
    (p : RealProtocol (ι → Fin 16) (ι → Fin 16 → Bool) I)
    (hp : ∀ x y, r (fun j => y j (x j)) (p.run x y)) :
    ∃ e : I → Finset ι → F, (∀ i S, 608136 * p.depth < S.card → e i S = 0) ∧
      (∀ z i, ¬ r z i → evalMultilinear (e i) z = 0) ∧
      ∀ z, (∑ i, evalMultilinear (e i) z) = 1 := by
  let read (y : ι → BalancedTable (Fin 16)) (j : ι) (a : Fin 16) := decide (a ∈ (y j).val)
  have h := exists_partition_of_real_protocol F r (p.comap id read) (by
    intro x y
    rw [RealProtocol.run_comap]
    exact hp x (read y))
  rwa [RealProtocol.depth_comap] at h

end Cslib.Communication.Lifting.Spaced
