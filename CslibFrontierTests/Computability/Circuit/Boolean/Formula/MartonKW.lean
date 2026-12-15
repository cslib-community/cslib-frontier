/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.Formula.MartonTransportationKW
import Mathlib.Tactic.FinCases

/-!
# Tests for `CslibFrontier.Computability.Circuit.Boolean.Formula.MartonTransportationKW`

Concrete verification of:
1. 1-round non-solvability of `KW_{parity 2}` (`¬p.Solves DiffersAt ...` when `p.depth ≤ 1`);
2. Strict `< 1 / 2` expected Marton $T_1$ transportation for the 2-bit lifted protocol
   `pTwoBitBlock0On3` across `m = 3` independent `parity 2` blocks.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Boolean.Formula.MartonKW

open Cslib Cslib.Circuits.Boolean Cslib.Communication Cslib.Probability Cslib.Probability.PMF
  Finset

/-- No 1-round (`depth ≤ 1`) protocol can solve `KW_{parity 2}`: by pigeonhole on the 4 valid input
pairs, `leafCount ≤ 2` forces two incompatible pairs to share a leaf. -/
example (p : KWProtocol (Fin 2)) (hp : p.depth ≤ 1) :
    ¬p.Solves DiffersAt {x | parity 2 x = true} {y | parity 2 y = false} := by
  intro hsolves
  let x₀ : BitString 2 := ![true, false]
  let x₁ : BitString 2 := ![false, true]
  let y₀ : BitString 2 := ![false, false]
  let y₁ : BitString 2 := ![true, true]
  have hx₀ : parity 2 x₀ = true := by decide
  have hx₁ : parity 2 x₁ = true := by decide
  have hy₀ : parity 2 y₀ = false := by decide
  have hy₁ : parity 2 y₁ = false := by decide
  have hleaves : p.leafCount ≤ 2 := by
    have h := p.leafCount_le_two_pow_depth
    have hpow : 2 ^ p.depth ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hp
    omega
  have hneq_row : p.leaf x₀ y₀ ≠ p.leaf x₀ y₁ := by
    intro heq
    have hc0 := hsolves x₀ hx₀ y₀ hy₀
    have hc1 := hsolves x₀ hx₀ y₁ hy₁
    rw [Protocol.run_eq_leafOutput_leaf] at hc0 hc1
    rw [heq] at hc0
    generalize p.leafOutput (p.leaf x₀ y₁) = c at hc0 hc1
    fin_cases c
    · exact hc1 (by decide)
    · exact hc0 (by decide)
  have hneq_col : p.leaf x₀ y₀ ≠ p.leaf x₁ y₀ := by
    intro heq
    have hc0 := hsolves x₀ hx₀ y₀ hy₀
    have hc1 := hsolves x₁ hx₁ y₀ hy₀
    rw [Protocol.run_eq_leafOutput_leaf] at hc0 hc1
    rw [heq] at hc0
    generalize p.leafOutput (p.leaf x₁ y₀) = c at hc0 hc1
    fin_cases c
    · exact hc1 (by decide)
    · exact hc0 (by decide)
  have hneq_diag : p.leaf x₀ y₁ ≠ p.leaf x₁ y₀ := by
    intro heq
    have hm1 := (Protocol.leaf_eq_iff.mp rfl : x₀ ∈ p.leafAlice (p.leaf x₀ y₁) ∧ _)
    have hm2 := (Protocol.leaf_eq_iff.mp heq.symm : x₁ ∈ p.leafAlice (p.leaf x₀ y₁) ∧
      y₀ ∈ p.leafBob (p.leaf x₀ y₁))
    have hrect : p.leaf x₀ y₀ = p.leaf x₀ y₁ := Protocol.leaf_eq_iff.mpr ⟨hm1.1, hm2.2⟩
    exact hneq_row hrect
  have hcard3 : 3 ≤ Fintype.card (Fin p.leafCount) := by
    have hsub : ({p.leaf x₀ y₀, p.leaf x₀ y₁, p.leaf x₁ y₀} :
        Finset (Fin p.leafCount)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hneq_diag]
      · simp [hneq_row, hneq_col]
    rw [← hsub]
    exact Finset.card_le_univ _
  rw [Fintype.card_fin] at hcard3
  omega

/-- Concrete 2-bit protocol lifting `pXor2` to block `0` of `m = 3` independent `parity 2` blocks,
verifying strict `< 1 / 2` expected Marton $T_1$ transportation across its 4 leaves. -/
example :
    let pTwoBitBlock0On3 : Protocol (Fin 3 → BitString 2) (Fin 3 → BitString 2) (Fin 2) :=
      pXor2.comap (fun x => x 0) (fun y => y 0)
    let ν : Unit → Fin 3 → PMF (BitString 2 × BitString 2) := fun _ _ => parity2KWPMF
    let proj : Unit × (Fin 3 → BitString 2 × BitString 2) →
        (Fin 3 → BitString 2) × (Fin 3 → BitString 2) :=
      fun uz => (fun i => (uz.2 i).1, fun i => (uz.2 i).2)
    ∑ ℓ : Fin pTwoBitBlock0On3.leafCount,
        ((liftedBlockPMF (PMF.pure ()) ν).toOuterMeasure
          (protocolLeafEvent pTwoBitBlock0On3 proj Set.univ ℓ)).toReal *
          martonRectTransport1 (fun _ => activeUniformWeight univ) (PMF.pure ()) ν
            (protocolLeafEvent pTwoBitBlock0On3 proj Set.univ ℓ) < 1 / 2 := by
  intro pTwoBitBlock0On3 ν proj
  have hdepth : pTwoBitBlock0On3.depth ≤ 2 := by
    simp [pTwoBitBlock0On3, Protocol.depth_comap, depth_pXor2]
  exact expected_transport_twoBit_protocol_lt_half (by omega) pTwoBitBlock0On3 hdepth _

end CslibFrontierTests.Computability.Circuit.Boolean.Formula.MartonKW
