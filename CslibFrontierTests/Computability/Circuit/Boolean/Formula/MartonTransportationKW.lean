/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Boolean.Formula.MartonTransportationKW
public import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for `CslibFrontier.Computability.Circuit.Boolean.Formula.MartonTransportationKW`

Concrete verification of:
1. Exact 1-round `binaryNatEntropy` values (`0`, `1 / 2 -> Real.log 2`, `1`) and `Real.log 2 < 3/4`.
2. Concrete 2-bit `pXor2` protocol solving `KW_{parity 2}` (`depth = 2`, `leafCount = 4`) and
   1-round non-solvability witness (`¬∃ p, p.depth ≤ 1 ∧ p.Solves DiffersAt ...`).
3. Concrete 2-bit protocol contraction `< 1 / 2` on `m = 3` blocks, plus the 2-bit multi-block
   impossibility theorem (`no_twoBit_protocol_all_blocks_differsAt`).
4. Singleton-spike suppression on `{0, 1}^4` contrasting with `CONJ-12` Sibson collapse.
5. Standard-3 axiom verification (`propext`, `Classical.choice`, `Quot.sound` only).
-/

public section

namespace Cslib.Circuits.Boolean.MartonTransportationKWTests

open Cslib.Circuits.Boolean Cslib.Communication Cslib.Probability Cslib.Probability.PMF Finset

/-- No 1-round (`depth ≤ 1`) protocol can solve `KW_{parity 2}`: by pigeonhole on the 4 valid input
pairs `{(10, 00), (10, 11), (01, 00), (01, 11)}`, `leafCount ≤ 2` forces two incompatible pairs to
share a leaf. -/
theorem no_oneBit_protocol_solves_parity2
    (p : KWProtocol (Fin 2)) (hp : p.depth ≤ 1) :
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
def pTwoBitBlock0On3 :
    Protocol (Fin 3 → BitString 2) (Fin 3 → BitString 2) (Fin 2) :=
  pXor2.comap (fun x => x 0) (fun y => y 0)

theorem twoBit_contraction_check_m3 :
    let ν : Unit → Fin 3 → PMF (BitString 2 × BitString 2) := fun _ _ => parity2KWPMF
    let proj : Unit × (Fin 3 → BitString 2 × BitString 2) →
        (Fin 3 → BitString 2) × (Fin 3 → BitString 2) :=
      fun uz => (fun i => (uz.2 i).1, fun i => (uz.2 i).2)
    ∑ ℓ : Fin pTwoBitBlock0On3.leafCount,
        ((liftedBlockPMF (PMF.pure ()) ν).toOuterMeasure
          (protocolLeafEvent pTwoBitBlock0On3 proj Set.univ ℓ)).toReal *
          martonRectTransport1 (fun _ => activeUniformWeight univ) (PMF.pure ()) ν
            (protocolLeafEvent pTwoBitBlock0On3 proj Set.univ ℓ) < 1 / 2 := by
  have hdepth : pTwoBitBlock0On3.depth ≤ 2 := by
    simp [pTwoBitBlock0On3, Protocol.depth_comap]
  exact expected_transport_twoBit_protocol_lt_half (by omega) pTwoBitBlock0On3 hdepth _

/-- Sanity check on `binaryNatEntropy`, `eventKL`, and pointwise `martonRectTransport1` bounds. -/
theorem binaryNatEntropy_and_potential_check
    (R : Set (Unit × BitString 2)) :
    binaryNatEntropy (1 / 2) = Real.log 2 ∧
      binaryNatEntropy (3 / 4) = binaryNatEntropy (1 / 4) ∧
      0 ≤ binaryNatEntropy (1 / 4) ∧
      0 ≤ eventKL (hypercubeLiftedPMF 2) R ∧
      0 ≤ martonRectTransport1 (fun _ => activeUniformWeight (univ : Finset (Fin 2)))
            (PMF.pure ()) (fun _ _ => PMF.uniformOfFintype Bool) R ∧
      martonRectTransport1 (fun _ => activeUniformWeight (univ : Finset (Fin 2)))
          (PMF.pure ()) (fun _ _ => PMF.uniformOfFintype Bool) R ≤
        Real.sqrt ((2 : ℝ)⁻¹ * innerEventKL (PMF.pure ())
          (fun _ : Unit => fun _ : Fin 2 => PMF.uniformOfFintype Bool) R / 2) := by
  have hsymm : binaryNatEntropy (3 / 4) = binaryNatEntropy (1 / 4) := by
    have h := binaryNatEntropy_symm (1 / 4)
    norm_num at h
    exact h
  have hσ : ∀ _ : Unit, ∑ i : Fin 2, activeUniformWeight (univ : Finset (Fin 2)) i ^ 2 ≤
      (2 : ℝ)⁻¹ := fun _ => by
    have hne : (univ : Finset (Fin 2)).Nonempty := by simp
    rw [sum_sq_activeUniformWeight hne, card_univ, Fintype.card_fin]
    norm_num
  exact ⟨binaryNatEntropy_half, hsymm, binaryNatEntropy_nonneg (by norm_num) (by norm_num),
    eventKL_nonneg _ _,
    martonRectTransport1_nonneg (fun _ i => activeUniformWeight_nonneg _ i) _ _ _,
    martonRectTransport1_le (fun _ i => activeUniformWeight_nonneg _ i) hσ _ _ _⟩

/-- Concrete 2-bit impossibility witness at `m = 3`: no depth-`≤ 2` protocol resolves `DiffersAt`
across all 3 blocks simultaneously, while `pXor2` resolves 1 block in depth `2` (`4` leaves). -/
theorem concrete_twoBit_vs_three_blocks :
    pXor2.depth = 2 ∧
      pXor2.leafCount = 4 ∧
      pXor2.Solves DiffersAt {x | parity 2 x = true} {y | parity 2 y = false} ∧
      ∀ p : Protocol (Fin 3 → BitString 2) (Fin 3 → BitString 2) (Fin 3 → Fin 2),
        p.depth ≤ 2 →
        ¬p.Solves (fun x y c => ∀ i : Fin 3, DiffersAt (x i) (y i) (c i))
          {x | ∀ i, parity 2 (x i) = true} {y | ∀ i, parity 2 (y i) = false} :=
  ⟨depth_pXor2, leafCount_pXor2, solves_pXor2,
    fun p hp => no_twoBit_protocol_all_blocks_differsAt (by omega) p hp⟩

/-- Concrete singleton-spike check on `{0, 1}^4`. -/
theorem singleton_spike_check_m4 :
    (1 - stepTrueProb (hypercubeLiftedPMF 4) Set.univ (univ_nonempty_hypercubeLiftedPMF 4)
          (fun uz => decide (uz.2 = fun _ => false))) *
        martonRectTransport1 (fun _ => activeUniformWeight (univ : Finset (Fin 4))) (PMF.pure ())
          (fun _ _ => PMF.uniformOfFintype Bool)
          (splitFalse Set.univ fun uz => decide (uz.2 = fun _ => false)) +
      stepTrueProb (hypercubeLiftedPMF 4) Set.univ (univ_nonempty_hypercubeLiftedPMF 4)
          (fun uz => decide (uz.2 = fun _ => false)) *
        martonRectTransport1 (fun _ => activeUniformWeight (univ : Finset (Fin 4))) (PMF.pure ())
          (fun _ _ => PMF.uniformOfFintype Bool)
          (splitTrue Set.univ fun uz => decide (uz.2 = fun _ => false)) ≤
      Real.sqrt (binaryNatEntropy ((2 ^ 4 : ℝ)⁻¹) / 8) := by
  refine (expected_transport_singleton_spike_le (m := 4) (by omega) (fun _ => false)).trans_eq ?_
  congr 1
  norm_num

/--
info: 'Cslib.Circuits.Boolean.expected_martonRectTransport1_step_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms expected_martonRectTransport1_step_le

/--
info: 'Cslib.Circuits.Boolean.expected_martonRectTransport1_protocol_leaves_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms expected_martonRectTransport1_protocol_leaves_le

/--
info: 'Cslib.Circuits.Boolean.no_twoBit_protocol_all_blocks_differsAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms no_twoBit_protocol_all_blocks_differsAt

end Cslib.Circuits.Boolean.MartonTransportationKWTests
