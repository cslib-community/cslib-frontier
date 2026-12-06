/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.SecretSharing.BenalohLeichter
public import Mathlib.Algebra.Field.ZMod

/-!
# Benaloh–Leichter Secret Sharing Step: Checked Instances

Concrete verified instances exercising `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter`
and `Cslib.Circuits.Boolean.PosFormula`:

* 2-of-3 threshold formula `(P0 ∧ P1) ∨ (P0 ∧ P2) ∨ (P1 ∧ P2)` over `ZMod 7`: `¬ IsReadOnce`,
  exact leaf count (`6`), `and`-gate randomness count (`3`), per-party share sizes (`2`),
  equivalence with `AccessStructure.threshold (Fin 3) 2`, concrete share/reconstruction checks on
  `{0, 2}`, `{0, 1}`, and `{1, 2}`, unauthorized `{1}` failure returning `0 ≠ 5`, and
  non-privacy for the non-translation-invariant source `PMF.pure 0`.
* Read-once formula `(P0 ∧ (P1 ∨ P2)) ∨ (P3 ∧ P4)` over `ZMod 2`: `IsReadOnce`, leaf count (`5`),
  `and`-gate randomness count (`2`), per-party share count (`1`), empty-coalition non-authorization,
  concrete share/reconstruction on `{0, 2}`, `{3, 4}`, and additive shares on `{0, 1}`,
  cross-branch unauthorized `{0, 3}` rejection returning `0 ≠ 1`, and non-privacy of
  `PMF.pure 0` on unauthorized `{1, 4}`.
-/

public section

namespace CslibFrontierTests.BenalohLeichter

open Cslib.Circuits.Boolean Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter
open Cslib.Probability.PMF

/-- 2-of-3 threshold monotone formula `(P0 ∧ P1) ∨ (P0 ∧ P2) ∨ (P1 ∧ P2)`. -/
@[expose] def maj3Formula : PosFormula 3 :=
  ((PosFormula.var 0).and (.var 1)).or
    (((PosFormula.var 0).and (.var 2)).or ((PosFormula.var 1).and (.var 2)))

/-- Size, non-read-once, randomness, and access-structure threshold checks for `maj3Formula` over
`ZMod 7`. -/
theorem maj3_sizes_and_threshold :
    ¬ maj3Formula.IsReadOnce ∧
    maj3Formula.leafSize = 6 ∧
    maj3Formula.numAnd = 3 ∧
    (∀ p : Fin 3, maj3Formula.partyLeafCount p = 2) ∧
    Fintype.card (Randomness (ZMod 7) maj3Formula) = 7 ^ 3 ∧
    (∀ p : Fin 3, Fintype.card (Share (ZMod 7) p maj3Formula) = 7 ^ 2) ∧
    Fintype.card ((p : Fin 3) → Share (ZMod 7) p maj3Formula) = 7 ^ 6 ∧
    maj3Formula.accessStructure = AccessStructure.threshold (Fin 3) 2 := by
  refine ⟨?_, rfl, rfl, fun p => by fin_cases p <;> rfl, ?_, fun p => ?_, ?_, ?_⟩
  · simp only [maj3Formula, PosFormula.isReadOnce_or, PosFormula.isReadOnce_and,
      PosFormula.isReadOnce_var, PosFormula.leafSupport_and, PosFormula.leafSupport_or,
      PosFormula.leafSupport_var]
    decide
  · rw [card_randomness]
    rfl
  · rw [card_share]
    fin_cases p <;> rfl
  · rw [card_pi_share]
    rfl
  · ext S
    rw [PosFormula.authorized_accessStructure_iff, AccessStructure.threshold_authorized_iff]
    decide +revert

/-- Concrete sharing/reconstruction on `{0, 2}`, `{0, 1}`, and `{1, 2}`, unauthorized `{1}`
default-`0` rejection, and `PMF.pure 0` privacy failure for `maj3Formula` over `ZMod 7`. -/
theorem maj3_zmod7_witness :
    let rConcrete : Randomness (ZMod 7) maj3Formula :=
      ((2, PUnit.unit, PUnit.unit), ((3, PUnit.unit, PUnit.unit), (4, PUnit.unit, PUnit.unit)))
    reconstruct? maj3Formula {0, 2} (fun p => share rConcrete 5 p.val) = some 5 ∧
    reconstruct? maj3Formula {0, 1} (fun p => share rConcrete 5 p.val) = some 5 ∧
    reconstruct? maj3Formula {1, 2} (fun p => share rConcrete 5 p.val) = some 5 ∧
    (uniformScheme maj3Formula (ZMod 7)).reconstruct {0, 2}
        (fun p => (uniformScheme maj3Formula (ZMod 7)).share rConcrete 5 p.val) = 5 ∧
    reconstruct? maj3Formula {1} (fun p => share rConcrete 5 p.val) = none ∧
    reconstruct maj3Formula {1} (fun p => share rConcrete 5 p.val) = 0 ∧
    AccessStructure.viewDistOf (PMF.pure (0 : Randomness (ZMod 7) maj3Formula))
        (share (F := maj3Formula)) {1} 2 ≠
      AccessStructure.viewDistOf (PMF.pure (0 : Randomness (ZMod 7) maj3Formula))
        (share (F := maj3Formula)) {1} 5 := by
  dsimp only
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro h
  have hv :
      (fun p : ({1} : Finset (Fin 3)) =>
          share (0 : Randomness (ZMod 7) maj3Formula) 2 p.val) ≠
        fun p : ({1} : Finset (Fin 3)) =>
          share (0 : Randomness (ZMod 7) maj3Formula) 5 p.val := by
    intro heq
    have hc := congrArg (fun f => (f ⟨1, by decide⟩).fst.snd ⟨rfl⟩) heq
    exact absurd hc (by decide)
  have h1 := congrArg
    (fun d : PMF ((p : ({1} : Finset (Fin 3))) → Share (ZMod 7) p.val maj3Formula) =>
      d (fun p => share (0 : Randomness (ZMod 7) maj3Formula) 2 p.val)) h
  simp only [AccessStructure.viewDistOf, PMF.pure_map, PMF.pure_apply_self,
    PMF.pure_apply_of_ne _ _ hv] at h1
  exact one_ne_zero h1

/-- Read-once monotone formula `(P0 ∧ (P1 ∨ P2)) ∨ (P3 ∧ P4)`. -/
@[expose] def tree5Formula : PosFormula 5 :=
  ((PosFormula.var 0).and ((PosFormula.var 1).or (.var 2))).or
    ((PosFormula.var 3).and (.var 4))

/-- Read-once property, leaf counts (`5`), `and`-gate count (`2`), and finite share-space sizes
for `tree5Formula` over `ZMod 2`. -/
theorem tree5_readOnce_sizes :
    tree5Formula.IsReadOnce ∧
    tree5Formula.leafSize = 5 ∧
    tree5Formula.numAnd = 2 ∧
    (∀ p : Fin 5, tree5Formula.partyLeafCount p = 1) ∧
    Fintype.card (Randomness (ZMod 2) tree5Formula) = 2 ^ 2 ∧
    (∀ p : Fin 5, Fintype.card (Share (ZMod 2) p tree5Formula) = 2) ∧
    Fintype.card ((p : Fin 5) → Share (ZMod 2) p tree5Formula) = 2 ^ 5 := by
  have hro : tree5Formula.IsReadOnce := by
    simp only [tree5Formula, PosFormula.isReadOnce_or, PosFormula.isReadOnce_and,
      PosFormula.isReadOnce_var, PosFormula.leafSupport_and, PosFormula.leafSupport_or,
      PosFormula.leafSupport_var]
    decide
  refine ⟨hro, rfl, rfl, fun p => by fin_cases p <;> rfl, ?_, fun p => ?_, ?_⟩
  · rw [card_randomness]
    rfl
  · rw [card_share]
    have heq : tree5Formula.partyLeafCount p = 1 := by fin_cases p <;> rfl
    rw [heq, ZMod.card, pow_one]
  · rw [card_pi_share]
    rfl

/-- Concrete reconstruction (`{0, 2}` and `{3, 4}`), additive share reconstruction (`{0, 1}`),
empty-coalition rejection, cross-branch unauthorized `{0, 3}` default-`0` rejection, and
`PMF.pure 0` privacy failure on `{1, 4}` for `tree5Formula` over `ZMod 2`. -/
theorem tree5_zmod2_witness :
    let r₁ : Randomness (ZMod 2) tree5Formula :=
      ((1, PUnit.unit, (PUnit.unit, PUnit.unit)), (1, PUnit.unit, PUnit.unit))
    let r₂ : Randomness (ZMod 2) tree5Formula :=
      ((0, PUnit.unit, (PUnit.unit, PUnit.unit)), (1, PUnit.unit, PUnit.unit))
    ¬ tree5Formula.accessStructure.authorized ∅ ∧
    reconstruct? tree5Formula {0, 2} (fun p => share r₁ 1 p.val) = some 1 ∧
    reconstruct? tree5Formula {3, 4} (fun p => share r₁ 1 p.val) = some 1 ∧
    reconstruct tree5Formula {0, 1} (fun p => share r₁ 1 p.val + share r₂ 0 p.val) = 1 + 0 ∧
    reconstruct? tree5Formula {0, 3} (fun p => share r₁ 1 p.val) = none ∧
    reconstruct tree5Formula {0, 3} (fun p => share r₁ 1 p.val) = 0 ∧
    ¬ tree5Formula.accessStructure.authorized {1, 4} ∧
    AccessStructure.viewDistOf (PMF.pure (0 : Randomness (ZMod 2) tree5Formula))
        (share (F := tree5Formula)) {1, 4} 0 ≠
      AccessStructure.viewDistOf (PMF.pure (0 : Randomness (ZMod 2) tree5Formula))
        (share (F := tree5Formula)) {1, 4} 1 := by
  dsimp only
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · rw [PosFormula.authorized_accessStructure_iff]
    decide
  · rw [PosFormula.authorized_accessStructure_iff]
    decide
  intro h
  have hv :
      (fun p : ({1, 4} : Finset (Fin 5)) =>
          share (0 : Randomness (ZMod 2) tree5Formula) 0 p.val) ≠
        fun p : ({1, 4} : Finset (Fin 5)) =>
          share (0 : Randomness (ZMod 2) tree5Formula) 1 p.val := by
    intro heq
    have hc := congrArg (fun f => (f ⟨1, by decide⟩).fst.snd.fst ⟨rfl⟩) heq
    exact absurd hc (by decide)
  have h1 := congrArg
    (fun d : PMF ((p : ({1, 4} : Finset (Fin 5))) → Share (ZMod 2) p.val tree5Formula) =>
      d (fun p => share (0 : Randomness (ZMod 2) tree5Formula) 0 p.val)) h
  simp only [AccessStructure.viewDistOf, PMF.pure_map, PMF.pure_apply_self,
    PMF.pure_apply_of_ne _ _ hv] at h1
  exact one_ne_zero h1

end CslibFrontierTests.BenalohLeichter
