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
# Benaloh–Leichter Secret Sharing: Checked Instances

Concrete verified instances exercising `Cslib.Crypto.Protocols.SecretSharing.BenalohLeichter`
and `Cslib.Circuits.Boolean.PosFormula`:

* 2-of-3 threshold formula `(P0 ∧ P1) ∨ (P0 ∧ P2) ∨ (P1 ∧ P2)` over `ZMod 7`: exact leaf count
  (`6`), `and`-gate randomness count (`3`), per-party share sizes (`2`), equivalence with
  `AccessStructure.threshold (Fin 3) 2`, concrete share/reconstruct check on `{0, 2}`, universal
  reconstruction on `{0, 1}`, unconditional `none` witness for unauthorized `{1}`, and exact
  `PMF` view indistinguishability on `{1}`.
* Read-once formula `(P0 ∧ (P1 ∨ P2)) ∨ (P3 ∧ P4)` over `ZMod 2`: `IsReadOnce`, leaf count (`5`),
  `and`-gate randomness count (`2`), per-party share count (`1`), empty-coalition non-authorization,
  authorized reconstruction on `{0, 2}` and `{3, 4}`, additive homomorphism on `{0, 1}`,
  unconditional `none` witness on the cross-branch unauthorized set `{0, 3}`, and exact `PMF`
  view indistinguishability on `{0, 3}`.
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

/-- Size, randomness, and access-structure threshold equivalence for `maj3Formula` over
`ZMod 7`. -/
theorem maj3_sizes_and_threshold :
    maj3Formula.leafSize = 6 ∧
    maj3Formula.numAnd = 3 ∧
    (∀ p : Fin 3, maj3Formula.partyLeafCount p = 2) ∧
    Fintype.card (Randomness (ZMod 7) maj3Formula) = 7 ^ 3 ∧
    (∀ p : Fin 3, Fintype.card (Share (ZMod 7) p maj3Formula) = 7 ^ 2) ∧
    Fintype.card ((p : Fin 3) → Share (ZMod 7) p maj3Formula) = 7 ^ 6 ∧
    maj3Formula.accessStructure = AccessStructure.threshold (Fin 3) 2 := by
  refine ⟨rfl, rfl, fun p => by fin_cases p <;> rfl, ?_, fun p => ?_, ?_, ?_⟩
  · rw [card_randomness]
    rfl
  · rw [card_share]
    fin_cases p <;> rfl
  · rw [card_pi_share]
    rfl
  · ext S
    rw [PosFormula.authorized_accessStructure_iff, AccessStructure.threshold_authorized_iff]
    decide +revert

/-- Concrete sharing/reconstruction on `{0, 2}`, universal reconstruction on `{0, 1}`, and
unauthorized `{1}` reconstruction failure + `PMF` view indistinguishability for `maj3Formula` over
`ZMod 7`. -/
theorem maj3_zmod7_witness (r : Randomness (ZMod 7) maj3Formula) (secret : ZMod 7)
    (v : (p : ({1} : Finset (Fin 3))) → Share (ZMod 7) p.val maj3Formula) :
    let rConcrete : Randomness (ZMod 7) maj3Formula :=
      ((2, PUnit.unit, PUnit.unit), ((3, PUnit.unit, PUnit.unit), (4, PUnit.unit, PUnit.unit)))
    reconstruct? maj3Formula {0, 2} (fun p => share rConcrete 5 p.val) = some 5 ∧
    (uniformScheme maj3Formula (ZMod 7)).reconstruct {0, 1}
        (fun p => (uniformScheme maj3Formula (ZMod 7)).share r secret p.val) = secret ∧
    reconstruct? maj3Formula {1} v = none ∧
    (uniformScheme maj3Formula (ZMod 7)).viewDist
        (uniformOfFintype (Randomness (ZMod 7) maj3Formula)) {1} 2 =
      (uniformScheme maj3Formula (ZMod 7)).viewDist
        (uniformOfFintype (Randomness (ZMod 7) maj3Formula)) {1} 5 := by
  dsimp only
  have hAuth02 : maj3Formula.accessStructure.authorized {0, 2} := by
    rw [PosFormula.authorized_accessStructure_iff]
    decide
  have hAuth01 : maj3Formula.accessStructure.authorized {0, 1} := by
    rw [PosFormula.authorized_accessStructure_iff]
    decide
  have hUnauth1 : ¬ maj3Formula.accessStructure.authorized {1} := by
    rw [PosFormula.authorized_accessStructure_iff]
    decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact reconstruct?_share_of_eval_true maj3Formula {0, 2}
      ((PosFormula.authorized_accessStructure_iff maj3Formula {0, 2}).mp hAuth02) _ 5
  · exact (uniformScheme maj3Formula (ZMod 7)).correct r secret {0, 1} hAuth01
  · exact reconstruct?_eq_none_of_eval_false maj3Formula {1} (by decide) v
  · exact (uniformScheme maj3Formula (ZMod 7)).view_indist
      (uniformOfFintype (Randomness (ZMod 7) maj3Formula)) rfl {1} hUnauth1 2 5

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
    have hle : tree5Formula.partyLeafCount p ≤ 1 :=
      PosFormula.IsReadOnce.partyLeafCount_le_one p hro
    have heq : tree5Formula.partyLeafCount p = 1 :=
      le_antisymm hle (by fin_cases p <;> decide)
    rw [heq, ZMod.card, pow_one]
  · rw [card_pi_share]
    rfl

/-- Authorized reconstruction (`{0, 2}` and `{3, 4}`), additive reconstruction (`{0, 1}`),
empty-coalition rejection, and cross-branch unauthorized boundary (`{0, 3}`) for `tree5Formula`
over `ZMod 2`. -/
theorem tree5_zmod2_witness (r₁ r₂ : Randomness (ZMod 2) tree5Formula) (s₁ s₂ : ZMod 2)
    (v : (p : ({0, 3} : Finset (Fin 5))) → Share (ZMod 2) p.val tree5Formula) :
    ¬ tree5Formula.accessStructure.authorized ∅ ∧
    (uniformScheme tree5Formula (ZMod 2)).reconstruct {0, 2}
        (fun p => (uniformScheme tree5Formula (ZMod 2)).share r₁ s₁ p.val) = s₁ ∧
    (uniformScheme tree5Formula (ZMod 2)).reconstruct {3, 4}
        (fun p => (uniformScheme tree5Formula (ZMod 2)).share r₁ s₁ p.val) = s₁ ∧
    reconstruct tree5Formula {0, 1}
        (fun p => share r₁ s₁ p.val + share r₂ s₂ p.val) = s₁ + s₂ ∧
    reconstruct? tree5Formula {0, 3} v = none ∧
    (uniformScheme tree5Formula (ZMod 2)).viewDist
        (uniformOfFintype (Randomness (ZMod 2) tree5Formula)) {0, 3} 0 =
      (uniformScheme tree5Formula (ZMod 2)).viewDist
        (uniformOfFintype (Randomness (ZMod 2) tree5Formula)) {0, 3} 1 := by
  have hAuth02 : tree5Formula.accessStructure.authorized {0, 2} := by
    rw [PosFormula.authorized_accessStructure_iff]
    decide
  have hAuth34 : tree5Formula.accessStructure.authorized {3, 4} := by
    rw [PosFormula.authorized_accessStructure_iff]
    decide
  have hAuth01 : tree5Formula.accessStructure.authorized {0, 1} := by
    rw [PosFormula.authorized_accessStructure_iff]
    decide
  have hUnauth03 : ¬ tree5Formula.accessStructure.authorized {0, 3} := by
    rw [PosFormula.authorized_accessStructure_iff]
    decide
  refine ⟨PosFormula.not_authorized_accessStructure_empty tree5Formula, ?_, ?_, ?_, ?_, ?_⟩
  · exact (uniformScheme tree5Formula (ZMod 2)).correct r₁ s₁ {0, 2} hAuth02
  · exact (uniformScheme tree5Formula (ZMod 2)).correct r₁ s₁ {3, 4} hAuth34
  · exact reconstruct_share_add hAuth01 r₁ r₂ s₁ s₂
  · exact reconstruct?_eq_none_of_eval_false tree5Formula {0, 3} (by decide) v
  · exact (uniformScheme tree5Formula (ZMod 2)).view_indist
      (uniformOfFintype (Randomness (ZMod 2) tree5Formula)) rfl {0, 3} hUnauth03 0 1

end CslibFrontierTests.BenalohLeichter
