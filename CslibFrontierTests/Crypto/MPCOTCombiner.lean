/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/
module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.OTCombiner

/-! # Tests for Information-Theoretic 1-out-of-2 OT Combiners

Concrete boundary and non-vacuity witnesses over `ZMod 7` (`k = 2`) and `ZMod 2` (`k = 3`,
`k = 1`) for:
- `(2, 3)`-robust OT combiner (`robust23OTBatchProtocol`) with a `.bothLeaky` fault at any single
  index `0`, `1`, `2`, witnessing non-vacuity of `AtMostOneFaulty`;
- Negative boundary witnesses: two-fault `AtMostOneFaulty` violations, residual `scLeakage` /
  `rcLeakage` profiles, and `senderBatchOTCombiner_leaks_to_corrupt_receiver` when neither
  candidate is sender-private.
-/

public section

namespace CslibFrontierTests.Crypto.MPCOTCombiner

open Cslib Cslib.Crypto.Protocols.MPC

/-- Positive boundary witness: a single `.bothLeaky` candidate at any index `0`, `1`, `2` satisfies
`AtMostOneFaulty` and yields a simulator for `robust23OTBatchProtocol` over `ZMod 7` (`k = 2`) and
`ZMod 2` (`k = 3`, `k = 1`). -/
theorem robust23_atMostOneFaulty_zmod7_and_zmod2_witness (idx : Fin 3) :
    let mode : Fin 3 → OTLeakage := fun j => if j = idx then .bothLeaky else .ideal
    AtMostOneFaulty mode ∧
      (∃ S, PerfectSemiHonestPrivate (robust23OTBatchProtocol 2 (ZMod 7))
        (otBehaviorWorld 2 (ZMod 7) mode) (batchOTFunctionality 2 (ZMod 7)) S) ∧
      (∃ S, PerfectSemiHonestPrivate (robust23OTBatchProtocol 3 (ZMod 2))
        (otBehaviorWorld 3 (ZMod 2) mode) (batchOTFunctionality 3 (ZMod 2)) S) ∧
      (∃ S, PerfectSemiHonestPrivate (robust23OTBatchProtocol 1 (ZMod 2))
        (otBehaviorWorld 1 (ZMod 2) mode) (batchOTFunctionality 1 (ZMod 2)) S) := by
  intro mode
  have hfault : AtMostOneFaulty mode := by
    intro i j hij
    fin_cases idx <;> fin_cases i <;> fin_cases j <;> simp [mode] at hij ⊢
  exact ⟨hfault,
    perfectSemiHonestPrivate_robust23OTBatchProtocol 2 (ZMod 7) mode hfault,
    perfectSemiHonestPrivate_robust23OTBatchProtocol 3 (ZMod 2) mode hfault,
    perfectSemiHonestPrivate_robust23OTBatchProtocol 1 (ZMod 2) mode hfault⟩

/-- Negative boundary witness: two faulty candidates violate `AtMostOneFaulty`, `scLeakage` /
`rcLeakage` preserve residual leakage on the non-protected party, and two non-sender-private
candidates fail sender privacy in `senderBatchOTCombiner`. -/
theorem negative_admissibility_and_leakage_witness :
    (¬ AtMostOneFaulty (Fin.cases .receiverLeaky (Fin.cases .bothLeaky (fun _ => .ideal)))) ∧
    (¬ AtMostOneFaulty (fun _ : Fin 3 => .senderLeaky)) ∧
    scLeakage .ideal .receiverLeaky = .receiverLeaky ∧
    rcLeakage .ideal .senderLeaky = .ideal ∧
    (¬ ∃ S, PerfectSemiHonestPrivate (senderBatchOTCombiner Bool false true 1 (ZMod 2))
      (otBehaviorWorld 1 (ZMod 2) (fun _ => .senderLeaky))
      (batchOTFunctionality 1 (ZMod 2)) S) ∧
    (¬ ∃ S, PerfectSemiHonestPrivate (senderBatchOTCombiner Bool false true 1 (ZMod 2))
      (otBehaviorWorld 1 (ZMod 2) (fun b => if b then .bothLeaky else .senderLeaky))
      (batchOTFunctionality 1 (ZMod 2)) S) := by
  have h1 :
      ¬ AtMostOneFaulty (Fin.cases .receiverLeaky (Fin.cases .bothLeaky (fun _ => .ideal))) := by
    intro h
    have h01 := h 0 1 (by decide)
    change OTLeakage.receiverLeaky = .ideal ∨ OTLeakage.bothLeaky = .ideal at h01
    revert h01
    decide
  have h2 : ¬ AtMostOneFaulty (fun _ : Fin 3 => .senderLeaky) := by
    intro h
    have h01 := h 0 1 (by decide)
    simp at h01
  exact ⟨h1, h2, by decide, by decide,
    senderBatchOTCombiner_leaks_to_corrupt_receiver (fun _ => .senderLeaky) rfl rfl,
    senderBatchOTCombiner_leaks_to_corrupt_receiver
      (fun b => if b then .bothLeaky else .senderLeaky) rfl rfl⟩

end CslibFrontierTests.Crypto.MPCOTCombiner
