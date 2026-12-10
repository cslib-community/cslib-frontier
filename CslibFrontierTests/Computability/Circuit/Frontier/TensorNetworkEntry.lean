/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ScheduledRecursion
import CslibFrontier.Computability.Complexity.Classes.CountingSimulation.EntryAnalysis
import CslibFrontier.Computability.Complexity.Classes.CountingSimulation.TruncatedEntry

/-!
# Tests for the parameter schedule and entry-procedure algorithms

Concrete schedule values and active/leaf boundaries, guard acceptance/rejection boundaries, and
non-vacuity of `ActiveBounds`, `EntryAdmissible`, `TruncEntryAdmissible`, and their concrete
algorithm bounds.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Frontier.TensorNetworkEntry

open Cslib Cslib.Circuits.Frontier Cslib.Circuits.Frontier.TensorNetwork
  Cslib.Circuits.Frontier.EntryContraction Cslib.Complexity.CountingSimulation
open Turing.MultiTapeTM (encList encNat)

/-! ### Schedule boundaries and `ActiveBounds` non-vacuity -/

open ContractionSchedule in
private theorem log_two_1024 : Nat.log 2 1024 = 10 := by
  rw [show (1024 : ℕ) = 2 ^ 10 by norm_num, Nat.log_pow one_lt_two]

open ContractionSchedule in
private theorem sqrt_10 : Nat.sqrt 10 = 3 :=
  (Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩).symm

open ContractionSchedule in
example : leafSize 1024 = 341 ∧ degreeBound 1024 = 2 ^ 11 ∧
    precisionBound 3 1024 0 = 33792 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [leafSize, log_two_1024, sqrt_10]
  · rw [degreeBound, log_two_1024]
  · rw [precisionBound, log_two_1024]

open ContractionSchedule in
example : Active 1 1024 0 1000 5 ∧ Active 1 1024 0 1000 11264 ∧ ¬ Active 1 1024 1 62 5 := by
  have hleaf : leafSize 1024 = 341 := by rw [leafSize, log_two_1024, sqrt_10]
  refine ⟨Active.root (by norm_num) (by rw [hleaf]; norm_num) (by norm_num),
    Active.root_logPrecision (by norm_num) (by rw [hleaf]; norm_num) (by rw [log_two_1024]),
    fun h => by have := h.leafSize_lt; rw [hleaf] at this; omega⟩

open ContractionSchedule in
example (C : ℕ) (hC : 1 ≤ C) : ∃ s M p, ActiveBounds C s 0 M p := by
  obtain ⟨s₀, h⟩ := exists_activeBounds C
  set s := max s₀ 16
  have hs : 16 ≤ s := le_max_right _ _
  have hlog : 4 ≤ Nat.log 2 s := Nat.le_log_of_pow_le one_lt_two (by simpa using hs)
  have hσ : 2 ≤ Nat.sqrt (Nat.log 2 s) := Nat.le_sqrt.2 (by omega)
  refine ⟨s, s, 0, (h s (le_max_left _ _)).2 0 s 0 (Active.root ?_ ?_ (Nat.zero_le _))⟩
  · exact Nat.le_mul_of_pos_left s hC
  · exact Nat.div_lt_self (by omega) (by omega)

/-! ### Entry-procedure guards and non-vacuity -/

private abbrev twoEdges : DescribedNetwork (List ℕ) :=
  ⟨2, [([0, 1], [1, 2, 3, 4]), ([0, 1], [1, 1, 1, 1])]⟩

private theorem ceilNineTenths_two : ceilNineTenths 2 = 2 :=
  le_antisymm (ceilNineTenths_le (by norm_num)) ((le_ceilNineTenths_iff (by norm_num)).2
    (by norm_num))

example : ceilNineTenths 1024 = 512 :=
  le_antisymm (ceilNineTenths_le (by norm_num)) ((le_ceilNineTenths_iff (by norm_num)).2
    (by norm_num))

example : DescribedNetwork.sumValue SumOps.galois tableEntry (3, [1, 1]) twoEdges = [2, 0] ∧
    EntryContraction.guard (3, FastContraction.modulus 2, 1, twoEdges) = true ∧
    EntryContraction.guard (3, [1, 1], 1, twoEdges) = false ∧
    EntryContraction.guard (3, FastContraction.modulus 2, 0, twoEdges) = false ∧
    normalizedPrecision 1024 11264 = 1024 ∧
    (DescribedNetwork.specNet 3 2 [1, 1] [0, 1] twoEdges).IsRowsFirstBipartite 1 := by
  decide

private theorem exists_entryAdmissible_twoEdges :
    ∃ C, 1 ≤ C ∧ EntryAdmissible tableEntryCertificate C 2 (1, twoEdges) := by
  obtain ⟨C₀, hC₀⟩ := exists_entryAdmissible_of_isPolynomial
    tableEntryCertificate_isPolynomial
  refine ⟨C₀ + 1, by omega, hC₀ (C₀ + 1) 2 1 twoEdges (by omega) (by decide) le_rfl (by simp) ?_⟩
  intro v hv
  rw [ceilNineTenths_two]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl <;> rfl

private noncomputable def tableAlgorithm :
    EntryContractionAlgorithm (encList encNat) tableEntry (EntryAdmissible tableEntryCertificate) :=
  entryContractionAlgorithm tableEntryCertificate

example : ∃ C K : ℕ, EntryAdmissible tableEntryCertificate C 2 (1, twoEdges) ∧
    tableAlgorithm.certificate.time (4, FastContraction.modulus 2, 1, twoEdges) ≤
        K * ((encInput (encList encNat) (4, FastContraction.modulus 2, 1, twoEdges)).length +
          1) ^ K * 2 ^ (K * 2 / Nat.sqrt (Nat.log 2 2)) ∧
      tableAlgorithm.certificate.space (4, FastContraction.modulus 2, 1, twoEdges) ≤
        K * ((encInput (encList encNat) (4, FastContraction.modulus 2, 1, twoEdges)).length +
          1) ^ K := by
  obtain ⟨C, -, hC⟩ := exists_entryAdmissible_twoEdges
  obtain ⟨K, hK⟩ := tableAlgorithm.bound_logPrecision C 1
  exact ⟨C, K, hC, hK 2 4 1 twoEdges le_rfl (by norm_num) (by decide) hC⟩

private noncomputable def tableTruncAlgorithm :
    TruncatedContractionAlgorithm (encList encNat) tableEntry
      (TruncEntryAdmissible tableEntryCertificate) :=
  truncEntryContractionAlgorithm tableEntryCertificate

example : ∃ K : ℕ,
    tableTruncAlgorithm.certificate.time (4, 8, 1, twoEdges) ≤
        K * ((encTrunc (encList encNat) (4, 8, 1, twoEdges)).length + 1) ^ K *
          2 ^ (K * 2 / Nat.sqrt (Nat.log 2 2)) ∧
      tableTruncAlgorithm.certificate.space (4, 8, 1, twoEdges) ≤
        K * ((encTrunc (encList encNat) (4, 8, 1, twoEdges)).length + 1) ^ K := by
  obtain ⟨C, hC1, hC⟩ := exists_entryAdmissible_twoEdges
  obtain ⟨K, hK⟩ := tableTruncAlgorithm.bound_polynomial C 1 3
  refine ⟨K, hK 2 4 8 1 twoEdges (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by norm_num) ⟨hC, ?_⟩⟩
  simp only [List.length_cons, List.length_nil]
  omega

end CslibFrontierTests.Computability.Circuit.Frontier.TensorNetworkEntry
