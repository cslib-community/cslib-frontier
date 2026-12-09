/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Complexity.Classes.TimeSpace.StevesClassSeparation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words

/-!
# Tests and axiom audits for `StevesClassSeparation`

Ordinary-`import` client tests exercising:
1. Concrete non-vacuity witnesses for `SCk_one_eq_L`, `LogSpaceReducible.mem_SCk`,
   `LogSpaceReducible.mem_SC`, and `mem_SCk_of_manyOne_TISP`, using the nontrivial parity language
   `oddParityLang` and its complement `evenParityLang` related by a concrete logspace reduction
   (`fun w => w ++ [true]`).
2. Strict separation `SCk_zero_ssubset_SCk_one` and sharpness witness
   `not_closed_SCk_zero_under_logSpaceReducible`.
3. Concrete witness flow through `SC_subset_iUnion_SigmaKTIME_id` and `SC_subset_ATIME_id`.
4. Concrete non-vacuity and sharpness witnesses for `littleO_log2_iff_forall_two_pow` and
   `not_DTIME_subset_DSPACE_of_littleO_log2`: `S(T) = Nat.log2 (Nat.log2 T)` satisfies the
   `o(log₂ T)` hypothesis and triggers the impossibility theorem, while `(Nat.log2 T + 1) ^ 2`
   does not.
5. Concrete numerical and asymptotic witnesses for `blackBoxReversibleSpace_lower_bound` and
   `blackBoxReversibleSpace_polylog_lower_bound`.
6. Standard-3 axiom audits (`[propext, Classical.choice, Quot.sound]`) on every headline theorem.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.TimeSpace.StevesClassSeparation

open Filter Cslib.Complexity Cslib.Pebbling Turing.MultiTapeTM

/-- Concrete nontrivial language of bit strings with odd Hamming weight. -/
private def oddParityLang : Set (List Bool) :=
  {w | w.foldl xor false = true}

/-- Concrete nontrivial language of bit strings with even Hamming weight. -/
private def evenParityLang : Set (List Bool) :=
  {w | w.foldl xor false = false}

private theorem oddParityLang_mem_L : oddParityLang ∈ L encBits :=
  ⟨fun w => w.foldl xor false, ComputableInLogSpace.bitsFoldl xor false, fun _ => Iff.rfl⟩

/-- Concrete nontrivial logspace reduction from `evenParityLang` to `oddParityLang`: append a single
`true` bit. -/
private theorem evenParityLang_logSpaceReducible_oddParityLang :
    LogSpaceReducible encBits encBits evenParityLang oddParityLang := by
  refine ⟨fun w => w ++ [true], ?_, fun w => ?_⟩
  · have hconst : ComputableInLogSpace (fun _ : List Bool => [true]) encBits encBits :=
      ComputableInLogSpace.const [true]
    exact ComputableInLogSpace.append ComputableInLogSpace.id hconst fun _ => rfl
  · simp only [evenParityLang, oddParityLang, Set.mem_ofPred_eq, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    cases w.foldl xor false <;> decide

-- Non-triviality on both sides of `oddParityLang` and `evenParityLang`.
example : [true] ∈ oddParityLang ∧ [true, true] ∉ oddParityLang ∧
    [] ∈ evenParityLang ∧ [true] ∉ evenParityLang := by
  simp [oddParityLang, evenParityLang]

-- Exercise `SCk_one_eq_L`, `LogSpaceReducible.mem_SCk`, `LogSpaceReducible.mem_SC`,
-- and `SC_subset_iUnion_SigmaKTIME_id` / `SC_subset_ATIME_id` on concrete witnesses.
example :
    oddParityLang ∈ SCk 1 encBits ∧
    evenParityLang ∈ SCk 1 encBits ∧
    evenParityLang ∈ SCk 2 encBits ∧
    evenParityLang ∈ SC encBits ∧
    evenParityLang ∈ ⋃ d : ℕ, SigmaKTIME d encBits id ∧
    evenParityLang ∈ ATIME encBits id := by
  have hOdd1 : oddParityLang ∈ SCk 1 encBits := (SCk_one_eq_L encBits).symm ▸ oddParityLang_mem_L
  have hEven1 : evenParityLang ∈ SCk 1 encBits :=
    evenParityLang_logSpaceReducible_oddParityLang.mem_SCk le_rfl hOdd1
  have hEven2 : evenParityLang ∈ SCk 2 encBits :=
    evenParityLang_logSpaceReducible_oddParityLang.mem_SCk (by decide : 1 ≤ 2)
      (SCk_mono (by decide : 1 ≤ 2) hOdd1)
  have hEvenSC : evenParityLang ∈ SC encBits :=
    evenParityLang_logSpaceReducible_oddParityLang.mem_SC (SCk_subset_SC 1 hOdd1)
  exact ⟨hOdd1, hEven1, hEven2, hEvenSC, SC_subset_iUnion_SigmaKTIME_id hEvenSC,
    SC_subset_ATIME_id hEvenSC⟩

-- Exercise `SCk_one_eq_L` in the reverse direction (`SC¹ ⊆ L`).
example : evenParityLang ∈ L encBits :=
  (SCk_one_eq_L encBits) ▸
    evenParityLang_logSpaceReducible_oddParityLang.mem_SCk le_rfl
      ((SCk_one_eq_L encBits).symm ▸ oddParityLang_mem_L)

-- Exercise `SCk_zero_ssubset_SCk_one` and `not_closed_SCk_zero_under_logSpaceReducible`.
example :
    ∃ A : Set (List Bool), A ∈ L encBits ∧ LogSpaceReducible encBits encBool A {true} ∧
      ({true} : Set Bool) ∈ SCk 0 encBool ∧ A ∉ SCk 0 encBits :=
  not_closed_SCk_zero_under_logSpaceReducible

-- Exercise `SC_ssubset_P_or_SC_ssubset_PolyL` and the `SC = P` collapse equivalences.
example : SC encBits ⊂ P encBits ∨ SC encBits ⊂ PolyL encBits :=
  SC_ssubset_P_or_SC_ssubset_PolyL

example (hCV : circuitValueBits ∈ SC encBits) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ {α : Type} (enc : α ↪ List Bool), P enc = SCk k₀ enc :=
  SC_eq_P_iff_exists_P_eq_SCk.mp (SC_eq_P_iff_circuitValueBits_mem.mpr hCV)

-- Exercise the `o(log₂ T)` impossibility theorem on a genuine concrete monotone witness
-- `S(T) = Nat.log2 (Nat.log2 T)`, and confirm `S(T) = (Nat.log2 T + 1) ^ 2` stays outside it.
example :
    (∀ c : ℕ, 1 ≤ c → ∀ C : ℕ, ∀ᶠ s in atTop,
      C * Nat.log2 (Nat.log2 (2 ^ (c * s))) + C ≤ s) ∧
    (¬ ∀ t : ℕ → ℕ, (∀ n, n ≤ t n) →
      DTIME encBits t ⊆ DSPACE encBits (fun n => Nat.log2 (Nat.log2 (t n)))) ∧
    (¬ ∀ C : ℕ, ∀ᶠ T in atTop, C * (Nat.log2 T + 1) ^ 2 + C ≤ Nat.log2 T) := by
  have hmono : Monotone (fun T : ℕ => Nat.log2 (Nat.log2 T)) := by
    intro a b hab
    dsimp only
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two, Nat.log2_eq_log_two, Nat.log2_eq_log_two]
    exact Nat.log_mono_right (Nat.log_mono_right hab)
  exact ⟨(littleO_log2_iff_forall_two_pow hmono).mp littleO_log2_log2_log2,
    not_DTIME_subset_DSPACE_of_littleO_log2 littleO_log2_log2_log2,
    not_littleO_log2_succ_pow (by decide : 1 ≤ 2)⟩

-- Concrete numerical witness for `blackBoxReversibleSpace_lower_bound`:
-- `S = 4, β = 16, T = 1024`, path vertex `63`, persistent price `7`, bound `32 ≤ 88`.
example :
    persistentReversiblePebblingPrice pathDigraph ((1024 + 16 - 1) / 16 - 1) = 7 ∧
    4 * Nat.log2 (1024 / 4) ≤ 2 * (16 + 4 * 7) := by
  have hp : persistentReversiblePebblingPrice pathDigraph ((1024 + 16 - 1) / 16 - 1) = 7 := by
    rw [persistentReversiblePebblingPrice_pathDigraph]
    decide
  refine ⟨hp, blackBoxReversibleSpace_lower_bound (by decide) (by decide) (by decide) (by decide)
    hp.le⟩

-- Concrete asymptotic instantiation of `blackBoxReversibleSpace_polylog_lower_bound`.
example :
    ∀ᶠ n in atTop, ∀ β p : ℕ, 1 ≤ β → β ≤ (n + 1) ^ 2 →
      persistentReversiblePebblingPrice pathDigraph (((n + 1) ^ 2 + β - 1) / β - 1) ≤ p →
      2 * (Nat.log2 n + 1) ^ 2 ≤ 12 * (β + (Nat.log2 n + 1) * p) := by
  simpa only [pow_one] using
    blackBoxReversibleSpace_polylog_lower_bound (c := 2) (k := 1) (by decide)

/-! ### Standard-3 axiom audits -/

/--
info: 'Cslib.Complexity.SCk_one_eq_L' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SCk_one_eq_L

/--
info: 'Cslib.Complexity.mem_SCk_of_manyOne_TISP' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mem_SCk_of_manyOne_TISP

/--
info: 'Cslib.Complexity.LogSpaceReducible.mem_SCk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LogSpaceReducible.mem_SCk

/--
info: 'Cslib.Complexity.LogSpaceReducible.mem_SC' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LogSpaceReducible.mem_SC

/--
info: 'Cslib.Complexity.SCk_zero_ssubset_SCk_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SCk_zero_ssubset_SCk_one

/--
info: 'Cslib.Complexity.not_closed_SCk_zero_under_logSpaceReducible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms not_closed_SCk_zero_under_logSpaceReducible

/--
info: 'Cslib.Complexity.exists_SC_eq_SCk_of_logSpaceComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_SC_eq_SCk_of_logSpaceComplete

/--
info: 'Cslib.Complexity.SC_eq_P_iff_circuitValueBits_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SC_eq_P_iff_circuitValueBits_mem

/--
info: 'Cslib.Complexity.SC_eq_P_iff_exists_P_eq_SCk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SC_eq_P_iff_exists_P_eq_SCk

/--
info: 'Cslib.Complexity.SC_ssubset_P_or_SC_ssubset_PolyL' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SC_ssubset_P_or_SC_ssubset_PolyL

/--
info: 'Cslib.Complexity.SCk_subset_iUnion_SigmaKTIME_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SCk_subset_iUnion_SigmaKTIME_id

/--
info: 'Cslib.Complexity.SC_subset_iUnion_SigmaKTIME_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SC_subset_iUnion_SigmaKTIME_id

/--
info: 'Cslib.Complexity.SC_subset_ATIME_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SC_subset_ATIME_id

/--
info: 'Cslib.Complexity.littleO_log2_iff_forall_two_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms littleO_log2_iff_forall_two_pow

/--
info: 'Cslib.Complexity.not_DTIME_subset_DSPACE_of_littleO_log2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms not_DTIME_subset_DSPACE_of_littleO_log2

/--
info: 'Cslib.Complexity.littleO_log2_log2_log2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms littleO_log2_log2_log2

/--
info: 'Cslib.Complexity.not_littleO_log2_succ_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms not_littleO_log2_succ_pow

/--
info: 'Cslib.Complexity.blackBoxReversibleSpace_lower_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms blackBoxReversibleSpace_lower_bound

/--
info: 'Cslib.Complexity.blackBoxReversibleSpace_polylog_lower_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms blackBoxReversibleSpace_polylog_lower_bound

end CslibFrontierTests.TimeSpace.StevesClassSeparation
