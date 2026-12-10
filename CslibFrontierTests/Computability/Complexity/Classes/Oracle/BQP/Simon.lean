/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.Simon
import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.SimonCircuit
import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.SimonStep

/-!
# Relativized BQP Simon Algorithm Concrete Witnesses

Consolidated concrete witnesses for Simon's language, period-zero/identity oracles, and Simon
step circuits.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.OracleBQPSimon

open Cslib.Complexity Turing.MultiTapeTM

-- The empty oracle induces the constant-zero Simon function (`s = 1`, non-injective) at `n = 1`,
-- so `[true] ∈ simonLanguage ∅`, while `[] ∉ simonLanguage ∅`.
example : [true] ∈ simonLanguage ∅ ∧ ([] : List Bool) ∉ simonLanguage ∅ := by
  refine ⟨⟨fun b hb => by simpa using hb, by decide, ?_⟩, fun h => by simp [simonLanguage] at h⟩
  intro hinj
  have h := hinj (a₁ := fun _ => false) (a₂ := fun _ => true) (by
    funext j
    simp [oracleSimonFun])
  exact Bool.false_ne_true (congrFun h ⟨0, by decide⟩)

end CslibFrontierTests.OracleBQPSimon

namespace CslibFrontierTests.OracleBQPSimonCircuit

open Cslib Cslib.Complexity Cslib.QueryComplexity Turing.MultiTapeTM

/-- Injective Simon promise oracle encoding the identity function on every slice `n`. -/
def idSimonOracle : Set (List Bool) :=
  {w | ∃ (n : ℕ) (a : Fin n → Bool) (j : Fin n), a j = true ∧ w = simonQueryWord a j}

open Classical in
private theorem oracleSimonFun_id (n : ℕ) : oracleSimonFun idSimonOracle n = id := by
  funext a j
  simp only [oracleSimonFun, id_eq]
  have hmem : simonQueryWord a j ∈ idSimonOracle ↔ a j = true := by
    refine ⟨?_, fun h => ⟨n, a, j, h, rfl⟩⟩
    rintro ⟨n', a', j', ha', heq⟩
    have hlen : 2 * n = 2 * n' := by simpa using congrArg List.length heq
    obtain rfl : n = n' := by omega
    obtain ⟨rfl, rfl⟩ := simonQueryWord_inj.mp heq
    exact ha'
  cases ha : a j
  · exact decide_eq_false (by rw [hmem, ha]; exact Bool.false_ne_true)
  · exact decide_eq_true (hmem.mpr ha)

/-- 2-to-1 Simon promise oracle dropping coordinate `0` on every slice `n ≥ 1`. -/
def periodZeroOracle : Set (List Bool) :=
  {w | ∃ (n : ℕ) (a : Fin n → Bool) (j : Fin n), j.val ≠ 0 ∧ a j = true ∧ w = simonQueryWord a j}

open Classical in
private theorem oracleSimonFun_periodZero (n : ℕ) (a : Fin n → Bool) (j : Fin n) :
    oracleSimonFun periodZeroOracle n a j = (decide (j.val ≠ 0) && a j) := by
  simp only [oracleSimonFun]
  have hmem : simonQueryWord a j ∈ periodZeroOracle ↔ j.val ≠ 0 ∧ a j = true := by
    refine ⟨?_, fun ⟨hj, ha⟩ => ⟨n, a, j, hj, ha, rfl⟩⟩
    rintro ⟨n', a', j', hj', ha', heq⟩
    have hlen : 2 * n = 2 * n' := by simpa using congrArg List.length heq
    obtain rfl : n = n' := by omega
    obtain ⟨rfl, rfl⟩ := simonQueryWord_inj.mp heq
    exact ⟨hj', ha'⟩
  by_cases hj : j.val = 0
  · simp only [hj, ne_eq, not_true_eq_false, decide_false, Bool.false_and]
    exact decide_eq_false (fun h => (hmem.mp h).1 hj)
  · cases ha : a j
    · simp only [hj, ne_eq, not_false_eq_true, decide_true, Bool.true_and]
      exact decide_eq_false (fun h => Bool.false_ne_true (ha.symm.trans (hmem.mp h).2))
    · simp only [hj, ne_eq, not_false_eq_true, decide_true, Bool.true_and]
      exact decide_eq_true (hmem.mpr ⟨hj, ha⟩)

private theorem isSimonOracle_periodZero : IsSimonOracle periodZeroOracle := by
  intro n hn
  let s : Fin n → Bool := fun i => decide (i.val = 0)
  refine ⟨s, fun a b => ⟨fun hab => ?_, ?_⟩⟩
  · have hnz : ∀ j : Fin n, j.val ≠ 0 → a j = b j := fun j hj => by
      have h := congrFun hab j
      simpa only [oracleSimonFun_periodZero, hj, ne_eq, not_false_eq_true, decide_true,
        Bool.true_and] using h
    by_cases h0 : b ⟨0, hn⟩ = a ⟨0, hn⟩
    · left
      funext j
      by_cases hj : j.val = 0
      · exact (congrArg b (Fin.ext hj)).trans (h0.trans (congrArg a (Fin.ext hj.symm)))
      · exact (hnz j hj).symm
    · right
      funext j
      by_cases hj : j.val = 0
      · have hj0 : j = ⟨0, hn⟩ := Fin.ext hj
        have hne : b j ≠ a j := hj0 ▸ h0
        simp only [Pi.add_apply, Bool.add_eq_xor, s, hj, decide_true]
        cases ha : a j <;> cases hb : b j <;> simp_all
      · simp only [Pi.add_apply, Bool.add_eq_xor, s, hj, decide_false, Bool.xor_false]
        exact (hnz j hj).symm
  · rintro (rfl | rfl)
    · rfl
    · funext j
      simp only [oracleSimonFun_periodZero]
      by_cases hj : j.val = 0
      · simp [hj]
      · simp [hj, s, Bool.add_eq_xor]

example : simonLanguage idSimonOracle ∈ BQPWithOracle idSimonOracle encBits :=
  simonLanguage_mem_BQPWithOracle fun n _ =>
    ⟨0, (simonPromise_zero_iff _).mpr (by rw [oracleSimonFun_id]; exact Function.injective_id)⟩

example : [true] ∉ simonLanguage idSimonOracle := by
  rintro ⟨_, _, hnotinj⟩
  exact hnotinj (by rw [oracleSimonFun_id]; exact Function.injective_id)

example : simonLanguage periodZeroOracle ∈ BQPWithOracle periodZeroOracle encBits :=
  simonLanguage_mem_BQPWithOracle isSimonOracle_periodZero

example : [true, true] ∈ simonLanguage periodZeroOracle := by
  refine ⟨fun b hb => by simpa using hb, by decide, fun hinj => ?_⟩
  have h := hinj (a₁ := fun _ : Fin 2 => false) (a₂ := ![true, false]) (by
    funext j
    simp only [oracleSimonFun_periodZero]
    fin_cases j <;> rfl)
  exact Bool.false_ne_true (congrFun h 0)

example : [] ∉ simonLanguage periodZeroOracle := by
  rintro ⟨_, hlen, _⟩
  simp at hlen

end CslibFrontierTests.OracleBQPSimonCircuit

namespace CslibFrontierTests.OracleBQPSimonStep

open Cslib.Quantum Cslib.Complexity

-- `simonQueryWord` appends the one-hot encoding of `j` to `a`.
example : simonQueryWord ![true, false] ⟨1, by omega⟩ = [true, false, false, true] := by
  decide

-- `oracleSimonFun` and `simonLanguage` distinguish constant (period `1`) and injective (`n = 1`)
-- slices at word length `2`.
example : [true] ∈ simonLanguage (∅ : Set (List Bool)) := by
  refine ⟨fun b hb => by simpa using hb, le_rfl, ?_⟩
  intro hinj
  have h : (![false] : Fin 1 → Bool) = ![true] := hinj (by funext j; rfl)
  exact Bool.false_ne_true (congrFun h 0)

example : [true] ∉ simonLanguage {simonQueryWord (![true] : Fin 1 → Bool) 0} := by
  rintro ⟨_, _, hnotinj⟩
  dsimp only [List.length_cons, List.length_nil] at hnotinj
  apply hnotinj
  intro a b hab
  have hval (x : Fin 1 → Bool) :
      oracleSimonFun {simonQueryWord (![true] : Fin 1 → Bool) 0} 1 x 0 =
        decide (x = ![true]) := by
    simp only [oracleSimonFun, Set.mem_singleton_iff, simonQueryWord_inj, and_true]
  have hdec := congrFun hab 0
  rw [hval a, hval b] at hdec
  by_cases ha' : a = ![true] <;> by_cases hb' : b = ![true]
  · rw [ha', hb']
  · simp [ha', hb'] at hdec
  · simp [ha', hb'] at hdec
  · funext i
    rw [Fin.eq_zero i]
    have hfalse (x : Fin 1 → Bool) (hx : x ≠ ![true]) : x 0 = false := by
      cases h : x 0
      · rfl
      · exact False.elim (hx (funext fun k => by rw [Fin.eq_zero k, h]; rfl))
    rw [hfalse a ha', hfalse b hb']

-- `eval_simonStepCodes_ket` writes the oracle reply bit into `ysBase + (r * ℓ + j)`.
example :
    let B : Set (List Bool) := {simonQueryWord (![true] : Fin 1 → Bool) 0}
    let Y : Fin 10 → Bool := fun i => decide (i.val = 4)
    Circuit.eval
      (OracleCircuit.toCircuit 10 (languageOracleTable B 3 1) (simonStepCodes 1 4 7 0 0))
      (ket Y) =
      ket (Function.update Y ⟨7, by omega⟩ true) := by
  intro B Y
  have h := eval_simonStepCodes_ket B (W := 10) (ℓ := 1) (xsBase := 4) (ysBase := 7)
    (r := 0) (j := 0) (by omega) (by omega) (by omega) (by omega) (by omega)
    (Y := Y)
    (fun p hp => by
      dsimp only [Y]
      rw [readBit_of_lt _ (by omega)]
      simp only [decide_eq_false_iff_not]
      omega)
    (by
      dsimp only [Y]
      rw [readBit_of_lt _ (by omega)]
      decide)
  have horacle : oracleSimonFun B 1
      (fun i : Fin 1 => readBit Y (4 + (0 * 1 + i.val))) ⟨0, by omega⟩ = true := by
    simp only [oracleSimonFun, B, Set.mem_singleton_iff, simonQueryWord_inj]
    rw [decide_eq_true_iff]
    refine ⟨?_, rfl⟩
    funext i
    rw [Fin.eq_zero i]
    dsimp only [Y]
    rw [readBit_of_lt _ (by omega)]
    rfl
  rw [← horacle]
  exact h

end CslibFrontierTests.OracleBQPSimonStep
