/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.PromiseProbabilisticPolynomial
public import CslibFrontier.Computability.Complexity.Classes.Padding.PromiseBPTIME
public import CslibFrontier.Computability.Complexity.Classes.Time.BoundedCount
public import CslibFrontier.Computability.Complexity.Classes.Time.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List -- shake: keep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary -- shake: keep

/-! Concrete checks for the bounded accepting-count primitive, the `PromiseBPTIME` translational
padding lemma, the coarse and integer-degree `PromiseBPTIME` hierarchy by delayed diagonalization,
and the `PromiseBPP` polynomial-union characterization:
* exponential-time counting (`exists_computableInO_acceptCount`) and strict-minority testing
  (`exists_computableInO_minority_acceptCount`) on concrete polynomial-time predicates;
* translational padding (`PromiseBPTIME_comp_subset_of_subset`,
  `PromiseBPTIME_pow_mul_subset_of_subset`);
* concrete polynomial-degree separations in `PromiseBPTIME` (including adjacent degrees `1 < 2`,
  `2 < 3`, and `PromiseBPTIME (n ^ 3) ⊊ PromiseBPP`);
* the exponential-gap language hierarchy `BPTIME[n + 2] ⊊ BPTIME[2 ^ (n + 2)]`. -/

public section

namespace CslibFrontierTests.PromiseBPTIMEHierarchy

open Cslib.Complexity Turing.MultiTapeTM

/-- Concrete bounded accepting count and strict-minority test on the constant-`true` predicate
with unary length `x.length`. -/
example :
    ∃ K, ComputableInOWithOutput
      (fun x : List Bool => acceptCount (fun _ : List Bool × List Bool => true) x x.length)
      encBits encNat
      (fun x => 2 ^ (K * (x.length + x.length)))
      (fun x => 2 ^ (K * (x.length + x.length))) :=
  exists_computableInO_acceptCount
    (hf := ComputableInOWithOutput.const (encIn := encProd encBits encBits) (encMid := encBool)
      true)
    (hTf := PolyBounded.self) (hSf := PolyBounded.self)
    (hℓ := by fun_prop)

/-- Concrete strict-minority accepting-count test on the constant-`false` predicate. -/
example :
    ∃ K, ComputableInOWithOutput
      (fun x : List Bool =>
        decide (2 * acceptCount (fun _ : List Bool × List Bool => false) x x.length < 2 ^ x.length))
      encBits encBool
      (fun x => 2 ^ (K * (x.length + x.length)))
      (fun x => 2 ^ (K * (x.length + x.length))) :=
  exists_computableInO_minority_acceptCount
    (hf := ComputableInOWithOutput.const (encIn := encProd encBits encBits) (encMid := encBool)
      false)
    (hTf := PolyBounded.self) (hSf := PolyBounded.self)
    (hℓ := by fun_prop)

/-- Concrete coarse separation at `d = 0`, `e = 14`:
`PromiseBPTIME 1 ⊊ PromiseBPTIME ((n + 1) ^ 14)`. -/
example :
    PromiseBPTIME encBits (fun n => (n + 1) ^ 0) ⊂
      PromiseBPTIME encBits fun n => (n + 1) ^ 14 :=
  PromiseBPTIME_succ_pow_ssubset_PromiseBPTIME_succ_pow_of_le (by omega)

/-- Concrete coarse separation at `d = 1`, `e = 20`: `PromiseBPTIME n ⊊ PromiseBPTIME n^20`. -/
example :
    PromiseBPTIME encBits (fun n => n ^ 1) ⊂ PromiseBPTIME encBits fun n => n ^ 20 := by
  simpa only [PromiseBPTIME_succ_pow_eq] using
    PromiseBPTIME_succ_pow_ssubset_PromiseBPTIME_succ_pow_of_le (d := 1) (e := 20) (by omega)

/-- The explicit diagonal `promiseLazyDiagonal 1` witnesses the separation between degree `1` and
degree `20`, even when restricted to inputs of length at least `10`. -/
example :
    promiseLazyDiagonal 1 ∈ PromiseBPTIME encBits (fun n => (n + 1) ^ 20) ∧
      (promiseLazyDiagonal 1).restrict {y | 10 ≤ y.length} ∉
        PromiseBPTIME encBits fun n => (n + 1) ^ 1 :=
  ⟨promiseLazyDiagonal_mem_PromiseBPTIME 1,
    promiseLazyDiagonal_restrict_notMem_PromiseBPTIME 1 10⟩

/-- Concrete exponential-gap language hierarchy `BPTIME[n + 2] ⊊ BPTIME[2 ^ (n + 2)]`. -/
example :
    BPTIME encBits (fun n => n + 1 + 1) ⊂ BPTIME encBits fun n => 2 ^ (n + 1 + 1) :=
  BPTIME_ssubset_BPTIME_two_pow timeConstructible_succ.succ fun n => by omega

/-- Adjacent integer-degree separation: `PromiseBPTIME n ⊊ PromiseBPTIME n ^ 2`. -/
example :
    PromiseBPTIME encBits (fun n => n ^ 1) ⊂ PromiseBPTIME encBits fun n => n ^ 2 :=
  PromiseBPTIME_pow_ssubset_PromiseBPTIME_pow (by omega) (by omega)

/-- Adjacent integer-degree separation: `PromiseBPTIME n ^ 2 ⊊ PromiseBPTIME n ^ 3`. -/
example :
    PromiseBPTIME encBits (fun n => n ^ 2) ⊂ PromiseBPTIME encBits fun n => n ^ 3 :=
  PromiseBPTIME_pow_ssubset_PromiseBPTIME_pow (by omega) (by omega)

/-- Fixed polynomial degree strictly below `PromiseBPP`: `PromiseBPTIME n ^ 3 ⊊ PromiseBPP`. -/
example : PromiseBPTIME encBits (fun n => n ^ 3) ⊂ PromiseBPP encBits :=
  PromiseBPTIME_pow_ssubset_PromiseBPP (by omega)

/-- Translational padding for `PromiseBPTIME` along `2 * n + 1` and degree-preserving padding. -/
example (h : PromiseBPTIME encBits (fun n => (n + 1) ^ 2) ⊆
      PromiseBPTIME encBits fun n => (n + 1) ^ 1) :
    PromiseBPTIME encBits ((fun n => (n + 1) ^ 2) ∘ fun n => 2 * n + 1) ⊆
      PromiseBPTIME encBits ((fun n => (n + 1) ^ 1) ∘ fun n => 2 * n + 1) ∧
    PromiseBPTIME encBits (fun n => (n + 1) ^ (2 * 3)) ⊆
      PromiseBPTIME encBits fun n => (n + 1) ^ (1 * 3) :=
  ⟨PromiseBPTIME_comp_subset_of_subset (fun _ _ hmn => Nat.pow_le_pow_left (by omega) 2)
      (fun n => by nlinarith) (fun n => by simp) (by fun_prop) (fun n => by omega) h,
    PromiseBPTIME_pow_mul_subset_of_subset le_rfl (by omega) (by omega) h⟩

/-- `PromiseBPP` is the union of `PromiseBPTIME (n ^ k)` over all degrees `k`. -/
example (Q : PromiseProblem (List Bool)) :
    Q ∈ PromiseBPP encBits ↔ ∃ k, Q ∈ PromiseBPTIME encBits (· ^ k) :=
  mem_PromiseBPP_iff_exists_mem_PromiseBPTIME

end CslibFrontierTests.PromiseBPTIMEHierarchy
