/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.PromiseProbabilisticTime
public import CslibFrontier.Computability.Complexity.Classes.Time.BoundedCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List -- shake: keep

/-! Concrete checks for the bounded accepting-count primitive and the coarse `PromiseBPTIME`
hierarchy by delayed diagonalization:
* exponential-time counting (`exists_computableInO_acceptCount`) and strict-minority testing
  (`exists_computableInO_minority_acceptCount`) on concrete polynomial-time predicates;
* concrete polynomial-degree separations in `PromiseBPTIME` and equivalence between `(n + 1) ^ k`
  and `n ^ k`;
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

end CslibFrontierTests.PromiseBPTIMEHierarchy
