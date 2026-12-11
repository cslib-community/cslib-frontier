/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ACC0Thr.Basic
public import CslibFrontier.Computability.Circuit.Boolean.ACC0Thr.SAT
public import CslibFrontier.Computability.Circuit.Boolean.ACC0Thr.VerifyQuery
public import CslibFrontier.Computability.Circuit.Boolean.ACC0Thr.WilliamsENPLowerBound
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Exponential

/-!
# Unconditional `NEXP`, `NE`, `NTIME(2^{n^{1/t}})`, and `E^NP` Lower Bounds Against `ACC⁰ ∘ THR`

This module wires the unconditional native `MultiTapeTM` `ACC⁰[m] ∘ THR`-SAT algorithm
(`exists_accThrSAT_decider` in `CslibFrontier.Computability.Circuit.Boolean.ACC0Thr.SAT`, backed
by the Schönhage rectangular matrix multiplication engine in
`CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RectMatMul`) into the
exact-SAT-to-lower-bound transfers of `ACC0Thr.VerifyQuery` and `ACC0Thr.WilliamsENPLowerBound`,
establishing Williams's unconditional circuit lower bounds against single-bottom-layer real-weight
linear threshold circuits ([Williams2014Thr]):

* `exists_mem_NEXP_notMem_ACC0Thr`: `∃ L ∈ NEXP, L ∉ ACC0Thr`.
* `exists_mem_NE_notMem_ACC0Thr`: `∃ L ∈ NE, L ∉ ACC0Thr`.
* `exists_mem_NTIME_two_pow_nthRoot_notMem_ACC0Thr`:
  `∃ L ∈ NTIME(2 ^ n^(1/t)), L ∉ ACC0Thr` for all `t ≥ 1`.
* `exists_mem_ENP_notMem_QuasiACC0Thr`: `∃ L ∈ E^NP, L ∉ QuasiACC0Thr`.

## Main results

* `Cslib.Circuits.Boolean.exists_mem_NEXP_notMem_ACC0Thr`
* `Cslib.Circuits.Boolean.exists_mem_NE_notMem_ACC0Thr`
* `Cslib.Circuits.Boolean.exists_mem_NTIME_two_pow_nthRoot_notMem_ACC0Thr`
* `Cslib.Circuits.Boolean.exists_mem_ENP_notMem_QuasiACC0Thr`

## References

* [R. R. Williams, *New Algorithms and Lower Bounds for Circuits With Linear Threshold Gates*]
  [Williams2014Thr]
-/

public section

namespace Cslib.Circuits.Boolean

open Turing.MultiTapeTM Cslib.Complexity

/-- **Williams (STOC 2014; ToC 2018)**: unconditionally, `NEXP ⊄ ACC⁰ ∘ THR` with arbitrary
real-weight bottom linear threshold gates ([Williams2014Thr]). -/
theorem exists_mem_NEXP_notMem_ACC0Thr :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ ACC0Thr :=
  exists_mem_NEXP_notMem_ACC0Thr_of_accThrSAT exists_accThrSAT_decider

/-- **Williams (STOC 2014; ToC 2018)**: unconditionally, `NTIME(2 ^ n^(1/t)) ⊄ ACC⁰ ∘ THR` for
every `t ≥ 1` ([Williams2014Thr]). -/
theorem exists_mem_NTIME_two_pow_nthRoot_notMem_ACC0Thr {t : ℕ} (ht : 1 ≤ t) :
    ∃ L : Language Bool,
      (L : Set (List Bool)) ∈ NTIME encBits (fun n => 2 ^ Nat.nthRoot t n) ∧ L ∉ ACC0Thr :=
  exists_mem_NTIME_two_pow_nthRoot_notMem_ACC0Thr_of_accThrSAT ht exists_accThrSAT_decider

/-- **Williams (STOC 2014; ToC 2018)**: unconditionally, `NE ⊄ ACC⁰ ∘ THR` ([Williams2014Thr]). -/
theorem exists_mem_NE_notMem_ACC0Thr :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ NE encBits ∧ L ∉ ACC0Thr :=
  exists_mem_NE_notMem_ACC0Thr_of_accThrSAT exists_accThrSAT_decider

/-- **Williams (STOC 2014; ToC 2018)**: unconditionally, `E^NP ⊄ QuasiACC⁰ ∘ THR`
([Williams2014Thr]). -/
theorem exists_mem_ENP_notMem_QuasiACC0Thr :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ ENP encBits ∧ L ∉ QuasiACC0Thr :=
  exists_mem_ENP_notMem_QuasiACC0Thr_of_accThrSAT exists_accThrSAT_decider

end Cslib.Circuits.Boolean
