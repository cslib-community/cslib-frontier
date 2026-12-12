/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.QueriesWith
public import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Adaptive decoding from linear memory

A static data structure stores one linear functional of an input vector in each cell. A query
program may choose its next cell from all preceding answers and perform arbitrary local
computation. If its answer is a fixed linear functional on every input, that functional lies in
the span of the cells read on each individual execution. Consequently, any one execution supplies
a fixed set of cells and linear coefficients that answer the query on every input, with no more
distinct cells than the original execution made probes.

This is [Ko2022, Lemma 3.3, p. 9, with its proof in Appendix A, pp. 16–17]. The source's fixed
query row is `target`, its preprocessing forms are `stored`, and its adaptive probes are the
requests of `program : OracleComp (fun _ : Cell => K) K`. We allow any vector space, without a
finite-dimensionality hypothesis, and count the probes on a specified input rather than assuming
a global query bound. Cells are read-only field elements and local computation is uncharged;
these are probe statements, not instruction-count bounds.

## Main results

* `Cslib.DataStructure.Linear.mem_span_queriesWith`: the forms read on every execution of an
  exact adaptive decoder span its target.
* `Cslib.DataStructure.Linear.exists_nonadaptive_linear_decoder`: any such execution gives a
  nonadaptive linear decoder with at most its number of probes.

## References

* [Y. K. Ko, *Efficient Linearization Implies the Multiphase Conjecture*][Ko2022],
  ECCC TR22-122, August 29, 2022, Lemma 3.3 and Appendix A.
-/

public section

namespace Cslib.DataStructure.Linear

open OracleComp

variable {K Cell : Type} {V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [DecidableEq Cell]

/-- **Adaptive linear-memory decoding** ([Ko2022, Lemma 3.3]). Every execution of an exact
decoder reads forms spanning the target. Correctness is required on all vectors; the decoder
itself need not be linear or nonadaptive. Repeated probes appear only once in the span. -/
theorem mem_span_queriesWith (stored : Cell → Module.Dual K V)
    (target : Module.Dual K V) (program : OracleComp (fun _ : Cell => K) K)
    (correct : ∀ x, interpret (m := Id) (fun i => stored i x) program = target x) (x₀ : V) :
    target ∈ Submodule.span K (Set.range fun i :
      (queriesWith (fun j => stored j x₀) program).toFinset => stored i) := by
  apply mem_span_of_iInf_ker_le_ker
  intro v hv
  have hzero : ∀ i ∈ queriesWith (fun j => stored j x₀) program, stored i v = 0 := by
    intro i hi
    exact LinearMap.mem_ker.mp (((Submodule.mem_iInf _).mp hv) ⟨i, List.mem_toFinset.mpr hi⟩)
  have hrun := (interpret_id_congr (fun i => stored i x₀)
    (fun i => stored i (x₀ + v)) program fun i hi => by
      rw [map_add, hzero i hi, add_zero]).1
  rw [correct (x₀ + v), correct x₀, map_add] at hrun
  exact LinearMap.mem_ker.mpr (add_eq_left.mp hrun)

omit [DecidableEq Cell] in
/-- Any execution of an exact adaptive decoder supplies a fixed cell set and fixed linear
coefficients decoding every input. Its set has at most as many cells as that execution has
probes, so repeated reads and adaptive branching confer no advantage for exact decoding from
linear memory. The coefficients need not be computed by the original program. -/
theorem exists_nonadaptive_linear_decoder (stored : Cell → Module.Dual K V)
    (target : Module.Dual K V) (program : OracleComp (fun _ : Cell => K) K)
    (correct : ∀ x, interpret (m := Id) (fun i => stored i x) program = target x) (x₀ : V) :
    ∃ (S : Finset Cell) (coeff : S → K),
      S.card ≤ (queriesWith (fun i => stored i x₀) program).length ∧
      ∀ x, ∑ i : S, coeff i * stored i x = target x := by
  classical
  obtain ⟨coeff, hcoeff⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp
    (mem_span_queriesWith stored target program correct x₀)
  refine ⟨(queriesWith (fun i => stored i x₀) program).toFinset, coeff,
    List.toFinset_card_le _, fun x => ?_⟩
  simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using
    LinearMap.congr_fun hcoeff x

end Cslib.DataStructure.Linear
