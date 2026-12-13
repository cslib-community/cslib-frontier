/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Complexity.Problems.CMMSA.Size
import CslibFrontier.Computability.Kolmogorov.MINKT
import CslibFrontier.Computability.Kolmogorov.MINKTStar.Generator

/-!
Concrete checks and non-vacuous yes/no witnesses for `MINKT`, `GapMINKT`, `MINKT*`, and the
`MINKT*` CMMSA table generator.
-/

namespace CslibFrontierTests.KolmogorovMINKTStar

open Cslib Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Cslib.Complexity
open Cslib.Kolmogorov.MINKTStar Cslib.PartialMCSP.FromCMMSA
open _root_.Turing _root_.Turing.MultiTapeTM

/-! ### `MINKT*` consistency and non-vacuous yes/no witnesses -/

-- `*` matches either bit; a specified bit must match; lengths must agree.
example : MINKTStar.Consistent [some true, none, some false] [true, true, false] := by decide
example : ¬ MINKTStar.Consistent [some true, none, some false] [false, true, false] := by decide
example : ¬ MINKTStar.Consistent [none, none] [true] := by decide

-- Yes-instance: an all-`*` pattern of length `n` is completed by the all-`false` string.
example (n : ℕ) :
    (⟨List.replicate n none, n + 1, n + copyOverhead⟩ : MINKTStar.Instance) ∈ MINKTStar := by
  refine MINKTStar.mk_mem_iff.mpr ⟨List.replicate n false, ?_, ?_⟩
  · rw [MINKTStar.consistent_iff]
    simp
  · simpa using timeBoundedAt_le_length_add (x := List.replicate n false) (by simp)

-- No-instance: a fully specified incompressible pattern of length `s + 1` at threshold `s`.
example (t s : ℕ) :
    ∃ x : List Bool, x.length = s + 1 ∧
      (⟨x.map some, t, s⟩ : MINKTStar.Instance) ∉ MINKTStar := by
  obtain ⟨x, hx, hall⟩ := exists_length_eq_forall_le_timeBounded (s + 1)
  refine ⟨x, hx, fun hmem => ?_⟩
  have hmem' : (⟨x, t, s⟩ : MINKT.Instance) ∈ MINKT :=
    MINKTStar.ofTotal_mem_iff.mp hmem
  have hle : ((s + 1 : ℕ) : ℕ∞) ≤ timeBoundedAt t x := hall (fun _ => t)
  exact absurd ((ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self s)).trans_le hle)
    (not_lt.mpr (MINKT.mk_mem_iff.mp hmem'))

-- Non-trivial `GapMINKT` with strict gap `σ(n, s) = 2 * s + 1` and `τ(n, t) = 2 * t + 2`:
-- exhibits both a concrete yes-instance and a no-instance of length `2 * s + 2`.
example :
    let P := GapMINKT (fun _ s => 2 * s + 1) (fun _ t => 2 * t + 2)
      (fun _ s => by omega) (fun _ t => by omega)
    (⟨[true, false], 3, 2 + copyOverhead⟩ : MINKT.Instance) ∈ P.yes ∧
      ∀ t s : ℕ, ∃ x : List Bool, x.length = 2 * s + 2 ∧
        (⟨x, t, s⟩ : MINKT.Instance) ∈ P.no := by
  intro P
  refine ⟨MINKT.mk_mem_iff.mpr (timeBoundedAt_le_length_add le_rfl), fun t s => ?_⟩
  obtain ⟨x, hx, hall⟩ := exists_length_eq_forall_le_timeBounded (2 * s + 2)
  refine ⟨x, hx, ?_⟩
  rw [GapMINKT.no_eq, GapMINKT.mem_noSet_iff]
  dsimp only
  have hle : ((2 * s + 2 : ℕ) : ℕ∞) ≤ timeBoundedAt (2 * t + 2) x :=
    hall (fun _ => 2 * t + 2)
  exact (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self (2 * s + 1))).trans_le hle

/-! ### Executable CMMSA table generator checks -/

private def orInst : CMMSAInstance := ⟨[2, 2], 2, [[[(0, true)], [(1, true)]]]⟩

private def witness : GenWitness := ⟨orInst, 1, [0], [[false, true], []]⟩

example : inputLength orInst 2 1 1 = 8 := by decide

example : (witness.generate 2 1).length = 256 := by decide +kernel

-- At the defined entries of the CMMSA table for `x₀ = x₁ = id`, the printed table agrees.
example : ∀ i : Fin 256,
    ∀ b, entryN orInst 2 1 1 [[false, true], [false, true]] i = some b →
      GenWitness.genEntry 2 1 witness i = b := by
  decide +kernel

-- Half of the entries are defined, so the agreement is not vacuous.
example : ((List.range 256).filterMap
    (entryN orInst 2 1 1 [[false, true], [false, true]])).length = 128 := by
  decide +kernel

-- Choosing the second term while listing only the table of `x₀` disagrees on a defined entry.
example : ¬ ∀ i : Fin 256,
    ∀ b, entryN orInst 2 1 1 [[false, true], [false, true]] i = some b →
      GenWitness.genEntry 2 1 ⟨orInst, 1, [1], [[false, true], []]⟩ i = b := by
  decide +kernel

end CslibFrontierTests.KolmogorovMINKTStar
