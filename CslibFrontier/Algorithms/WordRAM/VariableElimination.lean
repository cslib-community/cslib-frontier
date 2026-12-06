/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.CSP.VariableElimination
public import CslibFrontier.Algorithms.WordRAM.VariableElimination.Instance
public import CslibFrontier.Computability.WordRAM.Function
import CslibFrontier.Algorithms.WordRAM.VariableElimination.Run

/-!
# Single-word wide-word bucket (variable) elimination on the Word-RAM

This module certifies one fixed exact-basis Word-RAM (`Program .exact r`) program implementing
bucket (variable) elimination (`Cslib.Algorithms.Lean.CSP.eliminateOrder`) over **pre-serialized,
pre-materialized radix-indexed factor tables** (`ElimInstance.encode`) in the **single-word
wide-word arithmetic regime**.

## Computational model and scope

* **Single-word wide-word arithmetic (`Basis.exact`)**: `ElimInstance.wordBound` includes the
  weighted-sum envelope `(max 1 d) ^ |order| * (max 1 maxEntry) ^ |factors|` so every intermediate
  and final exact `ℕ` weight fits in a single machine register. Consequently,
  `Fits w inst.wordBound` requires wide machine words
  `w > |order| · log₂ (max 1 d) + |factors| · log₂ (max 1 maxEntry)` even when the intermediate
  joint scope width `W = maxJointScopeLen` is `O(1)` (for example, `W = 0` on an empty-constraint
  CSP over `T` binary variables still requires `w > T`), while `Basis.exact` charges unit cost for
  multiplying and adding those single-word values (matching the single-word wide-word convention of
  `CslibFrontier.Algorithms.WordRAM.TreeDecomposition.CSP` and
  `CslibFrontier.Algorithms.WordRAM.HamiltonianCount`). Logarithmic-word multi-word variable
  elimination charging multi-precision arithmetic remains open.
* **External preprocessing (uncharged by the Word-RAM)**:
  - `exists_program_variableElimination_singleWord` and
    `uniformComputableInTime_variableElimination_singleWord` take pre-materialized factor tables
    and a caller-supplied elimination order in `ElimInstance.encode`.
  - The demoted intermediate corollary
    `exists_program_csp_partitionFunctionOn_of_ofCSP_singleWord` constructs its serialized input
    via `ElimInstance.ofCSP` (`FactorTable.ofCSP`), externally materializing every constraint's
    `d ^ |c.scope|` factor table outside the Word-RAM before `.init inst.encode`; that table
    materialization is not executed or charged in `stepBound`.
* **Charged Word-RAM elimination phases**: every step after `.init inst.encode` is genuinely
  executed and charged on word-addressed memory:
  - parsing serialized factor records into 4-word descriptors (`initFactors`),
  - scanning and filtering active variable lists (`memScan`, `filterNe`),
  - partitioning live factors into the active variable's bucket and unaffected factors
    (`partitionLive`),
  - flattening, deduplicating, and filtering bucket scopes to form `bucketOutScope`
    (`buildOutScope`),
  - decoding output table indices, looking up variable assignments across factor scopes, computing
    radix offsets, multiplying bucket factor entries, summing over all `d` domain values, and
    materializing the new `d ^ |outScope|` factor table (`evalScopeIdx`, `evalBucketProd`,
    `sumDomainValues`, `buildOutEntries`), and
  - multiplying the final scalar accumulator across remaining zero-arity factor tables
    (`finalResultProd`).

Using the amortized bucket-count invariant `Cslib.Algorithms.Lean.CSP.sum_bucketFactors_le`, the
total Word-RAM instruction count along an arbitrary elimination order `order` is bounded
exponentially only in the actual intermediate joint bucket width
`W = maxJointScopeLen domain order initState`, with at most `|factors| + |order|` total factor
evaluations across the entire run.

The implementation and proof are organized into focused submodules under
`CslibFrontier.Algorithms.WordRAM.VariableElimination`:

* `VariableElimination.Instance`: public `encodeFactor`, `ElimInstance`, bounds, and `ofCSP`.
* `VariableElimination.Memory`: append-only memory predicates, `memScan`, and `writeDesc`.
* `VariableElimination.CopyFilter`: block copy (`copyWords`) and inequality filter (`filterNe`).
* `VariableElimination.Radix`: integer power (`powProg`) and radix assignment `lookupAssign`.
* `VariableElimination.Horner`: multiplicative `capFactor`/`stateCap` bounds and `evalScopeIdx`.
* `VariableElimination.BucketProd`: bucket-product evaluator `evalBucketProd`.
* `VariableElimination.SumDomain`: domain summation `sumDomainValues`.
* `VariableElimination.BuildEntries`: output entry table materializer `buildOutEntries`.
* `VariableElimination.Partition`: live factor-descriptor partitioning `partitionLive`.
* `VariableElimination.FlattenScope`: `dedupStepPure`, `sumScopeLen`, and `flattenScopes`.
* `VariableElimination.OutScope`: output scope deduplication `buildOutScope`.
* `VariableElimination.FinalProd`: final scalar-table product `finalResultProd`.
* `VariableElimination.InitFactors`: input factor parser `initFactors`.
* `VariableElimination.ElimVar`: single-step bucket elimination `elimVarProg`.
* `VariableElimination.ElimLoop`: sequential elimination loop `elimOrderLoop`.
* `VariableElimination.Run`: end-to-end `runProg` specification and realization.

## Main definitions

* `Cslib.Algorithms.WordRAM.VariableElimination.encodeFactor`: word-list serialization of a
  `FactorTable ℕ ℕ`.
* `Cslib.Algorithms.WordRAM.VariableElimination.ElimInstance`: input bundle (`domain`, `declared`,
  `order`, `factors`) with `ElimInstance.encode`, `ElimInstance.wordBound`,
  `ElimInstance.stepBound`, `ElimInstance.result`, and `ElimInstance.ofCSP`.

## Main results

* `VariableElimination.exists_program_variableElimination_singleWord`: single-word wide-word
  (`Fits w inst.wordBound`, unit-cost `Basis.exact`) Word-RAM program computing
  `ElimInstance.result` in `O(stepBound + 1)` instructions over pre-materialized factor tables.
* `VariableElimination.uniformComputableInTime_variableElimination_singleWord`:
  `UniformComputableInTime .exact` certificate for `ElimInstance.result` in the single-word
  wide-word regime (`Fits w inst.wordBound`).
* `VariableElimination.exists_program_csp_partitionFunctionOn_of_ofCSP_singleWord`: demoted
  intermediate corollary computing `CSP.partitionFunctionOn` in the single-word wide-word regime
  with external, uncharged `FactorTable.ofCSP` factor-table materialization before
  `.init inst.encode`.
-/

public section

namespace Cslib.Algorithms.WordRAM.VariableElimination

open Cslib.Logic.PL Cslib.Logic.PL.CSP
open Cslib.Algorithms.Lean.CSP
open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-- **Single-Word Wide-Word (`w > |order| · log₂ (max 1 d) + |factors| · log₂ (max 1 maxEntry)`)
Word-RAM Bucket (Variable) Elimination over Pre-Materialized Factor Tables.** One fixed exact-basis
Word-RAM program computes `ElimInstance.result` in `≤ C * (inst.stepBound + 1) + 1` instructions
for every word width `w` satisfying `Fits w inst.wordBound` and `InputFits w inst.encode`.

Because `ElimInstance.wordBound` includes
`(max 1 d) ^ |order| * (max 1 inst.maxEntry) ^ |factors|`, this theorem operates in the
**single-word wide-word regime** where `Basis.exact` charges unit cost for single-register exact
multiplication and addition of exponential-magnitude weights (even when `maxJointScopeLen` is
`O(1)`). Input factor tables and the elimination order are supplied pre-serialized in
`inst.encode`; logarithmic-word multi-word variable elimination remains open. -/
theorem exists_program_variableElimination_singleWord :
    ∃ r C : ℕ, ∃ prog : Program .exact r,
      prog.ComputesInTime
        (fun _ inst => inst.encode)
        (fun inst _ => C * (inst.stepBound + 1) + 1)
        (fun inst w => Fits w inst.wordBound)
        ElimInstance.result := by
  obtain ⟨r, C, pc, prog, _, _, hexec⟩ :=
    runProg_realizes.exists_standard_init_program_state_from_words (0 : Fin 1)
  refine ⟨r, C, prog, fun inst w hw hin => ?_⟩
  have hf_len : Fits w (inst.encode.length + 1) :=
    hw.of_le (by unfold ElimInstance.wordBound; dsimp only; omega)
  obtain ⟨hval, hres, hcost⟩ := runProg_spec inst hin hw
  obtain ⟨y, n, hruns, hhalt, _, _, hn_le⟩ :=
    hexec w () inst.encode (fun i => Fin.elim0 i) (Nat.zero_le _) hf_len hin
      ⟨inst, rfl, hin, hw⟩ hval
  rw [clientResult_width, hres] at hhalt
  refine ⟨n + 1, ⟨⟨pc, y⟩, n, hruns, hhalt, rfl⟩, ?_⟩
  have hmul : C * (memoryCost (runProg ()) (Memory.State.init inst.encode) + 0 + 1) + 1 ≤
      C * (inst.stepBound + 1) + 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left C (by omega)) 1
  exact hn_le.trans hmul

/-- Single-word wide-word (`w > |order| · log₂ (max 1 d) + |factors| · log₂ (max 1 maxEntry)`,
unit-cost `Basis.exact`) `UniformComputableInTime .exact` certificate for `ElimInstance.result`
over pre-materialized factor tables (`ElimInstance.encode`), packaging
`exists_program_variableElimination_singleWord` with witness width existence. -/
theorem uniformComputableInTime_variableElimination_singleWord :
    ∃ C : ℕ,
      UniformComputableInTime .exact
        ElimInstance.result
        (fun _ inst => inst.encode)
        (fun inst _ => C * (inst.stepBound + 1) + 1)
        (fun inst w => Fits w inst.wordBound) := by
  obtain ⟨r, C, prog, hcomp⟩ := exists_program_variableElimination_singleWord
  refine ⟨C, r, prog, hcomp, fun inst => ?_⟩
  obtain ⟨w, hw_le, hin⟩ := InputFits.exists_width inst.encode inst.wordBound
  exact ⟨w, (fits_self inst.wordBound).mono hw_le, hin⟩

/-- Intermediate step (not a logarithmic-word CSP partition-function algorithm and not an
in-machine CSP-to-factor-table compiler): single-word wide-word
(`w > |order| · log₂ (max 1 d) + |F| · log₂ (max 1 inst.maxEntry)`, unit-cost `Basis.exact`
arithmetic) corollary of `exists_program_variableElimination_singleWord` computing
`F.partitionFunctionOn wt declared.toFinset` along a caller-supplied elimination order `order`
covering `declared` (whenever `F.vars.toFinset ⊆ declared.toFinset`).

`ElimInstance.ofCSP` externally calls `FactorTable.ofCSP` outside the Word-RAM to materialize every
constraint's `d ^ |c.scope|` factor table before `.init inst.encode`, so table materialization is
uncharged by `inst.stepBound`. Both logarithmic-word multi-word variable elimination and in-machine
CSP-to-factor-table compilation remain open. -/
theorem exists_program_csp_partitionFunctionOn_of_ofCSP_singleWord :
    ∃ r C : ℕ, ∃ prog : Program .exact r,
      ∀ {Rel D : Type*} [Fintype D] [Inhabited D]
        (d : ℕ) (e : D ≃ Fin d) (wt : Rel → List D → ℕ) (F : CSP Rel ℕ)
        (declared order : List ℕ),
        F.vars.toFinset ⊆ declared.toFinset →
        declared.toFinset ⊆ order.toFinset →
        ∀ w : ℕ,
          let inst := ElimInstance.ofCSP d e wt F declared order
          Fits w inst.wordBound →
          InputFits w inst.encode →
          ∃ n,
            Executes w prog (.init inst.encode) (F.partitionFunctionOn wt declared.toFinset) n ∧
            n ≤ C * (inst.stepBound + 1) + 1 := by
  obtain ⟨r, C, prog, hcomp⟩ := exists_program_variableElimination_singleWord
  refine ⟨r, C, prog, fun d e wt F declared order hvars hcover w hw hin => ?_⟩
  rw [← ElimInstance.result_ofCSP d e wt hvars hcover]
  exact hcomp (ElimInstance.ofCSP d e wt F declared order) w hw hin

end Cslib.Algorithms.WordRAM.VariableElimination
