/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Linear.Adaptive
import Mathlib.LinearAlgebra.Prod

/-!
# Adaptive linear-storage boundaries

An exact decoder branches on its first reply and repeats a read on one branch. Normalization
uses the shorter execution, and the longer execution distinguishes probes from distinct cells.
The zero-target boundary obtains an empty nonadaptive decoder without assuming decidable cell
equality or that there is any cell at all.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.LinearStorage

open Cslib OracleComp DataStructure.Linear

private inductive Cell where
  | left
  | right
  | total
  deriving DecidableEq

private def target (K : Type) [Field K] : Module.Dual K (K × K) :=
  LinearMap.fst K K K + LinearMap.snd K K K

private def stored (K : Type) [Field K] : Cell → Module.Dual K (K × K)
  | .left => LinearMap.fst K K K
  | .right => LinearMap.snd K K K
  | .total => target K

/-- The branch and redundant read are part of the oracle program, not just a supplied trace. -/
private def adaptive (K : Type) [Field K] [DecidableEq K] :
    OracleComp (fun _ : Cell => K) K := do
  let a ← query Cell.left
  if a = 0 then
    query Cell.right
  else
    let _again ← query Cell.left
    query Cell.total

private theorem adaptive_correct {K : Type} [Field K] [DecidableEq K] (x : K × K) :
    interpret (m := Id) (fun i => stored K i x) (adaptive K) = target K x := by
  rw [adaptive, interpret_id_query_bind]
  change interpret (m := Id) (fun i => stored K i x)
    (if x.1 = 0 then query Cell.right else do
      let _again ← query Cell.left
      query Cell.total) = target K x
  by_cases h : x.1 = 0
  · rw [ite_eq_left h, interpret_query]
    simp [stored, target, h]
  · rw [ite_eq_right h, interpret_id_query_bind, interpret_query]
    rfl

section Adaptive

variable {K : Type} [Field K] [DecidableEq K]

-- The executions genuinely take different branches.
example :
    queriesWith (fun i => stored K i (0, 1)) (adaptive K) = [.left, .right] ∧
      queriesWith (fun i => stored K i (1, 0)) (adaptive K) = [.left, .left, .total] := by
  simp [adaptive, stored]

-- A repeated read costs a probe, but contributes no additional form to the observed span.
example :
    let probes := queriesWith (fun i => stored K i (1, 0)) (adaptive K)
    probes.length = 3 ∧ probes.toFinset.card = 2 := by
  simp [adaptive, stored]

-- The all-path theorem applies even on the longer, repeated-read execution.
example :
    target K ∈ Submodule.span K (Set.range fun i :
      (queriesWith (fun j => stored K j (1, 0)) (adaptive K)).toFinset => stored K i) :=
  mem_span_queriesWith (stored K) (target K) (adaptive K) adaptive_correct (1, 0)

-- The two-probe execution supplies coefficients that decode every input, on both branches.
example :
    ∃ (S : Finset Cell) (coeff : S → K), S.card ≤ 2 ∧
      ∀ x, ∑ i : S, coeff i * stored K i x = target K x := by
  have htrace : (queriesWith (fun i => stored K i (0, 1)) (adaptive K)).length = 2 := by
    simp [adaptive, stored]
  simpa only [htrace] using
    exists_nonadaptive_linear_decoder (stored K) (target K) (adaptive K) adaptive_correct (0, 1)

end Adaptive

-- No decidable equality or nonemptiness hypothesis on `Index` is needed by the extraction API.
example {K Index : Type} {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (memory : Index → Module.Dual K V) :
    ∃ (S : Finset Index) (coeff : S → K), S.card = 0 ∧
      ∀ x, ∑ i : S, coeff i * memory i x = 0 := by
  obtain ⟨S, coeff, hcard, hdecode⟩ :=
    exists_nonadaptive_linear_decoder memory 0 (pure 0) (fun _ => rfl) (0 : V)
  refine ⟨S, coeff, Nat.eq_zero_of_le_zero ?_, ?_⟩
  · simpa only [queriesWith_pure, List.length_nil] using hcard
  · simpa only [LinearMap.zero_apply] using hdecode

end CslibFrontierTests.LinearStorage
