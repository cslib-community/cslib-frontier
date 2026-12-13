/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

import CslibFrontier.Crypto.Computational.DictionarySearch
import CslibFrontier.Crypto.Game

/-!
# Dictionary searches against a hash oracle: client tests

Instances and hypothesis-necessity checks for
`CslibFrontier.Crypto.Computational.DictionarySearch` under module encapsulation. Every check goes
through the public theorems, without exposing definition bodies.
-/

namespace CslibFrontierTests.Crypto.DictionarySearch

open Cslib Cslib.Crypto

/-! ### Instances -/

/-- (18.2)–(18.3) evaluated: `H x = x % 3`, dictionary `[4, 1, 2, 7]`, file `[1, 2, 0]`. Three
candidates hash to `1` and the first in dictionary order is returned; nothing hashes to `0`. -/
example : (dictionaryBatchSearch (id : ℕ → ℕ) [4, 1, 2, 7] [1, 2, 0]).evalPure (· % 3) =
    [some 4, some 2, none] := by
  rw [evalPure_dictionaryBatchSearch]
  simp only [List.map_cons, List.map_nil, evalPure_dictionarySearch]
  decide

/-- The bound in the form of `Game.succProbability`. -/
example {P Y : Type} [DecidableEq Y] [Inhabited P] (μ : PMF P) (H : P → Y) (D : List P) :
    (μ.toOuterMeasure {pw | pw ∈ D}).toNNReal ≤
      Game.succProbability (inversionExperiment μ H (dictionaryInverter H id D)) :=
  ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) (le_inversionExperiment_dictionaryInverter μ H id D)

/-! ### Failing cases -/

/-- With a collision the search returns the first colliding candidate, not the secret: the
hypothesis `Set.InjOn` of `evalPure_dictionaryPreimageSearch_of_injOn` cannot be dropped. Here
`H` is constant, the secret is `1`, and the output is `0`. -/
example :
    (dictionaryPreimageSearch id ((fun _ : ℕ => (0 : ℕ)) 1) [0, 1]).evalPure
      (fun _ : ℕ => (0 : ℕ)) = some 0 := by
  rw [evalPure_dictionarySearch]; decide

/-- Injectivity of `H` alone does not give the secret: the hypothesis of
`evalPure_dictionaryPreimageSearch_of_injOn` is injectivity of `w ↦ H (input w)` on `D`. Here
`H = id`, the derived input is constant, the secret is `1`, and the output is `0`. -/
example :
    (dictionaryPreimageSearch (fun _ : ℕ => (0 : ℕ)) ((id : ℕ → ℕ) ((fun _ : ℕ => (0 : ℕ)) 1))
      [0, 1]).evalPure (id : ℕ → ℕ) = some 0 := by
  rw [evalPure_dictionarySearch]; decide

/-- A secret outside the dictionary is not found: `pw ∈ D` cannot be dropped. -/
example :
    (dictionaryPreimageSearch id ((id : ℕ → ℕ) 2) [0, 1]).evalPure (id : ℕ → ℕ) = none := by
  rw [evalPure_dictionarySearch]; decide

/-- A secret that fails the test is not found: the hypothesis `hpw` of
`exists_evalPure_dictionarySearch_of_mem` cannot be dropped. -/
example : (dictionarySearch id (fun _ => false) [0, 1]).evalPure (id : ℕ → ℕ) = none := by
  rw [evalPure_dictionarySearch]; decide

/-- Two candidates need two calls when the first reply is rejected. -/
example : ¬ OracleComp.IsQueryBounded
    (dictionarySearch (id : ℕ → ℕ) (fun _ : ℕ => false) [0, 1]) 1 :=
  not_isQueryBounded_dictionarySearch (y₀ := 0) rfl (by simp)

/-- When every reply is accepted the search stops after one call, so the hypothesis
`accept y₀ = false` of `not_isQueryBounded_dictionarySearch` cannot be dropped. -/
example : OracleComp.IsQueryBounded
    (dictionarySearch (id : ℕ → ℕ) (fun _ : ℕ => true) [0, 1]) 1 := by
  rw [dictionarySearch_cons]
  exact (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0

/-- A point mass outside the dictionary: the bound of `le_inversionExperiment_dictionaryInverter`
is `0 ≤ _`, and the search then returns `default`, which need not invert. The secret is `2`,
`H = id`, `D = [0, 1]`, `default = 0`. -/
example :
    ((dictionaryPreimageSearch id ((id : ℕ → ℕ) 2) [0, 1]).evalPure (id : ℕ → ℕ)).getD default ≠
      2 := by
  rw [evalPure_dictionarySearch]; decide

/-- With a collision the table lookup returns the first entry in dictionary order, as the search
does. -/
example : ((dictionaryTable id [0, 1]).evalPure fun _ : ℕ => (5 : ℕ)).lookup 5 = some 0 := by
  rw [evalPure_dictionaryTable]; decide

/-- A point mass outside the dictionary is never inverted: the secret is `2`, the search over
`[0, 1]` returns `default = 0`, and the experiment succeeds with probability exactly `0`. So the
left side of `le_inversionExperiment_dictionaryInverter` cannot be replaced by a positive
constant. -/
example : (inversionExperiment (PMF.pure (2 : ℕ)) (id : ℕ → ℕ)
    (dictionaryInverter id id [0, 1])) true = 0 := by
  rw [inversionExperiment_eq_bind_map, PMF.pure_bind, dictionaryInverter_apply, PMF.pure_map,
    evalPure_dictionarySearch, PMF.pure_apply]
  simp

/-- The bound of `le_inversionExperiment_dictionaryInverter` is a lower bound and can be strict:
with a constant `H` every output inverts, so a point mass outside the dictionary (`μ D = 0`) is
inverted with probability `1`. -/
example : (PMF.pure (2 : ℕ)).toOuterMeasure {pw | pw ∈ ([0, 1] : List ℕ)} = 0 ∧
    (inversionExperiment (PMF.pure (2 : ℕ)) (fun _ : ℕ => (0 : ℕ))
      (dictionaryInverter (fun _ : ℕ => (0 : ℕ)) id [0, 1])) true = 1 := by
  constructor
  · rw [PMF.toOuterMeasure_apply_eq_zero_iff]
    simp
  · rw [inversionExperiment_eq_bind_map, PMF.pure_bind, dictionaryInverter_apply, PMF.pure_map,
      PMF.pure_apply]
    simp

end CslibFrontierTests.Crypto.DictionarySearch
