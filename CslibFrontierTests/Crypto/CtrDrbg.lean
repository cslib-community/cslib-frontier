/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Primitives.PRG.CtrDrbg.SplitHop

/-!
# Tests for the CTR_DRBG chain

A toy instance on `Fin 8` checks the order of the counter blocks in one request: the output is
the encryption of `V+1`, the new key that of `V+2` and `V+3`, and the new counter block that of
`V+4`. Two requests check how `Cslib.CtrDrbg.run` records states and outputs.
-/

public section

namespace CslibFrontierTests.CtrDrbg

open Cslib.CtrDrbg

/-- The counter `V ↦ V + i + 1` on `Fin 8`. -/
def toyCounter : Counter (Fin 8) where
  next v i := v + Fin.castLE (by omega) i + 1
  injective := by decide

/-- A toy cipher: `x` under the key `(k₁, k₂)` is `x + k₁ + 2 k₂`. -/
def toyE (K : Fin 8 × Fin 8) (x : Fin 8) : Fin 8 := x + K.1 + 2 * K.2

/-- Under the zero key the cipher is the identity, so one request from `V = 3` outputs `V+1 = 4`
and moves to the key `(V+2, V+3) = (5, 6)` and the counter block `V+4 = 7`. -/
example : step toyCounter toyE ⟨(0, 0), 3⟩ = (4, ⟨(5, 6), 7⟩) := rfl

/-- Two requests: the second runs under the key `(5, 6)`, where the cipher adds `1`. -/
example :
    let r := run toyCounter toyE 2 ⟨(0, 0), 3⟩
    r.state 0 = ⟨(0, 0), 3⟩ ∧ r.state 1 = ⟨(5, 6), 7⟩ ∧ r.state 2 = ⟨(2, 3), 4⟩ ∧
      r.out 0 = 4 ∧ r.out 1 = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The view keeps every counter block and earlier output, and the observation. -/
example :
    let v := (run toyCounter toyE 2 ⟨(0, 0), 3⟩).view true
    v.counters = ![3, 7, 4] ∧ v.outputs = ![4, 1] ∧ v.obs = true :=
  ⟨funext fun i => by fin_cases i <;> rfl, funext fun i => by fin_cases i <;> rfl, rfl⟩

end CslibFrontierTests.CtrDrbg
