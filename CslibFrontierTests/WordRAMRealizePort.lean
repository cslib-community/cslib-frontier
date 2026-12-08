/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Tactic.RealizeRand

/-! Randomized realization of staged arguments and named projections. -/

set_option linter.privateModule false

namespace CslibFrontierTests.WordRAMRealizePort

open Cslib Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-! ## Staged call arguments (R15) -/

/-- A client of large definitional height: each level calls the previous one three times. -/
def deep0 (x : ℕ × ℕ) : Memory.Prog ℕ := do
  let a ← pure (x.1 + 1)
  let b ← pure (a + x.2)
  pure (a + b)

/-- The next level. -/
def deep1 (x : ℕ × ℕ) : Memory.Prog ℕ := do
  let a ← deep0 x
  let b ← deep0 (a, x.1)
  deep0 (b, a)

/-- The next level. -/
def deep2 (x : ℕ × ℕ) : Memory.Prog ℕ := do
  let a ← deep1 x
  let b ← deep1 (a, x.1)
  deep1 (b, a)

/-- The next level. -/
def deep3 (x : ℕ × ℕ) : Memory.Prog ℕ := do
  let a ← deep2 x
  let b ← deep2 (a, x.1)
  deep2 (b, a)

/-- The next level. -/
def deep4 (x : ℕ × ℕ) : Memory.Prog ℕ := do
  let a ← deep3 x
  let b ← deep3 (a, x.1)
  deep3 (b, a)

/-- The next level. -/
def deep5 (x : ℕ × ℕ) : Memory.Prog ℕ := do
  let a ← deep4 x
  let b ← deep4 (a, x.1)
  deep4 (b, a)

/-- A callee by pattern matching that computes addresses and calls `deep5`, as the sampler's
arena client does. -/
def arena : ℕ × ℕ × ℕ → Memory.Prog ℕ
  | (m, n, r) => do
    let keys ← pure (7 + 2 * (m * m))
    let live ← pure (keys + r)
    let scratch ← pure (live + m * (n + 1))
    let x ← deep5 (scratch, live)
    deep5 (x, keys)

/-- A staged call skips an earlier certificate with the wrong output encoding. -/
example (other : ℕ ↪ (Fin 2 → ℕ))
    (hOther : RealizesRand .exact (fun x => OracleComp.liftRight (arena x)) WordEncoding.encode
      other (fun _ _ _ => True) (fun _ _ => 0) (fun _ _ => 0))
    (h : RealizesRand .exact (fun x => OracleComp.liftRight (arena x)) WordEncoding.encode
      WordEncoding.encode (fun _ _ _ => True) (fun _ _ => 0) (fun _ _ => 0)) :
    RealizesRand .exact (fun d : ℕ × ℕ => do
        let lw ← (pure (d.1 + d.2, d.1) : ProbOracleComp Memory.Op.Result (ℕ × ℕ))
        OracleComp.liftRight (arena (d.1, lw.1, 8 * d.2 + 1)))
      WordEncoding.encode WordEncoding.encode
      (fun w d _ => Fits w (d.1 + d.2) ∧ Fits w (8 * d.2 + 1)) (fun _ _ => 0)
      (fun _ _ => 0) := by
  realize [hOther, h]

/-- A method argument with an explicit one-word encoding. -/
structure Address where
  /-- The address to pass to the method. -/
  value : ℕ

/-- Store the address in the sole input word. -/
def addressEncoding : Address ↪ (Fin 1 → ℕ) :=
  ⟨fun a _ => a.value, fun {a b} h => by
    cases a
    cases b
    exact congrArg Address.mk (congrFun h 0)⟩

/-- A staged call uses the method's embedding even without a `WordEncoding` instance. -/
example (method : Address → ProbOracleComp Memory.Op.Result ℕ)
    (hm : RealizesRand .exact method addressEncoding WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0) (fun _ _ => 1)) :
    RealizesRand .exact (fun n : ℕ => method ⟨n + 1⟩) WordEncoding.encode WordEncoding.encode
      (fun w n _ => Fits w (n + 1)) (fun _ _ => 0) (fun _ _ => 1) := by
  realize [hm]

/-! ## Equal-printing atoms in time goals (R13) -/

/-- A client by pattern matching: unfolding its `match` yields raw projections `d.2.1`. -/
def callPair (c : ℕ × ℕ → Memory.Prog ℕ) : ℕ × ℕ × ℕ → ProbOracleComp Memory.Op.Result ℕ
  | (_, a, b) => OracleComp.liftRight (c (a, b))

/-- The time goal states the callee's cost with named projections (`realize.namedProjections`),
as the instantiated cost lemma does, so that `omega` sees one atom. With the raw projections
of the unfolded `match`, the two terms print alike but are different atoms. -/
example (c : ℕ × ℕ → Memory.Prog ℕ)
    (hc : Realizes .exact c WordEncoding.encode WordEncoding.encode (fun _ _ _ => True)
      (fun _ _ => 0))
    (hcost : ∀ a b s, memoryCost (c (a, b)) s ≤ a + b) :
    RealizesRand .exact (callPair c) WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun d _ => d.2.1 + d.2.2 + 1) (fun _ _ => 0) := by
  realize [hc]
  have := hcost d.2.1 d.2.2 s
  omega

end CslibFrontierTests.WordRAMRealizePort
