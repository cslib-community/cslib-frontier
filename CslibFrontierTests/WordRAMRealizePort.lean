/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Tactic.RealizeRand
import CslibFrontier.Tactic.ProductAtoms

/-! `realize` on the shapes reported in the last rounds of the #NFA sampler port: calls whose
staged arguments the kernel compared by unfolding the callee (R15), computed words given by
definitions or long `abbrev` chains (R16), equal-printing atoms in time goals (R13), and wide
products and loop lemmas after `realize` (R17), loop domains from invariants
(`realize … using I`), and `boundedWhile` environments computed before the loop. -/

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

/-- A call with a tuple literal of computed words. -/
def caller : ℕ × ℕ → Memory.Prog ℕ
  | (m, t) => do
    let lw ← pure (m + t, m)
    arena (m, lw.1, 8 * t + 1)

/-- The computed words are staged before the call, and the staged call is restated as the call
by `pure_bind`: the kernel compares the two calls argument by argument instead of unfolding
`arena` (before, the kernel check of this declaration took half a minute). -/
example (h : Realizes .exact arena WordEncoding.encode WordEncoding.encode (fun _ _ _ => True)
      (fun _ _ => 0)) :
    Realizes .exact caller WordEncoding.encode WordEncoding.encode
      (fun w d _ => Fits w (d.1 + d.2) ∧ Fits w (8 * d.2 + 1)) (fun _ _ => 0) := by
  realize [h]
  all_goals first | exact h.1 | exact h.2

/-- The same call in a client with coins. -/
example (h : RealizesRand .exact (fun x => OracleComp.liftRight (arena x)) WordEncoding.encode
      WordEncoding.encode (fun _ _ _ => True) (fun _ _ => 0) (fun _ _ => 0)) :
    RealizesRand .exact (fun d : ℕ × ℕ => do
        let lw ← (pure (d.1 + d.2, d.1) : ProbOracleComp Memory.Op.Result (ℕ × ℕ))
        OracleComp.liftRight (arena (d.1, lw.1, 8 * d.2 + 1)))
      WordEncoding.encode WordEncoding.encode
      (fun w d _ => Fits w (d.1 + d.2) ∧ Fits w (8 * d.2 + 1)) (fun _ _ => 0)
      (fun _ _ => 0) := by
  realize [h]

/-! ## Computed words given by definitions (R16) -/

/-- An address as a definition. -/
def keysOf (m : ℕ) : ℕ := 7 + 2 * (m * m)

/-- Addresses as a chain of `abbrev`s, each on top of the previous one. -/
abbrev a0 (m : ℕ) : ℕ := 7 + 2 * (m * m)
/-- The next address. -/
abbrev a1 (m r : ℕ) : ℕ := a0 m + r
/-- The next address. -/
abbrev a2 (m r n : ℕ) : ℕ := a1 m r + m * (n + 1)
/-- The next address. -/
abbrev a3 (m r n : ℕ) : ℕ := a2 m r n + 2 * m
/-- The next address. -/
abbrev a4 (m r n R : ℕ) : ℕ := a3 m r n + 2 * (R * m)
/-- The next address. -/
abbrev a5 (m r n R c : ℕ) : ℕ := a4 m r n R + m * (3 * c + R)
/-- The next address. -/
abbrev a6 (m r n R c : ℕ) : ℕ := a5 m r n R c + m * (3 * c)
/-- The next address. -/
abbrev a7 (m r n R c : ℕ) : ℕ := a6 m r n R c + 2 * (R * m)
/-- The next address. -/
abbrev a8 (m r n R c : ℕ) : ℕ := a7 m r n R c + m * (3 * c)
/-- The next address. -/
abbrev a9 (m r n R c : ℕ) : ℕ := a8 m r n R c + 2 * (R * m)
/-- The next address. -/
abbrev a10 (m r n R c : ℕ) : ℕ := a9 m r n R c + m * (2 * c)
/-- The next address. -/
abbrev a11 (m r n R c : ℕ) : ℕ := a10 m r n R c + 2 * c + 1

/-- Parameters with derived addresses as definitions. -/
structure Params where
  /-- The state count. -/
  m : ℕ
  /-- The repetitions. -/
  r : ℕ

/-- The first address after the keys. -/
def Params.keys (a : Params) : ℕ := 7 + 2 * (a.m * a.m)

/-- The first address after the live table. -/
def Params.live (a : Params) : ℕ := a.keys + a.r

/-- A definition, and a definition on a structure literal, as call arguments: the definitions
are unfolded to word arithmetic. -/
example (c : ℕ × ℕ → Memory.Prog ℕ)
    (hc : Realizes .exact c WordEncoding.encode WordEncoding.encode (fun _ _ _ => True)
      (fun _ _ => 0)) :
    Realizes .exact (fun d : ℕ × ℕ => do
        let x ← c (keysOf d.1, d.2)
        c ((Params.mk d.1 d.2).live, x))
      WordEncoding.encode WordEncoding.encode
      (fun w d _ => Fits w (7 + 2 * (d.1 * d.1) + d.2)) (fun _ _ => 0) := by
  realize [hc]
  all_goals
    first
      | exact h
      | exact h.of_le (by omega)

/-- Wide glue from `abbrev` chains: the envelope of the intermediates is a balanced `max`, whose
proofs stay within the recursion limit (with a chain of `max`, this hit the maximum recursion
depth). -/
example : RealizesRand .exact (fun d : ℕ × ℕ × ℕ × ℕ =>
        (pure (a11 2 d.1 d.2.1 d.2.2.1 d.2.2.2, a11 3 d.1 d.2.1 d.2.2.1 d.2.2.2, d.1) :
          ProbOracleComp Memory.Op.Result (ℕ × ℕ × ℕ)))
      WordEncoding.encode WordEncoding.encode
      (fun w d _ => Fits w (a11 3 d.1 d.2.1 d.2.2.1 d.2.2.2)) (fun _ _ => 0)
      (fun _ _ => 0) := by
  realize
  all_goals
    exact h.of_le (by simp only [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]; omega)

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

/-! ## Wide products (R17) -/

/-- `omega` reaches the maximum recursion depth on such products of products; with the maximal
products generalized first (`omega_products`) it sees the same atoms and succeeds. -/
example (n m p c B : ℕ)
    (hb : 32 * (128 * (n + 1) * ((p + 1) * (p + 1))) * (8 * c + 1) * (1 + n * m) ≤ B)
    (hm : 32 * (128 * (n + 1) * ((p + 1) * (p + 1))) * (8 * c + 1) ≤
      32 * (128 * (n + 1) * ((p + 1) * (p + 1))) * (8 * c + 1) * (1 + n * m)) :
    32 * (128 * (n + 1) * ((p + 1) * (p + 1))) * (8 * c + 1) ≤ B := by
  omega_products

/-- A doubling step. -/
def dblStep : ℕ × ℕ → Memory.Prog ℕ
  | (_, b) => pure (2 * b)

/-- Its domain. -/
def DblFits (w : ℕ) (x : ℕ × ℕ) (_ : Memory.State) : Prop := Fits w (2 * x.2)

theorem realizes_dblStep :
    Realizes .exact dblStep WordEncoding.encode WordEncoding.encode DblFits (fun _ _ => 0) := by
  realize
  exact h

/-- R17: the loop's domain is stated for the client's own step `dblStep` and environment
`d.1 + 1` (`realize.clientLoopDomains`), so a loop lemma for `dblStep` applies with its
parameters inferred by first-order unification, without `(X := …)` or `fun _ => rfl`. -/
example (hloop : ∀ {w X n : ℕ} {s : Memory.State}, Fits w (2 ^ (n + 1)) →
      iterationSafe dblStep DblFits w X n 1 s) :
    Realizes .exact (fun d : ℕ × ℕ => iterate dblStep (d.1 + 1) d.2 1) WordEncoding.encode
      WordEncoding.encode (fun w d _ => Fits w (d.1 + 1) ∧ Fits w (2 ^ (d.2 + 1)))
      (fun d s => iterationWork dblStep (fun _ _ => 0) (d.1 + 1) d.2 1 s) := by
  set_option realize.stageLoopEnv true in realize [realizes_dblStep]
  · exact h.1
  · exact h.1.of_le (by omega)
  · exact hloop h.2

/-! ## Loop domains from invariants (`realize … using I`) -/

/-- A sum of `fuel` coins in `[0, n]`. -/
def coinTotal (n fuel : ℕ) : ProbOracleComp Memory.Op.Result ℕ :=
  randIterate (fun x : ℕ × ℕ => do let c ← coinWord x.1; pure (x.2 + c)) n fuel 0

/-- The reached-state domain of a `randIterate` loop from the invariant "after `j` iterations the
sum is at most `j * n`": the goals are the invariant at the start, its preservation by every
outcome of the body, and the body's domain from it (`forall_reached_of_inv`). -/
example : RealizesRand .exact (fun d : ℕ × ℕ => coinTotal d.1 d.2) WordEncoding.encode
    WordEncoding.encode (fun w d _ => Fits w (d.1 * d.2)) (fun d _ => d.2)
    (fun d _ => d.2) := by
  realize using fun j b _ => b ≤ j * d.1
  · simp
  · intro j a t ha b t' hm
    obtain ⟨c, hc, hm⟩ := mem_support_run_coinWord_bind.mp hm
    obtain ⟨rfl, -⟩ := mem_support_run_pure.mp hm
    dsimp only at hc
    rw [Nat.succ_mul]
    omega
  · intro j hj b s' hb i hi
    refine h.of_le ?_
    have := Nat.mul_le_mul_left d.1 (Nat.succ_le_of_lt hj)
    rw [Nat.mul_comm j, Nat.mul_succ] at *
    omega

/-- The domain of an `iterate` loop from the invariant "after `k` iterations the state is `2 ^ k`
and the memory is unchanged" (`iterationSafe_of_invariant`). -/
example : Realizes .exact (fun d : ℕ × ℕ => iterate dblStep d.1 d.2 1) WordEncoding.encode
      WordEncoding.encode (fun w d _ => Fits w (2 ^ (d.2 + 1)))
      (fun d s => iterationWork dblStep (fun _ _ => 0) d.1 d.2 1 s) := by
  realize [realizes_dblStep] using fun k a t => a = 2 ^ k ∧ t = s
  · exact h.of_le (Nat.le_self_pow (by omega) _ |>.trans' (by omega))
  · exact ⟨rfl, rfl⟩
  · rintro k hk a t ⟨rfl, rfl⟩
    refine ⟨h.of_le ?_, ?_, ?_⟩
    · rw [← Nat.pow_succ']
      exact Nat.pow_le_pow_right (by omega) (by omega)
    · simp only [dblStep, client_simps, Nat.pow_succ']
    · simp only [dblStep, client_simps]

/-! ## A `boundedWhile` environment computed once (`realize.stageLoopEnv`) -/

/-- Read the cell `c`, count down. -/
def readDown : ℕ × ℕ → Memory.Prog ℕ
  | (c, r) => do
    let _ ← Memory.read c
    pure (r - 1)

/-- The loop environment `d.1 + 1` is computed before the loop: its fit is one goal, and the
loop's domain is the body's own (`1 ≤ r`), without the environment's glue in every iteration. -/
example : Realizes .exact
    (fun d : ℕ × ℕ => boundedWhile (fun _ r => 0 < r) readDown (d.1 + 1) d.2 d.2)
    WordEncoding.encode WordEncoding.encode (fun w d _ => Fits w (d.1 + 1)) (fun _ _ => 0) := by
  set_option realize.stageLoopEnv true in realize
  · exact h
  intro hv
  refine whileSafe_of_measure _ _ _ w _ (fun _ _ => True) (fun r _ => r)
    (fun r _ _ hr hg => by omega) (fun r t _ hg _ => ⟨hg, trivial, ?_⟩) trivial le_rfl hv
  change r - 1 < r
  omega

end CslibFrontierTests.WordRAMRealizePort
