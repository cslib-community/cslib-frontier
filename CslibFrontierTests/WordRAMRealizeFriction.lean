/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Tactic.Realize

/-! `realize` on the shapes reported while porting the #NFA sampler: loop domains stated for the
client's own step and environment (F3), loop-invariant environment glue computed once (F8),
discarded results (F10), query-paid loops whose body queries after a certified call (F4), named
projections and environment destructuring (F1, `realize … cases`), conditions shared by branches
(F2), and loop domains from entry-context invariants (`realize … using I`). -/

set_option linter.privateModule false

namespace CslibFrontierTests.WordRAMRealizeFriction

open Cslib.DataStructure Cslib.DataStructure.Memory Cslib.WordRAM Cslib.WordRAM.Realization

/-- Compare the word at `totals + k` with `c`, counting the words below and up to `c`. -/
def countStep : (ℕ × ℕ) × (ℕ × ℕ × ℕ) → Memory.Prog (ℕ × ℕ × ℕ)
  | ((totals, c), (k, lt, le)) => do
    let v ← Memory.read (totals + k)
    if v < c then pure (k + 1, lt + 1, le + 1)
    else if v = c then pure (k + 1, lt, le + 1) else pure (k + 1, lt, le)

/-- The domain of `countStep`, by pattern matching. -/
def CountStepFits (w : ℕ) : (ℕ × ℕ) × (ℕ × ℕ × ℕ) → Memory.State → Prop
  | ((totals, _), (k, lt, le)), _ =>
    Fits w (totals + k) ∧ Fits w (k + 1) ∧ Fits w (lt + 1) ∧ Fits w (le + 1)

/-- F1/F2: `realize … cases` names the environment's components, states the fit of `k + 1`, which
all three branches need, once, and closes the conditions that are conjuncts of the domain: here
all of them. -/
theorem realizes_countStep :
    Realizes .exact countStep WordEncoding.encode WordEncoding.encode CountStepFits
      (fun _ _ => 0) := by
  realize cases ⟨⟨totals, c⟩, ⟨k, lt, le⟩⟩

/-- Without the options, the conditions remain, one per branch. -/
example : Realizes .exact countStep WordEncoding.encode WordEncoding.encode CountStepFits
    (fun _ _ => 0) := by
  realize
  all_goals
    obtain ⟨⟨totals, c⟩, ⟨k, lt, le⟩⟩ := d
    obtain ⟨h0, h1, h2, h3⟩ := h
    dsimp only at *
    assumption

/-- F8/F3: the loop environment `(totals, n / 2)` is computed once, before the loop. -/
def rankCount : ℕ × ℕ → Memory.Prog ℕ
  | (totals, n) => do
    let r ← iterate countStep (totals, n / 2) n (0, 0, 0)
    pure r.2.1

/-- The domain is the division's definedness and fit, once, and the loop's domain for
`countStep` itself at `(totals, n / 2)`: the spec of `countStep`'s loop applies as it is. -/
example : Realizes .exact rankCount WordEncoding.encode WordEncoding.encode
    (fun w d s => Fits w 2 ∧
      iterationSafe countStep CountStepFits w (d.1, d.2 / 2) d.2 (0, 0, 0) s)
    (fun _ _ => 0) := by
  set_option realize.stageLoopEnv true in
  set_option realize.clientLoopDomains true in
  realize [realizes_countStep]
  · decide
  · exact h.1
  · exact h.2

/-- With `realize.tidy`, the numeral condition and the conjuncts of the domain are closed too. -/
example : Realizes .exact rankCount WordEncoding.encode WordEncoding.encode
    (fun w d s => Fits w 2 ∧
      iterationSafe countStep CountStepFits w (d.1, d.2 / 2) d.2 (0, 0, 0) s)
    (fun _ _ => 0) := by
  set_option realize.tidy true in realize [realizes_countStep]

/-- Without the options, the domain is stated for the adapted body over the whole environment,
with the division's glue in every iteration. -/
example : Realizes .exact rankCount WordEncoding.encode WordEncoding.encode
    (fun w d s => Fits w 2 ∧
      iterationSafe countStep CountStepFits w (d.1, d.2 / 2) d.2 (0, 0, 0) s)
    (fun _ _ => 0) := by
  set_option realize.stageLoopEnv false in
  set_option realize.clientLoopDomains false in
  realize [realizes_countStep]
  exact iterationSafe_imp h.2 (fun _ => rfl) fun _ _ hs => ⟨⟨by decide, h.1⟩, hs⟩

/-- Zero fuel requires no certificate for the division in the unused loop environment. -/
example : Realizes .exact
    (fun d : ℕ × ℕ => iterate countStep (d.1, d.1 / d.2) 0 (0, 0, 0))
    WordEncoding.encode WordEncoding.encode (fun _ _ _ => True) (fun _ _ => 0) := by
  realize [realizes_countStep]
  simp [iterationSafe]

/-- F10: discarded results do not enter later loop environments. -/
def twoLoops : ℕ × ℕ → Memory.Prog ℕ
  | (totals, n) => do
    let _ ← iterate countStep (totals, 0) n (0, 0, 0)
    let _ ← iterate countStep (totals, 1) n (0, 0, 0)
    pure n

example (hspec : ∀ w c s, iterationSafe countStep CountStepFits w c 0 (0, 0, 0) s) :
    Realizes .exact (fun d : ℕ × ℕ => twoLoops (d.1, 0)) WordEncoding.encode
      WordEncoding.encode (fun w _ _ => Fits w 1) (fun _ _ => 0) := by
  set_option realize.tidy true in realize [realizes_countStep]
  · exact hspec w _ s
  · exact hspec w _ _

/-- F4: the loop body begins with a loop and writes afterwards: it pays for its own control. -/
def countThenWrite : (ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | ((totals, out), j) => do
    let r ← iterate countStep (totals, j) j (0, 0, 0)
    Memory.write (out + j) r.2.1
    pure (j + 1)

example (h : Realizes .exact countThenWrite WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0)) :
    Realizes .exact (fun d : (ℕ × ℕ) × ℕ => iterate countThenWrite d.1 d.2 0)
      WordEncoding.encode WordEncoding.encode (fun _ _ _ => True) (fun _ _ => 0) := by
  realize [h]

/-- The same loop without the structural query detection leaves the loop's control work. -/
example (h : Realizes .exact countThenWrite WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0)) :
    Realizes .exact (fun d : (ℕ × ℕ) × ℕ => iterate countThenWrite d.1 d.2 0)
      WordEncoding.encode WordEncoding.encode (fun _ _ _ => True)
      (fun d _ => d.2) := by
  set_option realize.queryPaidCalls false in realize [h]
  simp

/-! ## Omega-facing goals (F1, R7, R9, L3): the projection normal form -/

/-- Two words of an argument record. -/
structure Pair where
  /-- The first word. -/
  lo : ℕ
  /-- The second word. -/
  hi : ℕ

/-- R7/L3: `proj_nf` unfolds a let-bound structure, reduces the projections of literals and
names numeric projections, so that `omega` sees one atom per field. -/
example (e : Pair) (j : ℕ) (h : e.hi + j < 10) : True := by
  let se : Pair := ⟨e.hi + 1, j⟩
  have h₁ : se.lo + se.hi < 11 := by
    proj_nf
    omega
  have h₂ : (e.lo, (se.hi, e.hi)).2.1 = j := by
    proj_nf
    rfl
  trivial

/-- R9: a `match` on a structure (as a domain by pattern matching unfolds) is reduced to named
projections; `omega` then combines it with a hypothesis about `e.hi`. -/
example (e : Pair) (h : match e with | ⟨_, b⟩ => b < 3) (h' : 1 ≤ e.hi) : e.hi + e.hi < 6 := by
  proj_nf at h ⊢
  omega

/-- The domain of a sum over a tuple environment, by pattern matching. -/
def SumFits (w : ℕ) : (ℕ × ℕ) × ℕ → Memory.State → Prop
  | ((a, _), j), _ => a + j < 2 ^ w

/-- F1/F7: the goal and the unfolded domain state the same named projections, so `omega` closes
the fit goal without destructuring the environment. -/
example : Realizes .exact (fun d : (ℕ × ℕ) × ℕ => (pure (d.1.1 + d.2) : Memory.Prog ℕ))
    WordEncoding.encode WordEncoding.encode
    (fun w d s => match d with | ((a, _), j) => a + j < 2 ^ w ∧ SumFits w d s)
    (fun _ _ => 0) := by
  realize
  unfold Fits
  omega

/-! ## Call arguments computed by a definition with an `if` (R12) -/

/-- An environment chosen by the parity of a counter, as a definition. -/
def pick (a b d : ℕ) : ℕ × ℕ := if d % 2 = 0 then (a, b) else (b, a)

/-- The definition is unfolded where it exposes a selection; the call is certified in both
branches, and the parity test leaves its definedness and fit. -/
example (m : ℕ × ℕ → Memory.Prog ℕ)
    (hm : Realizes .exact m WordEncoding.encode WordEncoding.encode (fun _ _ _ => True)
      (fun _ _ => 0)) :
    Realizes .exact (fun d : ℕ × ℕ × ℕ => m (pick d.1 d.2.1 d.2.2))
      WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 2) (fun _ _ => 0) := by
  realize [hm]
  · decide
  · exact h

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

end CslibFrontierTests.WordRAMRealizeFriction
