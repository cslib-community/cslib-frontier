/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Tactic.RealizeRand

/-! `realize` on memory clients with private coins. -/

set_option linter.privateModule false

namespace CslibFrontierTests.WordRAMRealizeRand

open Cslib Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-- A coin over a live word. -/
example : RealizesRand .exact (fun n : ℕ => coinWord n) WordEncoding.encode WordEncoding.encode
    (fun _ _ _ => True) (fun _ _ => 0) (fun _ _ => 1) := by
  realize

/-- A coin, then a read at a computed address: the continuation is needed at every `i ≤ n`. -/
example : RealizesRand .exact
    (fun d : ℕ × ℕ => do
      let i ← coinWord d.2
      OracleComp.liftRight (Memory.read (d.1 + i)))
    WordEncoding.encode WordEncoding.encode
    (fun _ d s => d.1 + d.2 < s.frontier) (fun _ _ => 1) (fun _ _ => 1) := by
  realize
  · intro i hi
    exact hmem.fits_of_lt_frontier (by omega)
  · simp

/-- A read, then a coin over the value read and a write of it. -/
example : RealizesRand .exact
    (fun a : ℕ => do
      let n ← OracleComp.liftRight (Memory.read a)
      let c ← coinWord n
      OracleComp.liftRight (Memory.write a c))
    WordEncoding.encode WordEncoding.encode
    (fun _ a s => a < s.frontier) (fun _ _ => 2) (fun _ _ => 1) := by
  realize with history
  have _ := history
  simp [finset_sup_range_succ_const]

/-- A computed coin bound and a mapped coin. -/
example : RealizesRand .exact (fun n : ℕ => (· + 1) <$> coinWord (n + 1)) WordEncoding.encode
    WordEncoding.encode (fun w n _ => Fits w (n + 2)) (fun _ _ => 0) (fun _ _ => 1) := by
  realize
  · exact h.of_le (by omega)
  · intro i hi
    exact h.of_le (by omega)

/-- A branch: only the taken alternative draws a coin. -/
example : RealizesRand .exact (fun n : ℕ => if n = 0 then pure 0 else coinWord n)
    WordEncoding.encode WordEncoding.encode (fun _ _ _ => True) (fun _ _ => 0)
    (fun n _ => if n = 0 then 0 else 1) := by
  realize

/-- A sum of `fuel` coins in `[0, n]`. -/
def coinSum (n fuel : ℕ) : ProbOracleComp Memory.Op.Result ℕ :=
  randIterate (fun x : ℕ × ℕ => do let c ← coinWord x.1; pure (x.2 + c)) n fuel 0

example : RealizesRand .exact (fun d : ℕ × ℕ => coinSum d.1 d.2) WordEncoding.encode
    WordEncoding.encode (fun w d _ => Fits w (d.1 * d.2)) (fun d _ => d.2)
    (fun d _ => d.2) := by
  realize
  · intro j hj b s' hm i hi
    have hb := randIterate_inv (w := w) (body := fun x : ℕ × ℕ => do
        let c ← coinWord x.1
        pure (x.2 + c)) (d := d.1) (fun j b _ => b ≤ j * d.1)
      (fun j a t ha b t' hm => by
        obtain ⟨c, hc, hm⟩ := mem_support_run_coinWord_bind.mp hm
        obtain ⟨rfl, -⟩ := mem_support_run_pure.mp hm
        dsimp only at hc
        rw [Nat.succ_mul]
        omega) j 0 0 s (Nat.zero_le _) b s' hm
    refine h.of_le ?_
    have := Nat.mul_le_mul_left d.1 (Nat.succ_le_of_lt hj)
    rw [Nat.zero_add] at hb
    rw [Nat.mul_comm j, Nat.mul_succ] at *
    omega

/-- A coin, then a read at a computed address. -/
def readCoin (d : ℕ × ℕ) : ProbOracleComp Memory.Op.Result ℕ := do
  let i ← coinWord d.2
  OracleComp.liftRight (Memory.read (d.1 + i))

/-- A call of a certified randomized method, on live words and on a computed argument. -/
example (hc : RealizesRand .exact readCoin WordEncoding.encode WordEncoding.encode
      (fun _ d s => d.1 + d.2 < s.frontier) (fun _ _ => 1) (fun _ _ => 1)) :
    RealizesRand .exact (fun d : ℕ × ℕ => do
      let x ← readCoin (d.2, d.1)
      readCoin (x, d.1 + 1))
    WordEncoding.encode WordEncoding.encode
    (fun w d s => d.2 + d.1 < s.frontier ∧ Fits w (d.1 + 1) ∧
      ∀ x, x + (d.1 + 1) < s.frontier) (fun _ _ => 3) (fun _ _ => 2) := by
  realize [hc]
  · intro a s' hm
    rw [readCoin] at hm
    obtain ⟨i, -, hm⟩ := mem_support_run_coinWord_bind.mp hm
    rw [run_liftRight_eq, PMF.mem_support_pure_iff] at hm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm
    exact ⟨h.2.1, h.2.2 _⟩

/-- Two branches drawing the same coin. -/
def coinBranches : ℕ × ℕ → ProbOracleComp Memory.Op.Result ℕ
  | (a, b) => if a = 0 then do let c ← coinWord b; pure (c + 1)
    else do let c ← coinWord b; pure (c + 1)

/-- R11: the same condition in both branches stays one goal per branch, so that destructuring
the environment in each does not leave the other branch's hypothesis in the proof (a kernel
error about free variables). -/
example : RealizesRand .exact coinBranches WordEncoding.encode WordEncoding.encode
    (fun w _ _ => Fits w 1 ∧ ∀ c, Fits w (c + 1)) (fun _ _ => 0) (fun _ _ => 1) := by
  realize
  all_goals
    obtain ⟨a, b⟩ := d
    dsimp only at *
    exact fun i _ => h.2 i

end CslibFrontierTests.WordRAMRealizeRand
