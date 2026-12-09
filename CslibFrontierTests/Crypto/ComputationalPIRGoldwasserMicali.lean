/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.PIR.Computational.GoldwasserMicali
import CslibFrontier.Crypto.Protocols.PIR.Computational.GoldwasserMicali.Asymptotics
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for Goldwasser–Micali Single-Server Computational PIR

External-module verification of `gmMatrixCPIR`, `gmRecursiveCPIR`, concrete Blum-modulus (`N = 77`)
correctness, statistical correctness, sublinear wire-communication bounds (`r = c = 36`, `d = 3,
s = 15`), and non-degenerate `O(N ^ (1 / 2))` asymptotic wire bounds (`m = 2`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ComputationalPIRGoldwasserMicali

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.PIR.Computational Cslib.Probability
  Turing.MultiTapeTM

private def blumModulus77 : ModulusDesc where
  p := 7
  q := 11
  prime_p := by norm_num
  prime_q := by norm_num
  ne_pq := by decide
  two_lt_p := by decide
  two_lt_q := by decide

private theorem isBlumModulus_77 : IsBlumModulus blumModulus77.p blumModulus77.q :=
  ⟨⟨blumModulus77.prime_p, by decide⟩, ⟨blumModulus77.prime_q, by decide⟩, blumModulus77.ne_pq⟩

private theorem size_blumModulus77 :
    blumModulus77.p.size ≤ 4 ∧ blumModulus77.q.size ≤ 4 := by
  constructor <;> exact Nat.size_le.mpr (by decide)

/-- Concrete non-vacuity witness for 2D matrix Goldwasser–Micali cPIR (`N = 77`, `r = c = 36`,
database size `1296` bits): perfect correctness under `blumKeyGen`, `1 / 2 ^ n`-statistical
correctness under `textbookKeyGen`, and strictly sublinear wire communication (`1275 < 1296`). -/
example :
    let gen : ℕ → ProbComp ModulusDesc := fun _ => pure blumModulus77
    let Pblum := gmMatrixCPIR (GoldwasserMicali.blumKeyGen gen) 36 36
    let Ptext := gmMatrixCPIR (GoldwasserMicali.textbookKeyGen gen) 36 36
    Pblum.IsCorrect ∧ Pblum.HasCommBound (fun _ => gmMatrixWireBound 36 36 4) ∧
      Ptext.IsStatCorrect (fun n => 1 / 2 ^ n) ∧
      Ptext.HasCommBound (fun _ => gmMatrixWireBound 36 36 4) ∧
      gmMatrixWireBound 36 36 4 < 36 * 36 := by
  intro gen Pblum Ptext
  have hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q := by
    intro n d hd
    simp only [gen, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd
    exact hd ▸ isBlumModulus_77
  have hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, d.p.size ≤ 4 ∧ d.q.size ≤ 4 := by
    intro n d hd
    simp only [gen, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd
    exact hd ▸ size_blumModulus77
  exact ⟨isCorrect_gmMatrixCPIR_blum hblum 36 36,
    hasCommBound_gmMatrixCPIR_blum hupper 36 36,
    isStatCorrect_gmMatrixCPIR_textbook gen 36 36,
    hasCommBound_gmMatrixCPIR_textbook hupper 36 36,
    gmMatrixWireBound_lt_sq (by decide)⟩

/-- Concrete non-vacuity witness for `d = 3` recursive Goldwasser–Micali cPIR (`N = 77`,
`s = 15`, database size `15 ^ 3 = 3375` bits): perfect correctness under `blumKeyGen`,
`1 / 2 ^ n`-statistical correctness under `textbookKeyGen`, and strictly sublinear wire
communication (`1328 < 3375`). -/
example :
    let gen : ℕ → ProbComp ModulusDesc := fun _ => pure blumModulus77
    let Pblum := gmRecursiveCPIR (GoldwasserMicali.blumKeyGen gen) 3 15
    let Ptext := gmRecursiveCPIR (GoldwasserMicali.textbookKeyGen gen) 3 15
    Pblum.IsCorrect ∧ Pblum.HasCommBound (fun _ => gmRecursiveWireBound 3 15 4) ∧
      Ptext.IsStatCorrect (fun n => 1 / 2 ^ n) ∧
      Ptext.HasCommBound (fun _ => gmRecursiveWireBound 3 15 4) ∧
      gmRecursiveWireBound 3 15 4 < 15 ^ 3 := by
  intro gen Pblum Ptext
  have hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q := by
    intro n d hd
    simp only [gen, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd
    exact hd ▸ isBlumModulus_77
  have hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, d.p.size ≤ 4 ∧ d.q.size ≤ 4 := by
    intro n d hd
    simp only [gen, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd
    exact hd ▸ size_blumModulus77
  exact ⟨isCorrect_gmRecursiveCPIR_blum hblum 3 15,
    hasCommBound_gmRecursiveCPIR_blum hupper 3 15,
    isStatCorrect_gmRecursiveCPIR_textbook gen 3 15,
    hasCommBound_gmRecursiveCPIR_textbook hupper 3 15,
    by decide⟩

/-- Non-vacuity witness for non-degenerate sublinear asymptotic `O(N ^ (1 / 2))` and eventually
sublinear communication of `gmRecursiveWireBound` with `B n = n + 1`, `m = 2` (`d = 4`). -/
example :
    (fun n => (gmRecursiveWireBound (2 * 2) (recursiveSide 2 1 n) (n + 1) : ℝ)) =O[Filter.atTop]
        (fun n => (((recursiveSide 2 1 n ^ (2 * 2) : ℕ) : ℝ)) ^ (1 / ((2 : ℕ) : ℝ))) ∧
      ∀ᶠ n in Filter.atTop,
        gmRecursiveWireBound (2 * 2) (recursiveSide 2 1 n) (n + 1) <
          recursiveSide 2 1 n ^ (2 * 2) := by
  have hB : ∀ n, n + 1 ≤ 1 * (n + 1) ^ 1 := fun n => by simp
  exact ⟨gmRecursiveWireBound_isBigO (by decide) hB,
    eventually_gmRecursiveWireBound_lt (by decide) hB⟩

end CslibFrontierTests.Crypto.ComputationalPIRGoldwasserMicali
