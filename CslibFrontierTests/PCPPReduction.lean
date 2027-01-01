/-
Copyright (c) 2027 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PCP.PCPPReduction
import CslibFrontier.Computability.PCP.PCPPReduction.LongCode

/-!
# External-client tests for PCPP reductions (O'Donnell Def. 7.17, Thm. 7.18, Ex. 7.12)

Checks concrete evaluations of `toThreeORPCPP` and `longCodePCPPDesc`, exact-3-OR predicate
invariants, and the packaged `PCPPReduction` interfaces `longCodePCPPReduction` and
`longCodeThreeORPCPPReduction`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.PCPPReduction

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.PCP

/-! ### Concrete 3-OR query reduction checks (Exercise 7.12) -/

private def sampleCheck4 : PCPPCheck :=
  ⟨[0, 1, 2, 3],
    (List.range 16).map fun k =>
      k.testBit 0 ^^ k.testBit 1 ^^ k.testBit 2 ^^ k.testBit 3⟩

private def sampleDesc4 : PCPPDesc :=
  ⟨4, 0, 4, [sampleCheck4]⟩

example : (toThreeORPCPP sampleDesc4).arity = 3 := by decide
example : (toThreeORPCPP sampleDesc4).numInputs = 4 := by decide
example : (toThreeORPCPP sampleDesc4).proofLen = 16 := by decide
example : (toThreeORPCPP sampleDesc4).checks.length = 32 := by decide
example : (toThreeORPCPP sampleDesc4).checks.all (fun chk => chk.queries.length == 3) = true := by
  decide

example : (toThreeORPCPP sampleDesc4).AllThreeOR :=
  allThreeOR_toThreeORPCPP sampleDesc4

example : (toThreeORPCPP sampleDesc4).proofLen ≤
    sampleDesc4.proofLen +
      sampleDesc4.arity * 2 ^ sampleDesc4.arity * sampleDesc4.checks.length := by
  have hwf : sampleDesc4.WellFormed := by
    refine ⟨by decide, fun chk hchk => ?_⟩
    rw [List.mem_singleton.mp hchk]
    refine ⟨by decide, fun p hp => ?_, by decide⟩
    simp only [sampleCheck4, sampleDesc4, List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
    rcases hp with rfl | rfl | rfl | rfl <;> omega
  exact proofLen_toThreeORPCPP_le hwf

/-! ### Theorem 7.18 and Exercise 7.12 packaged reductions -/

noncomputable example : PCPPReduction 3 (fun c => 2 ^ (2 ^ c.1)) (1 / 1000) :=
  longCodePCPPReduction

example (c : Σ n, Circuit signature n 1) :
    (longCodePCPPReduction.reduce c).numInputs = c.1 ∧
    (longCodePCPPReduction.reduce c).arity = 3 ∧
    (longCodePCPPReduction.reduce c).proofLen ≤ 2 ^ (2 ^ c.1) :=
  ⟨longCodePCPPReduction.numInputs_eq c, longCodePCPPReduction.arity_eq c,
    longCodePCPPReduction.proofLen_le c⟩

example (c : Σ n, Circuit signature n 1) :
    (longCodePCPPDesc c).numInputs = c.1 ∧
    (longCodePCPPDesc c).arity = 3 ∧
    (longCodePCPPDesc c).proofLen = 2 ^ (2 ^ c.1) :=
  ⟨numInputs_longCodePCPPDesc c, arity_longCodePCPPDesc c, proofLen_longCodePCPPDesc c⟩

example (c : Σ n, Circuit signature n 1) :
    (longCodeThreeORPCPPReduction.reduce c).AllThreeOR :=
  longCodeThreeORPCPPReduction_allThreeOR c

example (r : ℕ) (hr : 1 ≤ r) (ℓ : (Σ n, Circuit signature n 1) → ℕ) (lam : ℝ)
    (R : PCPPReduction r ℓ lam) (c : Σ n, Circuit signature n 1) :
    ((R.toThreeOR hr).reduce c).AllThreeOR :=
  R.toThreeOR_allThreeOR hr c

end CslibFrontierTests.PCPPReduction
