/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.PIR.Computational.Paillier
import CslibFrontier.Crypto.Protocols.PIR.Computational.PaillierFamily
import CslibFrontier.Crypto.Protocols.PIR.SingleServer
import CslibFrontier.Tactic.RealizePPT

/-!
# Tests for Paillier Block-Matrix Single-Server cPIR

Concrete balanced Paillier modulus `N = 5 * 7 = 35` (`p = 5`, `q = 7`, prime bit-length `3`)
witnessing:
- fixed-shape perfect correctness of `paillierBitMatrixCPIR` and `paillierBlockMatrixCPIR`
  (`5`-bit blocks, `2 ^ 5 = 32 ≤ 35`) with strictly sublinear wire length `663 < 845 = 13 * 13 * 5`
  and concrete IT-PIR separation;
- growing-family perfect correctness, explicit wire bound, and full honest-party efficiency
  (`IsEfficient`) for side length `s n = n + 1`.
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.PIR.Computational

private def paillierModulus35 : BalancedModulus.Desc :=
  ⟨(5, 7),
    { prime_fst := by decide
      prime_snd := by decide
      fst_ne_snd := by decide
      two_lt_fst := by decide
      two_lt_snd := by decide
      size_eq := by decide }⟩

/-- Fixed-shape witness (`N = 35`, `13 × 13` matrix, `5`-bit blocks): perfect correctness,
worst-case wire length `663 < 845 = 13 * 13 * 5`, and strict separation below single-server
IT-PIR communication. -/
example :
    paillierModulus35.modulus = 35 ∧
    (paillierBitMatrixCPIR (fun _ => pure paillierModulus35) 13 13).IsCorrect ∧
    (paillierBlockMatrixCPIR (fun _ => pure paillierModulus35) 13 13 5).IsCorrect ∧
    (paillierBlockMatrixCPIR (fun _ => pure paillierModulus35) 13 13 5).HasCommBound
      (fun _ => 663) ∧
    663 < 13 * 13 * 5 ∧
    (4 * 3 + 1) + (13 + 13) * (8 * 3 + 1) <
      Protocols.PIR.communication Unit Unit (Fin 13 × Fin 13 × Fin 5 → Bool) := by
  have hsup : ∀ e : BalancedModulus.Desc,
      e ∈ (ProbComp.eval (pure paillierModulus35 : ProbComp BalancedModulus.Desc)).support →
        e = paillierModulus35 := fun e he => by simpa using he
  refine ⟨by decide, isCorrect_paillierBitMatrixCPIR _ 13 13, ?_, ?_, by decide, ?_⟩
  · exact isCorrect_paillierBlockMatrixCPIR fun _ e he => by rw [hsup e he]; decide
  · have hcomm := hasCommBound_paillierBlockMatrixCPIR (gen := fun _ => pure paillierModulus35)
      (K := fun _ => 3) 13 13 5 fun _ e he => by rw [hsup e he]; decide
    exact hcomm.mono fun _ => by decide
  · have hcard : Fintype.card (Fin 13 × Fin 13 × Fin 5) = 13 * 13 * 5 := by
      simp [Fintype.card_prod, Fintype.card_fin]
    exact (paillierBlockComm_lt_dbBits (by decide)).trans_le
      (hcard ▸ (Protocols.PIR.download (Fin 13 × Fin 13 × Fin 5)).card_le_communication
        (Protocols.PIR.isCorrect_download _) (Protocols.PIR.isPrivate_download _))

/-- Growing-family witness (`N = 35`, `s n = n + 1`, `5`-bit blocks): simultaneous perfect
correctness, explicit communication bound, and full `IsEfficient` certificate. -/
example :
    let gen : ℕ → ProbComp BalancedModulus.Desc := fun _ => pure paillierModulus35
    let P := paillierBlockFamily gen (fun n => n + 1) (fun _ => 5)
    P.IsCorrect ∧ P.HasCommBound (fun n => (4 * 3 + 1) + (n + 1 + (n + 1)) * (8 * 3 + 1)) ∧
      P.IsEfficient (fun n => encFinNat ((n + 1) ^ 2))
        (fun n => encFinFn ((n + 1) ^ 2) (encFinFn 5 encBool)) (fun _ => encFinFn 5 encBool) := by
  intro gen P
  have hsupp : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, d = paillierModulus35 :=
    fun _ d hd => by simpa [gen] using hd
  have hgen : IsPPTOn encUnary BalancedModulus.encDesc gen := by
    simp only [gen]
    realize_ppt
  have hs : ComputableInPolyTime (fun n : ℕ => n + 1) encUnary encUnary := by
    realize_ppt
  refine ⟨isCorrect_paillierBlockFamily fun n d hd => by rw [hsupp n d hd]; decide,
    hasCommBound_paillierBlockFamily (K := fun _ => 3) _ _ fun n d hd => by
      rw [hsupp n d hd]; decide,
    isEfficient_paillierBlockFamily hgen hs (.const 5)⟩
