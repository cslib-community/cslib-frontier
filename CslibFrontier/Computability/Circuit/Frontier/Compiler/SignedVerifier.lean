/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.SignedVerifier
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Open
import CslibFrontier.Computability.Circuit.Frontier.Compiler.OpenBitNetwork
import CslibFrontier.Computability.Circuit.InnerSize
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Compiling signed path counts to trivalent networks

A single copy of a two-output Boolean verifier selects the positive or negative output on
request. Closing its private inputs sums over all guesses and weights just the sign bit.
This gives a trivalent network of linear volume for the signed computation tensor used in
[OpenAI2026HamiltonianPermanent, §12.1].

## Main results

* `exists_signedPathCount_network` compiles a two-output verifier at volume at most
  `2 * (ℓ + g) + 8 * c.size + 31`, for `ℓ` public inputs and `g` private guesses.
-/

namespace Cslib.Circuits.Frontier.Compiler

open Boolean

/-- The signed path count has an exact trivalent network over any commutative ring. The
volume charges both public and private input bits and one copy of the verifier gates. -/
public theorem exists_signedPathCount_network (R : Type) [CommRing R] {ℓ g : ℕ}
    (c : Circuit (fullSignature 2 Bool) (ℓ + g) 2) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
      (N : OpenBitNetwork R (Fin ℓ) V E), N.Trivalent ∧
        N.volume ≤ 2 * (ℓ + g) + 8 * c.size + 31 ∧
        ∀ x, N.contraction x = signedPathCount R c x := by
  classical
  obtain ⟨V, E, _, _, _, M, hM, hvol, hc⟩ :=
    exists_trivalent_openBitNetwork (requestedSignCircuit c) fullInterpretation R
      (requestedSignCircuit c).fanInAtMost_fullSignature
  let wt (i : Fin (g + 1)) (b : Bool) : R :=
    if i = Fin.last g then (if b then -1 else 1) else 1
  refine ⟨V, E, inferInstance, inferInstance, inferInstance, M.cap finSumFinEquiv wt,
    hM.cap _ _, (M.volume_cap_le _ _).trans ?_, fun x => ?_⟩
  · rw [size_requestedSignCircuit] at hvol
    lia
  · rw [M.contraction_cap, signedPathCount_eq_sum_requestedSign]
    apply Finset.sum_congr (by ext; simp)
    intro y _
    rw [hc, (finSumFinEquiv.comp_symm_eq (Fin.append x y) (Sum.elim x y)).2
      Fin.append_comp_sumElim.symm]
    simp [wt]

end Cslib.Circuits.Frontier.Compiler
