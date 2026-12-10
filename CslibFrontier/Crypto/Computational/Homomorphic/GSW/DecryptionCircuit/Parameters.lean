/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.GSW.DecryptionCircuit
public import CslibFrontier.Crypto.Computational.Homomorphic.GSW.DepthParameters
public import CslibFrontier.Crypto.Computational.Homomorphic.Circuit
public import CslibFrontier.Computability.Circuit.Boolean.Layered.Compile
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Tactic.NatLog

/-!
# Concrete depth fit for GSW decryption

The complete raw-input decryptor and its two-copy NAND augmentation each compile to at most
`DepthParameters.depthBudget` layers, for every security parameter. This is an arithmetic budget
result; it does not assume or establish LWE hardness or circular security.

## Main results

* `Cslib.Crypto.Homomorphic.GSW.DecryptionCircuit.layers_le_depthBudget`: the actual decryptor's
  layer count fits the existing GSW parameter family.
* `Cslib.Crypto.Homomorphic.GSW.DecryptionCircuit.layers_augment_le_depthBudget`: the actual
  augmented circuit's layer count fits the same family.
-/

public section

namespace Cslib.Crypto.Homomorphic.GSW.DecryptionCircuit

open Circuits Circuits.Boolean

private theorem clog_width_le (security : ℕ) :
    Nat.clog 2 (DepthParameters.width security + 1) ≤
      15 + 2 * DepthParameters.logSize security := by
  dsimp only [DepthParameters.width]
  nat_log

private theorem clog_dimension_le (security : ℕ) :
    Nat.clog 2 (Parameters.dimension security) ≤ DepthParameters.logSize security := by
  dsimp only [Parameters.dimension, DepthParameters.logSize]
  nat_log

/-- Two microlevels per De Morgan level of the complete raw decryptor fit the budget. -/
theorem layers_le_depthBudget (security : ℕ) :
    (Layered.compile (inputWidth (Parameters.dimension security) (DepthParameters.width security))
      (circuit (Parameters.dimension security) (DepthParameters.width security)).code).1.length ≤
      DepthParameters.depthBudget security := by
  rw [Layered.length_compile, DepthParameters.depthBudget]
  have hd := depth_circuit_le (Parameters.dimension security) (DepthParameters.width security)
  have hw := clog_width_le security
  have hn := clog_dimension_le security
  have ht := DepthParameters.two_le_logSize security
  omega

/-- The NAND extension adds at most two De Morgan levels to the complete raw decryptor. -/
theorem depth_augment_le (n w : ℕ) :
    (augmentNand (circuit n w)).depth ≤
      30 + 18 * Nat.clog 2 (w + 1) + 12 * Nat.clog 2 n := by
  have hn : nandCircuit.depth ≤ 2 := by decide
  circuit_bound [augmentNand, Circuit.parallel]

/-- Two microlevels per De Morgan level, including the actual NAND augmentation, fit the budget. -/
theorem layers_augment_le_depthBudget (security : ℕ) :
    (Layered.compile
      (inputWidth (Parameters.dimension security) (DepthParameters.width security) +
        inputWidth (Parameters.dimension security) (DepthParameters.width security))
      (augmentNand
      (circuit (Parameters.dimension security) (DepthParameters.width security))).code).1.length ≤
      DepthParameters.depthBudget security := by
  rw [Layered.length_compile, DepthParameters.depthBudget]
  have hd := depth_augment_le (Parameters.dimension security) (DepthParameters.width security)
  have hw := clog_width_le security
  have hn := clog_dimension_le security
  have ht := DepthParameters.two_le_logSize security
  omega

end Cslib.Crypto.Homomorphic.GSW.DecryptionCircuit
