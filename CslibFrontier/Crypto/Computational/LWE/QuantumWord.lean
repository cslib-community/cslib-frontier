/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LWE.Basic
public import CslibFrontier.Crypto.Computational.QuantumSample
public import CslibFrontier.Crypto.Computational.QuantumWord
import CslibFrontier.Crypto.Computational.QuantumSampleBridge

/-!
# Decision LWE against strict-QPT word tests with classical advice

## Main definitions

`NonuniformQPTDecisionLWE` is a parameterized assumption for one classical sample.
The strict clock charges the entire encoded matrix and the advice. A clock polynomial
in the security parameter alone also requires polynomially bounded sample length.

## Main results

* `NonuniformQPTDecisionLWE.readOnly` bounds the advantage of a strict-QPT reader of
  a fixed efficient view of the sampled matrix.
* `NonuniformQPTDecisionLWE.toDecisionLWE` recovers uniform classical security.

Neither implication selects parameters or derives hardness from a worst-case
lattice problem.
-/

public noncomputable section

namespace Cslib.Crypto

open Protocols.UC Protocols.UC.Quantum Cslib.Probability

/-- Indistinguishability of the two encoded decision-LWE ensembles by closed
strict-QPT tests with polynomial-length classical advice. This assumption is novel
to this library. It uses the sample law of `DecisionLWE` with a different class of
tests. Each draw is a row-major binary encoding of one augmented matrix over the
power-of-two residue ring. Uniform errors mask the response vector completely,
so both ensembles coincide in that case. -/
@[expose] def NonuniformQPTDecisionLWE (n m w : ℕ → ℕ)
    (noise : ∀ k, PMF (ZMod (2 ^ w k))) : Prop :=
  NonuniformQPTIndistinguishable (LWE.realEnsemble n m w noise) (LWE.uniformEnsemble n m w)

variable {n m w : ℕ → ℕ} {noise : ∀ k, PMF (ZMod (2 ^ w k))}

/-- Reading an efficiently prepared view of one matrix, even repeatedly, gives
negligible advantage. The reader and the preprocessing each receive polynomial-length
classical advice fixed independently of the draw. -/
theorem NonuniformQPTDecisionLWE.readOnly (h : NonuniformQPTDecisionLWE n m w noise)
    {ι : Type} {Y : ℕ → Type} {port : DepWordInterface (fun k (_ : ι) => Y k)}
    {lend : ∀ _ : ℕ, ι → Empty ≃ Fin 0}
    {D : ∀ k, QEnvironmentOn (fun _ (_ : ι) => Empty) (fun _ => Y k)}
    {view : ∀ k, Matrix (Fin (m k)) (Fin (n k + 1)) (ZMod (2 ^ w k)) → Y k}
    {z : ℕ → List Bool}
    (hD : (DepQEnvironmentOn.diagonal D).IsQPT (cardS := fun _ _ => 0) port lend)
    (hz : PolynomiallyBounded (fun k => (z k).length))
    (hv : HasPolyTimeView (fun _ => Matrix.toBinary) port view) :
    Negligible fun k =>
      let test := fun M => readOnlyTest (D k) k (z k) (view k M)
      Game.advantage ((LWE.publicMatrixLaw (n k) (m k) (noise k)).bind test)
        ((PMF.uniformOfFintype _).bind test) :=
  NonuniformQPTIndistinguishable.readOnly (enc := fun _ => Matrix.toBinary)
    (p := fun k => LWE.publicMatrixLaw (n k) (m k) (noise k))
    (q := fun k => PMF.uniformOfFintype (Matrix (Fin (m k)) (Fin (n k + 1)) (ZMod (2 ^ w k))))
    h hD hz hv

/-- Word-input security also covers every uniform classical strict-PPT test. -/
theorem NonuniformQPTDecisionLWE.toDecisionLWE (h : NonuniformQPTDecisionLWE n m w noise) :
    DecisionLWE n m w noise :=
  (decisionLWE_iff_encoded n m w noise).mpr
    (NonuniformQPTIndistinguishable.toComputationallyIndistinguishable h)

end Cslib.Crypto
