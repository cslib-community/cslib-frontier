/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Composed.HybridCert
public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Composed.Simulator
public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Composed.SimulatorCert
public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Composed.Realize

/-!
# Plain-model multi-session signatures via computational UC composition

Public barrel re-exporting the end-to-end computational UC composition chaining
`UCSignature.Realize` (`sig_dummy_witness`) with `JointStateSignature.Realize` (`jucSigProtocol`)
via `Computational.oneChildWitness` and `Computational.EmulatesOn.trans`. The composed protocol
`jucSigPlainProtocol m S := compose (jucSigHybrid m) (sigProtocol S)` realizes
`(fsig.multiSession (Fin m)).toProtocol` in the plain model (zero ideal subroutines in the real
endpoint) for every fixed `m ≥ 1`, every `WordSignatureScheme S` satisfying `S.EUFCMA` (with no
assumptions on `S` beyond the fields of `WordSignatureScheme` and `S.EUFCMA`), and all four static
corruption sets `C : Finset (Fin 2)`.

## Submodule layout

* `Composed.HybridCert`: public ports (`JucPlainRoutedQ`, `JucPlainRoutedR`,
  `jucSigPlainProtocol`, `jucSigPlainNetPort`), adversary admissibility
  (`JucSigPlainAdversaryAdmissible`, `jucSigPlainAdversaryAdmissible_dummy`), reusable reply
  induction (`repliesFitOn_of_inv`), `jucSigHybrid_isPPT`, and unconditional
  `jucSigHybrid_parentCap`.
* `Composed.Simulator`: lifted child simulator PPT (`compSim_hybridSim_sigSim_isPPT`), explicit
  plain-model simulator `jucSigPlainDummySim`, and exact execution-law equality
  (`eval_exec_compSim_plainDummySim_eq`).
* `Composed.SimulatorCert`: private unary amortized potential and codec, local strict-PPT
  certificates (`isPPT_jucSigPlainDummySim`, `isPPT_compSim_plainDummySim`), and private
  budget-local steady composition.
* `Composed.Realize`: `jucSigPlainSource`, `jucSigPlain_emulatesOn_admissible_of_eufcma`, and
  `jucSigPlain_dummy_witness` (with intermediate middle-profile plumbing kept `private`).

## Scope, quantifier order, and PPT boundaries

* **Quantifier order**: `∀ A, Eligible A → ∃ T, Witness ... A T` — one simulator `T` per eligible
  adversary `A`, uniformly over all `C : Finset (Fin 2)`, admitted testers `Z`, and strict-PPT
  auxiliary-input samplers `draw`.
* **Local vs global bounds**: simulator certificates bound lowered steps with reply prefix and
  encoded starting state (paying inner calls from the outer adversary's request budget). They do
  not establish an unconditional raw ideal-side `ReplyCap`, a whole-closed-execution `IsPPT`
  theorem, or `jucSigPlainProtocol.IsPPT`.
* **Sealed-key boundary (`0 ∈ C`)**: inherited from `sigProtocol S` (`sigResource S`); a corrupted
  signer acts only through its party inputs and neither learns `sk` nor chooses `pk`.
* **Model boundary**: fixed `m ≥ 1` sessions, two parties, static corruption, pulled messages, and
  strict polynomial time on binary word ports (#8377, #5293, #6043), not the ITM model of
  [Canetti2020] or [CanettiRabin2003].

## References

* [R. Canetti and T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003]
* [R. Canetti, *Universally Composable Signature, Certification, and Authentication*][Canetti2004]
* [R. Canetti, *Universally Composable Security*][Canetti2020]
-/
