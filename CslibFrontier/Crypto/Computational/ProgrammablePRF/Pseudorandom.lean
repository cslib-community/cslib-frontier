/-
Copyright (c) 2026 Bo Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Peng
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ProgrammablePRF.Basic
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.Domain

/-!
# Pseudorandomness of programmable PRFs

A privately programmable PRF is in particular a PRF ([GhoshalZhouShiPeng2025], Section 4.1):
evaluation under a master key from `gen` is indistinguishable from a random function on the valid
points.

## Main definitions

* `Cslib.Crypto.ProgrammablePRF.prfRealGame`: the real experiment, an adaptive oracle test
  querying `eval` under a fresh master key.
* `Cslib.Crypto.ProgrammablePRF.Pseudorandom`: every uniform oracle-PPT test distinguishes the
  real experiment from the library's domain-restricted ideal experiment `prfIdealGameOn` with
  negligible advantage.

## Deviations from Section 4.1

* **Uniform adversaries.** The tests are uniform oracle-PPT machines (`IsOraclePPT`), as everywhere
  in this library, where the paper's adversaries are non-uniform PPT.
* **Invalid queries.** Both experiments answer a word outside `valid n` with `[]`, so the oracle
  is a function on the valid points, as in the library's `prfIdealGameOn`.

## References

* [A. Ghoshal, M. Zhou, E. Shi, B. Peng, *Pseudorandom Functions with Weak Programming Privacy and
  Applications to Private Information Retrieval*][GhoshalZhouShiPeng2025], Section 4.1.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Attack Game 4.2.
-/

@[expose] public section

namespace Cslib.Crypto

namespace ProgrammablePRF

open Probability Turing.MultiTapeTM

variable {MasterKey ProgKey : Type}

/-- Real pseudorandomness experiment of a programmable PRF: sample a master key with `gen`; the
adversary's oracle answers a valid point `x` with `eval msk x` and any other word with `[]`. -/
noncomputable def prfRealGame (P : ProgrammablePRF MasterKey ProgKey)
    (adversary : OracleDistinguisher) (n : ℕ) : ProbComp Bool := do
  let msk ← P.gen n
  (adversary n []).run fun request =>
    pure (if P.valid n request.2 then P.eval n msk request.2 else [])

/-- **Pseudorandomness** of a programmable PRF ([GhoshalZhouShiPeng2025], Section 4.1: a PPPRF is
a PRF): every uniform oracle-PPT test distinguishes `prfRealGame` from `prfIdealGameOn P.valid
P.outLen` (consistent uniform `outLen n`-bit answers on valid points, `[]` elsewhere) with
negligible advantage. -/
def Pseudorandom (P : ProgrammablePRF MasterKey ProgKey) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (P.prfRealGame adversary n))
    (fun adversary n => ProbComp.eval (prfIdealGameOn P.valid P.outLen adversary n))
    (IsOraclePPT encBool)

end ProgrammablePRF

end Cslib.Crypto
