/-
Copyright (c) 2026 Bo Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Peng
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ProgrammablePRF.Basic

/-!
# Key-size bounds of programmable PRFs

The performance bullets of Section 5 of Ghoshal, Zhou, Shi and Peng [GhoshalZhouShiPeng2025]
bound the size of a normal (master) key and of a programmed key. Here a key's size is the length of
its encoding, the same encoding under which `Cslib.Crypto.ProgrammablePRF.IsPPT` certifies the
algorithms, and the bounds are explicit functions of the security parameter that hold for every
key the algorithms can output.

## Main definitions

* `Cslib.Crypto.ProgrammablePRF.KeySizeBounded`: every master key in the support of `gen n` has
  encoded length at most `masterBound n`, and every programmed key `sk` such that `some sk` is in
  the support of `prog n msk x v`, for such a master key, a valid point `x` and a value `v` of
  `outLen n` bits, has encoded length at most `progBound n`. A failure `none` carries no key.

## Main results

* `Cslib.Crypto.ProgrammablePRF.KeySizeBounded.programmed_of_family`: for a family that preserves
  length, the bound covers every programmed key of the real privacy experiment, since the value
  `f_i(Eval(msk, x))` has `outLen n` bits.

Section 4.1 of the paper puts no size condition on keys, and without one its definitions are met
on domains of polynomial size by a truth table (see the module docstring of
`CslibFrontier.Crypto.Computational.ProgrammablePRF.Basic`); the constructions of Section 5 are
interesting for their short programmed keys. Running times are not bounded here; the library
states only that the algorithms are strict PPT (`Cslib.Crypto.ProgrammablePRF.IsPPT`).

## References

* [A. Ghoshal, M. Zhou, E. Shi, B. Peng, *Pseudorandom Functions with Weak Programming Privacy and
  Applications to Private Information Retrieval*][GhoshalZhouShiPeng2025], Sections 4.1, 5.1 and
  5.2: the syntax, and the key-size bullets of Figure 2 on GGM, Theorem 5.3 and Corollary 5.4.
-/

public section

namespace Cslib.Crypto.ProgrammablePRF

open Probability

variable {MasterKey ProgKey : Type}

/-- **Key-size bounds** of a programmable PRF under the encodings `encMasterKey` and `encProgKey`
(the "normal key" and "programmed key" bullets of [GhoshalZhouShiPeng2025], Section 5): at every
security parameter `n`, every master key that `gen n` can output has encoded length at most
`masterBound n`, and every programmed key that `prog n msk x v` can return (as `some sk`), for
such a master key `msk`, a valid point `x` and a value `v` of `outLen n` bits, has encoded length
at most `progBound n`. -/
structure KeySizeBounded (encMasterKey : MasterKey ↪ List Bool) (encProgKey : ProgKey ↪ List Bool)
    (P : ProgrammablePRF MasterKey ProgKey) (masterBound progBound : ℕ → ℕ) : Prop where
  /-- Every master key that `gen n` can output has encoded length at most `masterBound n`. -/
  master : ∀ n, ∀ msk ∈ (ProbComp.eval (P.gen n)).support,
    (encMasterKey msk).length ≤ masterBound n
  /-- Every programmed key that `prog n msk x v` can return, for a master key that `gen n` can
  output, a valid point `x` and a value `v` of `outLen n` bits, has encoded length at most
  `progBound n`. -/
  programmed : ∀ n, ∀ msk ∈ (ProbComp.eval (P.gen n)).support, ∀ x v, P.valid n x = true →
    v.length = P.outLen n → ∀ sk, some sk ∈ (ProbComp.eval (P.prog n msk x v)).support →
      (encProgKey sk).length ≤ progBound n

/-- **The key-size bound covers the real privacy experiment.** For a family `F` that preserves
length, every programmed key that `progPrivRealGame` can hand to the adversary has encoded length
at most `progBound n`: the value `v ← f_i(Eval(msk, x))` has `outLen n` bits, because evaluation
does (`ProgrammablePRF.eval_length`) and `F` preserves it. -/
theorem KeySizeBounded.programmed_of_family {encMasterKey : MasterKey ↪ List Bool}
    {encProgKey : ProgKey ↪ List Bool} {P : ProgrammablePRF MasterKey ProgKey}
    {masterBound progBound : ℕ → ℕ}
    (h : P.KeySizeBounded encMasterKey encProgKey masterBound progBound) {Index : Type}
    {F : FunctionFamily Index} (hF : F.PreservesLength P.outLen) {n : ℕ} {msk : MasterKey}
    (hmsk : msk ∈ (ProbComp.eval (P.gen n)).support) {x : List Bool} (hx : P.valid n x = true)
    {i : Index} {v : List Bool} (hv : v ∈ (ProbComp.eval (F.apply n i (P.eval n msk x))).support)
    {sk : ProgKey} (hsk : some sk ∈ (ProbComp.eval (P.prog n msk x v)).support) :
    (encProgKey sk).length ≤ progBound n :=
  h.programmed n msk hmsk x v hx (hF n i _ (P.eval_length n msk hmsk x hx) v hv) sk hsk

end Cslib.Crypto.ProgrammablePRF
