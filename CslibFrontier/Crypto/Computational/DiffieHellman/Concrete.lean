/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Game.Concrete

/-!
# Concrete security notion and resource predicates for DDH

Defines `Cslib.Crypto.PrimeOrderGroupFamily.DDHWithin`, the concrete `(Within, ε)` analog of
`Cslib.Crypto.PrimeOrderGroupFamily.DDH` parameterized by an explicit resource predicate
`Within : ℕ → Resource → F.DDHDistinguisher → Prop` via `Game.IndistinguishableWithin`,
together with the per-word transition-step predicate `WithinDDHTime` used to express explicit TM
simulation bounds.

Per-parameter transition-step bounds without finite-control or description-size restrictions (such
as `WithinDDHTime` alone) quantify over arbitrary finite-control machines at fixed `n`, so a lookup
table achieves constant positive DDH advantage in linear time; coherent concrete instantiations
restrict finite-control / description size or restrict to uniform machine families.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.WithinDDHTime`: transition-step predicate for a
  `DDHDistinguisher` (without finite-control / description-size limits).
* `Cslib.Crypto.PrimeOrderGroupFamily.DDHWithin`: concrete `(Within, ε)` DDH assumption
  ([BonehShoup2023], Attack Game 10.6 and Definition 10.8, pp. 410–411).

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Attack Game 10.6 and Definition 10.8 (pp. 410–411).
-/

@[expose] public section

namespace Cslib.Crypto

open Cslib.Encoding Cslib.Probability

namespace PrimeOrderGroupFamily

variable (F : PrimeOrderGroupFamily)

/-- A `F.DDHDistinguisher` runs within step budget `T : ℕ → ℕ` (a function of the encoded
`DDHInput` word length) when it is realized by a multi-tape probabilistic TM halting within
`T (F.encDDHInput x).length` transitions on every `x : F.DDHInput`. This bounds only transitions,
without restricting finite-control or description size. -/
def WithinDDHTime (T : ℕ → ℕ) (distinguisher : F.DDHDistinguisher) : Prop :=
  ComputesInTimeOn F.encDDHInput Encoding.encBool
    (fun x => T (F.encDDHInput x).length)
    (fun x => distinguisher x.secParam x.groupParameters
      x.leftPublic x.rightPublic x.candidateShared)

/-- **Concrete DDH assumption** ([BonehShoup2023], Attack Game 10.6 and Definition 10.8,
pp. 410–411): every DDH distinguisher obeying caller-supplied `Within n r` has distinguishing
advantage between `ddhRealGame setup` and `ddhRandomGame setup` at most `ε n r`. Coherent
instantiations must restrict finite-control / description size or restrict to uniform machine
families rather than per-parameter transition budgets alone. -/
def DDHWithin {Resource : Type*} (setup : ℕ → PMF F.Desc)
    (Within : ℕ → Resource → F.DDHDistinguisher → Prop) (ε : ℕ → Resource → NNReal) : Prop :=
  Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup) Within ε

end PrimeOrderGroupFamily

end Cslib.Crypto
