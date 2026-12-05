/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction
public import CslibFrontier.Crypto.Game.Concrete

/-!
# Concrete security notion for pseudorandom functions

Defines `Cslib.Crypto.PRFWithin`, the concrete `(Within, ε)` analog of
`Cslib.Crypto.PseudorandomFunctionOver` parameterized by an explicit adversary resource predicate
`Within : ℕ → Resource → OracleDistinguisher → Prop` via `Game.IndistinguishableWithin`,
together with its generic concrete-to-asymptotic recovery bridges
(`PRFWithin.pseudorandomFunctionOver` and `PRFWithin.pseudorandomFunction`).

Per-parameter step-and-query bounds without finite-control / description-size restrictions (such as
`Game.WithinTimeAndQueries Encoding.encBool` alone) are not used to drive asymptotic recovery
here, because fixed-parameter lookup tables can distinguish length-preserving functions in
polynomial transitions and two queries; coherent concrete instantiations supply a size- or
uniformity-aware `Within` predicate and `PolyResource` class.

## Main definitions

* `Cslib.Crypto.PRFWithin`: concrete `(Within, ε)` pseudorandom function assumption matching
  `PseudorandomFunctionOver` ([BonehShoup2023], Attack Game 4.2 and Definition 4.2, pp. 132–133).

## Main results

* `Cslib.Crypto.PRFWithin.pseudorandomFunctionOver`: generic recovery of `PseudorandomFunctionOver`
  along a caller-supplied `PolyResource` schedule predicate.
* `Cslib.Crypto.PRFWithin.pseudorandomFunction`: length-preserving specialization recovering
  `PseudorandomFunction`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Chapter 4 (Attack Game 4.2 and Definition 4.2, pp. 132–133).
-/

public section

namespace Cslib.Crypto

open Cslib.Probability
open scoped NNReal

/-- Concrete PRF security over input length `inLen` and output length `outLen` against
adversaries satisfying `Within n r`, with distinguishing advantage bounded by `ε n r`
([BonehShoup2023], Attack Game 4.2 and Definition 4.2, pp. 132–133).

Matches `PseudorandomFunctionOver` while replacing the asymptotic `Game.Indistinguishable`
condition with `Game.IndistinguishableWithin` over caller-supplied `Within` and `ε`. Like
`PseudorandomFunctionOver`, `polyTime` evaluates `family` asymptotically in polynomial time,
while `Within` and `ε` capture concrete adversary resource budgets. -/
structure PRFWithin {Resource : Type*} (inLen outLen : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool)
    (Within : ℕ → Resource → OracleDistinguisher → Prop)
    (ε : ℕ → Resource → NNReal) : Prop where
  /-- Deterministic polynomial-time evaluation of the PRF family. -/
  polyTime :
    Turing.MultiTapeTM.ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (Encoding.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits
  /-- Output-length preservation for valid input lengths. -/
  length_eq : ∀ key query, query.length = inLen key.length →
    (family key query).length = outLen key.length
  /-- Concrete PRF distinguishing advantage bound against adversaries in `Within`. -/
  secure :
    Game.IndistinguishableWithin
      (fun adversary n => (prfRealGame inLen family adversary n).eval)
      (fun adversary n => (prfIdealGame inLen outLen adversary n).eval)
      Within ε

/-- Concrete PRF security against any polynomial resource class `PolyResource` admitting every
uniform `IsOraclePPT` adversary with negligible error `ε` recovers asymptotic
`PseudorandomFunctionOver`. -/
theorem PRFWithin.pseudorandomFunctionOver {Resource : Type*} {inLen outLen : ℕ → ℕ}
    {family : List Bool → List Bool → List Bool}
    {Within : ℕ → Resource → OracleDistinguisher → Prop}
    {ε : ℕ → Resource → NNReal}
    (h : PRFWithin inLen outLen family Within ε)
    (PolyResource : (ℕ → Resource) → Prop)
    (hpoly : ∀ adversary, IsOraclePPT Encoding.encBool adversary →
      ∃ r, PolyResource r ∧ ∀ n, Within n (r n) adversary)
    (hneg : ∀ r, PolyResource r → Negligible fun n => ε n (r n)) :
    PseudorandomFunctionOver inLen outLen family :=
  ⟨h.polyTime, h.length_eq,
    Game.IndistinguishableWithin.indistinguishable PolyResource h.secure hpoly hneg⟩

/-- Length-preserving specialization of `PRFWithin.pseudorandomFunctionOver`, recovering
`PseudorandomFunction`. -/
theorem PRFWithin.pseudorandomFunction {Resource : Type*}
    {family : List Bool → List Bool → List Bool}
    {Within : ℕ → Resource → OracleDistinguisher → Prop}
    {ε : ℕ → Resource → NNReal}
    (h : PRFWithin id id family Within ε)
    (PolyResource : (ℕ → Resource) → Prop)
    (hpoly : ∀ adversary, IsOraclePPT Encoding.encBool adversary →
      ∃ r, PolyResource r ∧ ∀ n, Within n (r n) adversary)
    (hneg : ∀ r, PolyResource r → Negligible fun n => ε n (r n)) :
    PseudorandomFunction family :=
  h.pseudorandomFunctionOver PolyResource hpoly hneg

end Cslib.Crypto
