/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PedersenCommitment
public import CslibFrontier.Crypto.Computational.PedersenCommitment.ProbComp
public import CslibFrontier.Crypto.Game.Concrete

/-!
# Concrete hiding bounds and conditional binding transfer steps for Pedersen commitments

Instantiates `CslibFrontier.Crypto.Game.Concrete` for Pedersen commitments
(`CslibFrontier.Crypto.Computational.PedersenCommitment` and
`CslibFrontier.Crypto.Computational.PedersenCommitment.ProbComp`, `#4088`):

**Statistical hiding** (unconditional `Game.IndistinguishableWithin`, against all adversaries):
* At any fixed non-identity key `h ≠ 0`, `2 / 2 ^ n` hiding under bounded fair-coin commitment
  sampling (`indistinguishableWithin_pedersenHidingProbForKey`), complementing the ideal-commitment
  fixed-key step `indistinguishableWithin_pedersenHidingForKey` (`0` advantage with ideal
  commitment randomness, `#6133`).
* Under `pedersenKeyDistProb`, `1 / m n + 4 / 2 ^ n` hiding when both key and commitment use bounded
  fair-coin sampling (`indistinguishableWithin_pedersenHidingProbGame`).

**Conditional computational binding transfer steps**:
* `succWithin_pedersenBindingGame_of_reduction` and
  `succWithin_pedersenBindingGame_pedersenKeyDistProb_of_reduction` are **conditional reduction
  step helpers** (`#5293`) wrapping `succProbability_pedersenBindingGame_le_discreteLogGame` and
  `succProbability_pedersenBindingGame_pedersenKeyDistProb_le` for arbitrary caller-supplied
  resource predicates `WithinBind` and `WithinDL`; they are **not** standalone concrete
  computational binding endpoints. Because `Game.SuccWithin` quantifies over a fresh adversary at
  each security parameter `n` and budget `r`, any computational instantiation of `WithinBind` and
  `WithinDL` must bound encoded machine description size (control-state count, work-tape count, and
  transition-table size, not merely halting steps; `#5285`). For uniform strict-PPT asymptotic
  binding under `DiscreteLog`, use `DiscreteLog.pedersenScheme_binding_pedersenKeyDistProb` in
  `CslibFrontier/Crypto/Computational/PedersenCommitment/ProbComp.lean`.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.indistinguishableWithin_pedersenHidingProbForKey`,
  `Cslib.Crypto.PrimeOrderGroupFamily.indistinguishableWithin_pedersenHidingProbGame`:
  unconditional concrete statistical hiding bounds under bounded fair-coin sampling.

## Ideal-sampling step

* `Cslib.Crypto.PrimeOrderGroupFamily.indistinguishableWithin_pedersenHidingForKey`:
  ideal-commitment fixed-key step (`#6133`), not the cited finite-randomness result.

## Conditional reduction steps

* `Cslib.Crypto.PrimeOrderGroupFamily.succWithin_pedersenBindingGame_of_reduction`,
  `PrimeOrderGroupFamily.succWithin_pedersenBindingGame_pedersenKeyDistProb_of_reduction`:
  Rule-2 conditional `Game.SuccWithin` binding transfer steps across `pedersenToDLAdversary`
  (`#4088`, `#5285`, `#5293`).

## References

* [T. P. Pedersen, *Non-Interactive and Information-Theoretic Secure Verifiable Secret
  Sharing*][Pedersen1991], Section 3, Theorem 3.1.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 10.6.1 (Theorem 10.4, pp. 414–415) and Exercise 20.5.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open scoped NNReal

variable (F : PrimeOrderGroupFamily)

/-! ### Statistical hiding: unconditional concrete `Game.IndistinguishableWithin` -/

/-- **Concrete `2 / 2 ^ n` hiding at a fixed non-identity key under `pedersenHidingProbForKey`**:
when commitment randomness uses bounded fair-coin sampling (`pedersenCommitProb`), every
(even computationally unbounded) adversary has advantage at most `2 / 2 ^ n`. -/
theorem indistinguishableWithin_pedersenHidingProbForKey
    (d : F.Desc) {h : F.Carrier d} (hh : h ≠ 0) :
    Game.IndistinguishableWithin
      (fun adversary n => F.pedersenHidingProbForKey ⟨d, h⟩ adversary false n)
      (fun adversary n => F.pedersenHidingProbForKey ⟨d, h⟩ adversary true n)
      (fun (_ : ℕ) (_ : Unit) (_ : Encryption.WordAdversary) => True)
      (fun n _ => 2 / 2 ^ n) :=
  fun n _ adversary _ => F.advantage_pedersenHidingProbForKey_le_of_ne_zero d hh adversary n

/-- **Concrete `1 / m + 4 / 2 ^ n` hiding bound for `pedersenHidingProbGame`**: when both key
generation and commitment randomness use bounded fair-coin sampling, every (even computationally
unbounded) adversary has advantage at most `1 / m n + 4 / 2 ^ n`. -/
theorem indistinguishableWithin_pedersenHidingProbGame
    (setup : ℕ → PMF F.Desc) {m : ℕ → ℕ}
    (hm0 : ∀ n, 0 < m n) (hm : ∀ n, ∀ d ∈ (setup n).support, m n ≤ F.order d) :
    Game.IndistinguishableWithin
      (fun adversary n => F.pedersenHidingProbGame setup adversary false n)
      (fun adversary n => F.pedersenHidingProbGame setup adversary true n)
      (fun (_ : ℕ) (_ : Unit) (_ : Encryption.WordAdversary) => True)
      (fun n _ => 1 / m n + 4 / 2 ^ n) :=
  fun n _ adversary _ =>
    F.advantage_pedersenHidingProbGame_le setup adversary n (m n) (hm0 n) (hm n)

/-! ### Ideal-sampling step -/

/-- **Ideal-commitment fixed-key step** (after [Pedersen1991], Section 3, Theorem 3.1), not the
cited finite-randomness result (`#6133`): assuming ideal `ZMod (F.order d)` commitment randomness,
at every `h ≠ 0`, every (even computationally unbounded) `Encryption.WordAdversary` has
distinguishing advantage `0` in `F.pedersenScheme.hidingForKey ⟨d, h⟩`. -/
theorem indistinguishableWithin_pedersenHidingForKey
    (d : F.Desc) {h : F.Carrier d} (hh : h ≠ 0) :
    Game.IndistinguishableWithin
      (fun adversary n => F.pedersenScheme.hidingForKey ⟨d, h⟩ adversary false n)
      (fun adversary n => F.pedersenScheme.hidingForKey ⟨d, h⟩ adversary true n)
      (fun (_ : ℕ) (_ : Unit) (_ : Encryption.WordAdversary) => True)
      (fun _ _ => 0) :=
  fun _ _ adversary _ => by
    simp [F.advantage_pedersenHidingForKey_eq_zero d hh adversary]

/-! ### Conditional binding reduction transfer steps (`Game.SuccWithin`) -/

/-- Conditional reduction step helper for Pedersen binding under `pedersenKeyDist` (a step after
[BonehShoup2023], Section 10.6.1, Theorem 10.4, pp. 414–415), **not** a standalone concrete
computational security endpoint (`#4088`, `#5293`): transfers a caller-supplied `(WithinDL, ε)`
discrete-logarithm bound across `pedersenToDLAdversary` with factor `1`, assuming `hMap`. Any
computational instantiation of `WithinBind` and `WithinDL` must bound encoded machine description
size (`#5285`). -/
theorem succWithin_pedersenBindingGame_of_reduction {BindRes DLRes : Type*}
    {setup : ℕ → PMF F.Desc}
    {WithinBind : ℕ → BindRes →
      (ℕ → List Bool → ProbComp (List Bool × (List Bool × List Bool) × (List Bool × List Bool))) →
      Prop}
    {WithinDL : ℕ → DLRes → (ℕ → F.Desc × List Bool → ProbComp (List Bool)) → Prop}
    {mapRes : ℕ → BindRes → DLRes} {ε : ℕ → DLRes → ℝ≥0}
    (hDL : Game.SuccWithin (F.discreteLogGame setup) WithinDL ε)
    (hMap : ∀ n r adversary, WithinBind n r adversary →
      WithinDL n (mapRes n r) (F.pedersenToDLAdversary adversary)) :
    Game.SuccWithin (F.pedersenScheme.bindingGame (F.pedersenKeyDist setup))
      WithinBind (fun n r => ε n (mapRes n r)) :=
  fun n r adversary hw =>
    (F.succProbability_pedersenBindingGame_le_discreteLogGame setup adversary n).trans
      (hDL n (mapRes n r) (F.pedersenToDLAdversary adversary) (hMap n r adversary hw))

/-- Conditional reduction step helper for Pedersen binding under fair-coin key generation
`pedersenKeyDistProb` (a step after [BonehShoup2023], Section 10.6.1, Theorem 10.4, pp. 414–415),
**not** a standalone concrete computational security endpoint (`#4088`, `#5293`): transfers a
caller-supplied `(WithinDL, ε)` discrete-logarithm bound across `pedersenToDLAdversary` with
additive fair-coin key-sampling error `1 / 2 ^ n`, assuming `hMap`. Any computational instantiation
of `WithinBind` and `WithinDL` must bound encoded machine description size (`#5285`). -/
theorem succWithin_pedersenBindingGame_pedersenKeyDistProb_of_reduction {BindRes DLRes : Type*}
    {setup : ℕ → PMF F.Desc}
    {WithinBind : ℕ → BindRes →
      (ℕ → List Bool → ProbComp (List Bool × (List Bool × List Bool) × (List Bool × List Bool))) →
      Prop}
    {WithinDL : ℕ → DLRes → (ℕ → F.Desc × List Bool → ProbComp (List Bool)) → Prop}
    {mapRes : ℕ → BindRes → DLRes} {ε : ℕ → DLRes → ℝ≥0}
    (hDL : Game.SuccWithin (F.discreteLogGame setup) WithinDL ε)
    (hMap : ∀ n r adversary, WithinBind n r adversary →
      WithinDL n (mapRes n r) (F.pedersenToDLAdversary adversary)) :
    Game.SuccWithin (F.pedersenScheme.bindingGame (F.pedersenKeyDistProb setup))
      WithinBind (fun n r => ε n (mapRes n r) + 1 / 2 ^ n) :=
  fun n r adversary hw =>
    (F.succProbability_pedersenBindingGame_pedersenKeyDistProb_le setup adversary n).trans
      (add_le_add (hDL n (mapRes n r) (F.pedersenToDLAdversary adversary) (hMap n r adversary hw))
        le_rfl)

end Cslib.Crypto.PrimeOrderGroupFamily
