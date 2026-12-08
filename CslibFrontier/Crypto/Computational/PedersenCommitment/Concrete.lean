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
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds

/-!
# Concrete hiding bounds and conditional binding transfer steps for Pedersen commitments

Instantiates `CslibFrontier.Crypto.Game.Concrete` for Pedersen commitments
(`CslibFrontier.Crypto.Computational.PedersenCommitment` and
`CslibFrontier.Crypto.Computational.PedersenCommitment.ProbComp`, `#4088`):

**Statistical hiding** (unconditional `Game.IndistinguishableWithin`, against all adversaries):
* At any fixed non-identity key `h ≠ 0`, exact `0`-error hiding
  (`indistinguishableWithin_pedersenHidingForKey`) and `2 / 2 ^ n` hiding under bounded fair-coin
  commitment sampling (`indistinguishableWithin_pedersenHidingProbForKey`).
* Under `pedersenKeyDist` with group orders `≥ m n > 0`, concrete `1 / m n` hiding
  (`indistinguishableWithin_pedersenHidingGame`).
* Under `pedersenKeyDistProb`, concrete `1 / m n + 2 / 2 ^ n` hiding for `pedersenScheme.hidingGame`
  (`indistinguishableWithin_pedersenHidingGame_pedersenKeyDistProb`) and `1 / m n + 4 / 2 ^ n`
  hiding when both key and commitment use bounded fair-coin sampling
  (`indistinguishableWithin_pedersenHidingProbGame`).

**Framed-key length fit and conditional computational binding transfer steps**:
* `exists_poly_pedersenKeyLen` (via `PrimeOrderGroupFamily.exists_length_encode_le`) and
  `length_key_le_of_mem_support_pedersenKeyDistProb` bound encoded Pedersen public keys
  `F.pedersenScheme.encodeKey ⟨d, h⟩ = encProd F.encDesc encBits (d, F.encode d h)` polynomially in
  `(F.encDesc d).length`.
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

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.PedersenBindingOut`,
  `Cslib.Crypto.PrimeOrderGroupFamily.encPedersenBindingOut`: output type and nested-`encProd`
  framing for a word-level Pedersen binding adversary.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.indistinguishableWithin_pedersenHidingForKey`,
  `Cslib.Crypto.PrimeOrderGroupFamily.indistinguishableWithin_pedersenHidingProbForKey`,
  `Cslib.Crypto.PrimeOrderGroupFamily.indistinguishableWithin_pedersenHidingGame`,
  `indistinguishableWithin_pedersenHidingGame_pedersenKeyDistProb`,
  `Cslib.Crypto.PrimeOrderGroupFamily.indistinguishableWithin_pedersenHidingProbGame`:
  unconditional concrete statistical hiding bounds.
* `Cslib.Crypto.PrimeOrderGroupFamily.exists_poly_pedersenKeyLen`,
  `Cslib.Crypto.PrimeOrderGroupFamily.length_key_le_of_mem_support_pedersenKeyDistProb`: uniform
  polynomial bit-length bounds on valid encoded Pedersen keys.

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

/-- **Exact zero concrete hiding at a fixed non-identity key** ([Pedersen1991], Theorem 3.1): at
every `h ≠ 0`, every (even computationally unbounded) `Encryption.WordAdversary` has distinguishing
advantage `0` in `F.pedersenScheme.hidingForKey ⟨d, h⟩`. -/
theorem indistinguishableWithin_pedersenHidingForKey
    (d : F.Desc) {h : F.Carrier d} (hh : h ≠ 0) :
    Game.IndistinguishableWithin
      (fun adversary n => F.pedersenScheme.hidingForKey ⟨d, h⟩ adversary false n)
      (fun adversary n => F.pedersenScheme.hidingForKey ⟨d, h⟩ adversary true n)
      (fun (_ : ℕ) (_ : Unit) (_ : Encryption.WordAdversary) => True)
      (fun _ _ => 0) :=
  fun _ _ adversary _ => by
    simp [F.advantage_pedersenHidingForKey_eq_zero d hh adversary]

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

/-- **Concrete `1 / m` hiding bound under `pedersenKeyDist`**: when every supported group at
parameter `n` has order at least `m n > 0`, every (even computationally unbounded) adversary has
advantage at most `1 / m n`. -/
theorem indistinguishableWithin_pedersenHidingGame
    (setup : ℕ → PMF F.Desc) {m : ℕ → ℕ}
    (hm0 : ∀ n, 0 < m n) (hm : ∀ n, ∀ d ∈ (setup n).support, m n ≤ F.order d) :
    Game.IndistinguishableWithin
      (fun adversary n => F.pedersenScheme.hidingGame (F.pedersenKeyDist setup) adversary false n)
      (fun adversary n => F.pedersenScheme.hidingGame (F.pedersenKeyDist setup) adversary true n)
      (fun (_ : ℕ) (_ : Unit) (_ : Encryption.WordAdversary) => True)
      (fun n _ => 1 / m n) :=
  fun n _ adversary _ => F.advantage_pedersenHidingGame_le setup adversary n (m n) (hm0 n) (hm n)

/-- **Concrete `1 / m + 2 / 2 ^ n` hiding bound under `pedersenKeyDistProb`**: fair-coin key
sampling with ideal commitment randomness yields unconditional advantage at most
`1 / m n + 2 / 2 ^ n`. -/
theorem indistinguishableWithin_pedersenHidingGame_pedersenKeyDistProb
    (setup : ℕ → PMF F.Desc) {m : ℕ → ℕ}
    (hm0 : ∀ n, 0 < m n) (hm : ∀ n, ∀ d ∈ (setup n).support, m n ≤ F.order d) :
    Game.IndistinguishableWithin
      (fun adversary n =>
        F.pedersenScheme.hidingGame (F.pedersenKeyDistProb setup) adversary false n)
      (fun adversary n =>
        F.pedersenScheme.hidingGame (F.pedersenKeyDistProb setup) adversary true n)
      (fun (_ : ℕ) (_ : Unit) (_ : Encryption.WordAdversary) => True)
      (fun n _ => 1 / m n + 2 / 2 ^ n) :=
  fun n _ adversary _ =>
    F.advantage_pedersenHidingGame_pedersenKeyDistProb_le setup adversary n (m n) (hm0 n) (hm n)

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

/-! ### Output framing and game-support key-length bounds -/

/-- Output type of a word-level Pedersen binding adversary in field order
`(commitment, (m₀, o₀), (m₁, o₁))`. -/
abbrev PedersenBindingOut : Type :=
  List Bool × (List Bool × List Bool) × (List Bool × List Bool)

/-- Standard right-nested `encProd` word encoding for `PedersenBindingOut` in field order
`(c, (m₀, o₀), (m₁, o₁))`, framed as
`encProd encBits (encProd (encProd encBits encBits) (encProd encBits encBits))`
(expanding to `delimit c ++ delimit (delimit m₀ ++ o₀) ++ delimit m₁ ++ o₁`). -/
abbrev encPedersenBindingOut : PedersenBindingOut ↪ List Bool :=
  encProd encBits (encProd (encProd encBits encBits) (encProd encBits encBits))

/-- Every valid encoded Pedersen key `F.pedersenScheme.encodeKey ⟨d, h⟩` (definitionally
`encProd F.encDesc encBits (d, F.encode d h)` by `pedersenScheme_encodeKey`) has bit-length bounded
uniformly in `(F.encDesc d).length` by a polynomial independent of `h`. -/
theorem exists_poly_pedersenKeyLen :
    ∃ C D : ℕ, ∀ (d : F.Desc) (h : F.Carrier d),
      (F.pedersenScheme.encodeKey ⟨d, h⟩).length ≤ C * ((F.encDesc d).length + 1) ^ D := by
  obtain ⟨c, k, hlen⟩ := F.exists_length_encode_le
  refine ⟨c + 2, max 1 k, fun d h => ?_⟩
  have h1 : 1 ≤ (F.encDesc d).length + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hd : (F.encDesc d).length + 1 ≤ ((F.encDesc d).length + 1) ^ max 1 k :=
    Nat.le_self_pow (by omega) _
  have hh := (hlen d h).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_right h1 (le_max_right 1 k)))
  rw [pedersenScheme_encodeKey, length_encProd, encBits_apply, Nat.add_mul]
  dsimp only
  omega

/-- Whenever `descLen n` bounds `(F.encDesc d).length` on `(setup n).support`, a single polynomial
key-length budget covers every key in `discreteLogGame setup`, `bindingGame (pedersenKeyDist
setup)`, and `bindingGame (pedersenKeyDistProb setup)`. -/
theorem length_key_le_of_mem_support_pedersenKeyDistProb (setup : ℕ → PMF F.Desc)
    {descLen : ℕ → ℕ} (hdesc : ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ descLen n) :
    ∃ C D : ℕ,
      (∀ n, ∀ d ∈ (setup n).support, ∀ h : F.Carrier d,
        (encProd F.encDesc encBits (d, F.encode d h)).length ≤ C * (descLen n + 1) ^ D) ∧
      (∀ n, ∀ key ∈ (F.pedersenKeyDistProb setup n).support,
        (F.pedersenScheme.encodeKey key).length ≤ C * (descLen n + 1) ^ D) := by
  obtain ⟨C, D, hC⟩ := F.exists_poly_pedersenKeyLen
  refine ⟨C, D, fun n d hd h => ?_, fun n key hkey => ?_⟩
  · exact (hC d h).trans (Nat.mul_le_mul_left C
      (Nat.pow_le_pow_left (Nat.add_le_add_right (hdesc n d hd) 1) D))
  · simp only [pedersenKeyDistProb, pedersenKeyGenProb, PMF.monad_bind_eq_bind,
      PMF.mem_support_bind_iff, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hkey
    rcases hkey with ⟨d, hd, _, _, rfl⟩
    exact (hC d _).trans (Nat.mul_le_mul_left C
      (Nat.pow_le_pow_left (Nat.add_le_add_right (hdesc n d hd) 1) D))

/-! ### Conditional binding reduction transfer steps (`Game.SuccWithin`) -/

/-- Conditional reduction step helper for Pedersen binding under `pedersenKeyDist` (a step after
[BonehShoup2023], Section 10.6.1, Theorem 10.4, pp. 414–415), **not** a standalone concrete
computational security endpoint (`#4088`, `#5293`): transfers a caller-supplied `(WithinDL, ε)`
discrete-logarithm bound across `pedersenToDLAdversary` with factor `1`, assuming `hMap`. Any
computational instantiation of `WithinBind` and `WithinDL` must bound encoded machine description
size (`#5285`). -/
theorem succWithin_pedersenBindingGame_of_reduction {BindRes DLRes : Type*}
    {setup : ℕ → PMF F.Desc}
    {WithinBind : ℕ → BindRes → (ℕ → List Bool → ProbComp PedersenBindingOut) → Prop}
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
    {WithinBind : ℕ → BindRes → (ℕ → List Bool → ProbComp PedersenBindingOut) → Prop}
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
