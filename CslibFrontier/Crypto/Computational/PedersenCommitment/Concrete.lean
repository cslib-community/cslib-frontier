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
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.TidyNormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ExtendTapes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.OutputPrefix
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Concrete hiding and binding extraction bounds for Pedersen commitments

Instantiates `CslibFrontier.Crypto.Game.Concrete` for Pedersen commitments
(`CslibFrontier.Crypto.Computational.PedersenCommitment` and
`CslibFrontier.Crypto.Computational.PedersenCommitment.ProbComp`).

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
* General concrete-to-asymptotic statistical hiding recovery
  (`CommitmentScheme.statisticalHiding_of_concrete`).

**Computational binding extraction** (exact factor-`1` concrete reduction to `discreteLogGame` via
the certified word reduction `pedersenToDLAdversary` sharing `pedersenDLExtractPost`):
* **Shared framed key and support fit**: `discreteLogGame` and `pedersenScheme.bindingGame` pass the
  exact same framed key word `encProd F.encDesc encBits (d, F.encode d h)`
  (`encodeKey_eq_encProd`), and `exists_poly_pedersenKeyLen` proves every valid Pedersen key fits
  within a polynomial cap in `(F.encDesc d).length`, ensuring declared `keyLen` budgets cover
  supported challenges of both games (`length_key_le_of_mem_support_pedersenKeyDistProb`).
* **Explicit concrete step transfer**: `exists_pedersenToDL_timeOverhead` maps any halting step
  budget `t` in `Game.WithinTimeUpTo encPedersenBindingOut keyLen n t` to the explicit budget
  `pedersenToDLTimeBound c₁ d₁ c₂ d₂ n (keyLen n) t` in `WithinDLTimeUpTo keyLen`.
* **Finite one-sided binding transfers**: `succWithin_pedersenBindingGame_of_discreteLogWithinUpTo`
  and `succWithin_pedersenBindingGame_pedersenKeyDistProb_of_discreteLogWithinUpTo` state the
  conditional `Game.SuccWithin` transfers (clients needing `Game.IndistinguishableWithin _ (pure
  false)` can convert via `Game.indistinguishableWithin_pure_false_iff`).
* **Scope**: `WithinDLTimeUpTo` and `Game.WithinTimeUpTo` bound multi-tape PTM halting time without
  bounding installed code size (so per-`n` finite control can memorize discrete logs for fixed
  parameters). We therefore omit pointwise `WithinTimeUpTo`-to-asymptotic recovery theorems; for
  asymptotic computational binding under `DiscreteLog`, use the existing uniform strict-PPT
  theorem `DiscreteLog.pedersenScheme_binding_pedersenKeyDistProb` (`PedersenCommitment/ProbComp`).

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.PedersenBindingOut`,
  `Cslib.Crypto.PrimeOrderGroupFamily.encPedersenBindingOut`: output type and encoding of a
  word-level Pedersen binding adversary.
* `Cslib.Crypto.PrimeOrderGroupFamily.WithinDLTimeUpTo`: concrete multi-tape PTM halting-time
  predicate for discrete-logarithm adversaries up to an encoded-key cap `keyLen n`.
* `Cslib.Crypto.PrimeOrderGroupFamily.pedersenToDLTimeProfile`,
  `Cslib.Crypto.PrimeOrderGroupFamily.pedersenToDLTimeBound`: explicit polynomial TM overhead maps
  for `pedersenToDLAdversary`.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.indistinguishableWithin_pedersenHidingForKey`,
  `Cslib.Crypto.PrimeOrderGroupFamily.indistinguishableWithin_pedersenHidingProbForKey`,
  `Cslib.Crypto.PrimeOrderGroupFamily.indistinguishableWithin_pedersenHidingGame`,
  `indistinguishableWithin_pedersenHidingGame_pedersenKeyDistProb`,
  `Cslib.Crypto.PrimeOrderGroupFamily.indistinguishableWithin_pedersenHidingProbGame`,
  `Cslib.Crypto.CommitmentScheme.statisticalHiding_of_concrete`: concrete
  statistical hiding bounds and asymptotic recovery.
* `Cslib.Crypto.PrimeOrderGroupFamily.encodeKey_eq_encProd`,
  `Cslib.Crypto.PrimeOrderGroupFamily.exists_poly_pedersenKeyLen`,
  `Cslib.Crypto.PrimeOrderGroupFamily.length_key_le_of_mem_support_pedersenKeyDistProb`: framed
  key equality and game-support length fit for `keyLen`.
* `Cslib.Crypto.PrimeOrderGroupFamily.exists_pedersenToDL_timeOverhead`: explicit concrete TM
  step-bound transfer for `pedersenToDLAdversary`.
* `succWithin_pedersenBindingGame_of_discreteLogWithinUpTo`,
  `succWithin_pedersenBindingGame_pedersenKeyDistProb_of_discreteLogWithinUpTo`:
  concrete factor-`1` binding transfers to `discreteLogGame`.

## References

* [T. P. Pedersen, *Non-Interactive and Information-Theoretic Secure Verifiable Secret
  Sharing*][Pedersen1991], Section 3, Theorem 3.1.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 10.6.1 (Theorem 10.4, pp. 414–415) and Exercise 20.5.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Cslib Cslib.Probability Cslib.Crypto Turing Turing.MultiTapeTM Turing.MultiTapePTM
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

/-- **Concrete-to-asymptotic statistical hiding bridge**: any unconditional concrete
`Game.IndistinguishableWithin` bound with negligible error `ε` recovers
`CommitmentScheme.StatisticalHiding` for any `CommitmentScheme`. -/
theorem _root_.Cslib.Crypto.CommitmentScheme.statisticalHiding_of_concrete {Key : Type}
    {S : CommitmentScheme Key} {keyDist : ℕ → PMF Key} {ε : ℕ → Unit → ℝ≥0}
    (hconc : Game.IndistinguishableWithin
      (fun adversary n => S.hidingGame keyDist adversary false n)
      (fun adversary n => S.hidingGame keyDist adversary true n)
      (fun (_ : ℕ) (_ : Unit) (_ : Encryption.WordAdversary) => True) ε)
    (hneg : Negligible fun n => ε n ()) :
    S.StatisticalHiding keyDist :=
  hconc.indistinguishable (fun _ : ℕ → Unit => True)
    (fun _ _ => ⟨fun _ => (), trivial, fun _ => trivial⟩)
    (fun _ _ => hneg)

/-! ### Computational binding: concrete halting-time predicates and overhead maps -/

/-- Output type of a word-level Pedersen binding adversary: `(commitment, (m₀, o₀), (m₁, o₁))`. -/
abbrev PedersenBindingOut : Type :=
  List Bool × (List Bool × List Bool) × (List Bool × List Bool)

/-- Standard word encoding for `PedersenBindingOut`. -/
abbrev encPedersenBindingOut : PedersenBindingOut ↪ List Bool :=
  encProd encBits (encProd (encProd encBits encBits) (encProd encBits encBits))

/-- Concrete scalar halting-time predicate for a discrete-logarithm adversary on
`encProd encUnary (encProd F.encDesc encBits)`: at parameter `n`, one uniform halting fair-coin
machine runs in at most `t` steps on every encoded `(d, h)` input of length `≤ keyLen n`. -/
@[expose] def WithinDLTimeUpTo (keyLen : ℕ → ℕ) (n t : ℕ)
    (adversary : ℕ → F.Desc × List Bool → ProbComp (List Bool)) : Prop :=
  ∃ T : ℕ → ℕ → ℕ,
    (∀ m ≤ keyLen n, T n m ≤ t) ∧
    ComputesInTimeOn (encProd encUnary (encProd F.encDesc encBits)) encBits
      (fun input => T input.1 (encProd F.encDesc encBits input.2).length)
      (fun input => adversary input.1 input.2)

/-! ### Game-support framed-key fit for `keyLen` -/

/-- The binding game's encoded public key word `F.pedersenScheme.encodeKey ⟨d, h⟩` equals the
framed `(d, F.encode d h)` word passed to `pedersenToDLAdversary` and `discreteLogGame`. -/
theorem encodeKey_eq_encProd (d : F.Desc) (h : F.Carrier d) :
    F.pedersenScheme.encodeKey ⟨d, h⟩ = encProd F.encDesc encBits (d, F.encode d h) :=
  rfl

/-- Every valid encoded Pedersen key `F.pedersenScheme.encodeKey ⟨d, h⟩` (and equivalently every
DL instance word `encProd F.encDesc encBits (d, F.encode d h)`) has bit-length bounded uniformly in
`(F.encDesc d).length` by a polynomial independent of `h`. -/
theorem exists_poly_pedersenKeyLen :
    ∃ C D : ℕ, ∀ (d : F.Desc) (h : F.Carrier d),
      (F.pedersenScheme.encodeKey ⟨d, h⟩).length ≤ C * ((F.encDesc d).length + 1) ^ D := by
  obtain ⟨cg, dg, hgen⟩ := F.computableInPolyTime_generator.polyBounded_length.exists_le
  obtain ⟨co, do_, hord⟩ := F.computableInPolyTime_order.polyBounded_length.exists_le
  obtain ⟨cs, ds, hsmul⟩ := F.computableInPolyTime_smul.polyBounded_length.exists_le
  let M : ℕ := max 1 (max cg co)
  let P : ℕ := max 1 (max dg do_)
  let C : ℕ := 2 + cs * (8 * M + 4) ^ ds + 1
  let D : ℕ := max 1 (P * ds)
  refine ⟨C, D, fun d h => ?_⟩
  obtain ⟨α, rfl⟩ := F.smul_generator_surjective d h
  have henc : F.encode d (α • F.generator d) =
      F.smul (d, α.val, F.encode d (F.generator d)) := by
    simpa [ZMod.natCast_zmod_val] using (F.smul_encode d α.val (F.generator d)).symm
  have halt := Turing.MultiTapeTM.length_encNat_mono (ZMod.val_lt α).le
  have hL_ge : 1 ≤ (F.encDesc d).length + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have ho : (encNat α.val).length ≤ M * ((F.encDesc d).length + 1) ^ P :=
    halt.trans ((hord d).trans (Nat.mul_le_mul (le_trans (le_max_right _ _) (le_max_right _ _))
      (Nat.pow_le_pow_right hL_ge (le_trans (le_max_right _ _) (le_max_right _ _)))))
  have hg : (F.encode d (F.generator d)).length ≤ M * ((F.encDesc d).length + 1) ^ P :=
    (hgen d).trans (Nat.mul_le_mul (le_trans (le_max_left _ _) (le_max_right _ _))
      (Nat.pow_le_pow_right hL_ge (le_trans (le_max_left _ _) (le_max_right _ _))))
  have hpow : 1 ≤ ((F.encDesc d).length + 1) ^ P := Nat.one_le_pow _ _ hL_ge
  have hin : (encProd F.encDesc (encProd encNat encBits)
      (d, α.val, F.encode d (F.generator d))).length + 1 ≤
      (8 * M + 4) * ((F.encDesc d).length + 1) ^ P := by
    have hd_le : (F.encDesc d).length ≤ M * ((F.encDesc d).length + 1) ^ P := by
      have h1 : (F.encDesc d).length ≤ (F.encDesc d).length + 1 := Nat.le_succ _
      have h2 : (F.encDesc d).length + 1 ≤ ((F.encDesc d).length + 1) ^ P :=
        Nat.le_self_pow (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))) _
      exact h1.trans (h2.trans (Nat.le_mul_of_pos_left _ (lt_of_lt_of_le Nat.zero_lt_one
        (le_max_left _ _))))
    have hd_enc : (encProd F.encDesc (encProd encNat encBits)
        (d, α.val, F.encode d (F.generator d))).length + 1 =
        2 * (F.encDesc d).length + 2 * (encNat α.val).length +
          (F.encode d (F.generator d)).length + 3 := by
      rw [length_encProd, length_encProd, encBits_apply]
      dsimp only
      omega
    rw [hd_enc, Nat.add_mul, Nat.mul_assoc]
    omega
  have hs : (F.encode d (α • F.generator d)).length ≤
      cs * (8 * M + 4) ^ ds * ((F.encDesc d).length + 1) ^ D := by
    rw [henc]
    refine (hsmul (d, α.val, F.encode d (F.generator d))).trans ?_
    refine (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left hin ds)).trans ?_
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL_ge (le_max_right _ _))
  have hd2 : 2 * (F.encDesc d).length + 1 ≤
      (2 + 1) * ((F.encDesc d).length + 1) ^ D := by
    have hD1 : 1 ≤ D := le_max_left _ _
    have hL : (F.encDesc d).length + 1 ≤ ((F.encDesc d).length + 1) ^ D :=
      Nat.le_self_pow (Nat.ne_of_gt hD1) _
    omega
  rw [encodeKey_eq_encProd, length_encProd, encBits_apply]
  have hp : 1 ≤ ((F.encDesc d).length + 1) ^ D := Nat.one_le_pow _ _ hL_ge
  dsimp only [C]
  rw [Nat.add_mul, Nat.add_mul, one_mul]
  omega

/-- Whenever `descLen n` bounds `(F.encDesc d).length` on `(setup n).support`, the induced key
length budget covers every key in `discreteLogGame setup`, `bindingGame (pedersenKeyDist setup)`,
and `bindingGame (pedersenKeyDistProb setup)`. -/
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

/-- Explicit polynomial multi-tape TM runtime profile of `pedersenToDLAdversary`: given parameters
`(c₁, d₁)` for prepending the encoded DL input and `(c₂, d₂)` for verifying and extracting the
discrete logarithm, an adversary profile `T` yields step profile
`L ↦ 2 * s + c₂ * (s + 1) ^ d₂ + 4` where `s = c₁ * (L + 1) ^ d₁ + T L`. -/
@[expose] def pedersenToDLTimeProfile (c₁ d₁ c₂ d₂ : ℕ) (T : ℕ → ℕ) (L : ℕ) : ℕ :=
  let s := c₁ * (L + 1) ^ d₁ + T L
  2 * s + c₂ * (s + 1) ^ d₂ + 4

/-- Explicit scalar multi-tape TM step bound of `pedersenToDLAdversary` at parameter `n`, encoded
key-length bound `keyLen`, and adversary scalar step budget `t`: evaluates
`pedersenToDLTimeProfile` at total encoded input length `2 * n + keyLen + 1`. -/
@[expose] def pedersenToDLTimeBound (c₁ d₁ c₂ d₂ n keyLen t : ℕ) : ℕ :=
  pedersenToDLTimeProfile c₁ d₁ c₂ d₂ (fun _ => t) (2 * n + keyLen + 1)

/-- `pedersenToDLTimeBound` is monotone in both the encoded key-length bound and the adversary
step budget. -/
theorem pedersenToDLTimeBound_mono {c₁ d₁ c₂ d₂ n k₁ k₂ t₁ t₂ : ℕ}
    (hk : k₁ ≤ k₂) (ht : t₁ ≤ t₂) :
    pedersenToDLTimeBound c₁ d₁ c₂ d₂ n k₁ t₁ ≤ pedersenToDLTimeBound c₁ d₁ c₂ d₂ n k₂ t₂ := by
  unfold pedersenToDLTimeBound pedersenToDLTimeProfile
  dsimp only
  have hs : c₁ * (2 * n + k₁ + 1 + 1) ^ d₁ + t₁ ≤ c₁ * (2 * n + k₂ + 1 + 1) ^ d₁ + t₂ :=
    Nat.add_le_add (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left (by omega) d₁)) ht
  exact Nat.add_le_add_right
    (Nat.add_le_add (Nat.mul_le_mul_left 2 hs)
      (Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left (Nat.add_le_add_right hs 1) d₂))) 4

/-- `pedersenToDLTimeProfile` preserves polynomial boundedness. -/
theorem polynomiallyBounded_pedersenToDLTimeProfile (c₁ d₁ c₂ d₂ : ℕ) {T : ℕ → ℕ}
    (hT : PolynomiallyBounded T) :
    PolynomiallyBounded (pedersenToDLTimeProfile c₁ d₁ c₂ d₂ T) := by
  unfold pedersenToDLTimeProfile
  have hs : PolynomiallyBounded (fun L => c₁ * (L + 1) ^ d₁ + T L) :=
    ((PolynomiallyBounded.const c₁).mul ((PolynomiallyBounded.id.add (.const 1)).pow d₁)).add hT
  exact (((PolynomiallyBounded.const 2).mul hs).add
    ((PolynomiallyBounded.const c₂).mul ((hs.add (.const 1)).pow d₂))).add (.const 4)

/-- `pedersenToDLTimeBound` preserves polynomial boundedness along polynomial `keyLen` and `t`
schedules. -/
theorem polynomiallyBounded_pedersenToDLTimeBound (c₁ d₁ c₂ d₂ : ℕ) {keyLen t : ℕ → ℕ}
    (hkey : PolynomiallyBounded keyLen) (ht : PolynomiallyBounded t) :
    PolynomiallyBounded (fun n => pedersenToDLTimeBound c₁ d₁ c₂ d₂ n (keyLen n) (t n)) := by
  unfold pedersenToDLTimeBound pedersenToDLTimeProfile
  have hL : PolynomiallyBounded (fun n => 2 * n + keyLen n + 1) :=
    (((PolynomiallyBounded.const 2).mul PolynomiallyBounded.id).add hkey).add (.const 1)
  have hs : PolynomiallyBounded (fun n => c₁ * (2 * n + keyLen n + 1 + 1) ^ d₁ + t n) :=
    ((PolynomiallyBounded.const c₁).mul ((hL.add (.const 1)).pow d₁)).add ht
  exact (((PolynomiallyBounded.const 2).mul hs).add
    ((PolynomiallyBounded.const c₂).mul ((hs.add (.const 1)).pow d₂))).add (.const 4)

/-! ### Explicit TM step-bound simulation for `pedersenToDLAdversary` -/

private lemma runClosedConfigFrom_extendTapes_halted_dl {k k' : ℕ} {Symbol State : Type}
    (machine : MultiTapePTM k Symbol State) (e : Fin k ↪ Fin k') (fuel : ℕ) (inp : List Symbol)
    (hhalt : ∀ final ∈ (machine.runClosedConfigFrom fuel
      (MultiTapeMachine.initialConfig machine inp)).eval.support, final.tapes.state = none) :
    ∀ final ∈ ((machine.extendTapes e).runClosedConfigFrom fuel
      (MultiTapeMachine.initialConfig (machine.extendTapes e) inp)).eval.support,
      final.tapes.state = none := by
  intro final hmem
  have hcfg := MultiTapeMachine.initialConfig_extendTapes machine e inp
  have hrun := MultiTapeMachine.runConfigFrom_embed machine e
    (fun choices => choices <$> ProbComp.uniform Bool) (fun _ _ => rfl) Empty.elim
    (MultiTapeMachine.initialConfig machine inp) (fun _ _ => none) (fun _ => 0) fuel
  change final ∈ (ProbComp.eval (MultiTapeMachine.runConfigFrom
    (MultiTapeMachine.extendTapes machine e) (fun choices => choices <$> ProbComp.uniform Bool)
    Empty.elim fuel
    (MultiTapeMachine.initialConfig (MultiTapeMachine.extendTapes machine e) inp))).support
    at hmem
  rw [hcfg, hrun] at hmem
  simp only [ProbComp.eval_map, PMF.mem_support_map_iff] at hmem
  obtain ⟨final₀, hfinal₀, rfl⟩ := hmem
  exact hhalt final₀ hfinal₀

private lemma computesInTimeOn_pedersenPair :
    ∃ c₁ d₁ : ℕ,
      ∀ {adversary : ℕ → List Bool → ProbComp PedersenBindingOut} {tp : ℕ × List Bool → ℕ},
        ComputesInTimeOn (encProd encUnary encBits) encPedersenBindingOut tp
          (fun p => adversary p.1 p.2) →
        ComputesInTimeOn (encProd encUnary (encProd F.encDesc encBits))
          (encProd (encProd encUnary (encProd F.encDesc encBits)) encPedersenBindingOut)
          (fun a =>
            c₁ * ((encProd encUnary (encProd F.encDesc encBits) a).length + 1) ^ d₁ +
              tp (a.1, encProd F.encDesc encBits a.2))
          (fun a => (fun out => (a, out)) <$> adversary a.1 (encProd F.encDesc encBits a.2)) := by
  let encDL := encProd encUnary (encProd F.encDesc encBits)
  have hdel : ComputableInPolyTime (fun a : ℕ × F.Desc × List Bool => delimit (encDL a))
      encDL encBits :=
    ComputableInPolyTime.delimit.comp (.of_eq fun _ => rfl)
  obtain ⟨t₁, s₁, ht₁, hs₁, hcomp₁⟩ := hdel.exists_bounds
  obtain ⟨c₀, k₁, State₁, _, tm₁, htidy₁⟩ :=
    ComputableInTimeAndSpace.exists_computableTidilyInTimeAndSpace hcomp₁
  have htkPb : PolynomiallyBounded (fun m => 2 * t₁ m + 3 * s₁ m + c₀) :=
    (((PolynomiallyBounded.const 2).mul ht₁).add ((PolynomiallyBounded.const 3).mul hs₁)).add
      (.const c₀)
  obtain ⟨c₁, d₁, hle₁⟩ := polynomiallyBounded_iff_le.mp htkPb
  refine ⟨c₁, d₁, fun {adversary tp} hadv => ?_⟩
  obtain ⟨k₂, State₂, _, m₂, hm₂⟩ := hadv
  let e₁ : Fin k₁ ↪ Fin (max k₁ k₂) := Fin.castLEEmb (le_max_left k₁ k₂)
  let e₂ : Fin k₂ ↪ Fin (max k₁ k₂) := Fin.castLEEmb (le_max_right k₁ k₂)
  refine ComputesInTimeOn.mono ?_ fun a => Nat.add_le_add_right (hle₁ (encDL a).length) _
  refine ⟨max k₁ k₂, State₁ ⊕ State₂, inferInstance,
    (MultiTapePTM.ofDeterministic (tm₁.extendTapes e₁)).seq (m₂.extendTapes e₂), fun a => ?_⟩
  obtain ⟨p, hhead, hlast, hpt, _⟩ := computesTidily_iff.mp ((htidy₁ a).extendTapes e₁)
  have hprep : MultiTapeTM.runFrom (tm := tm₁.extendTapes e₁)
      ((tm₁.extendTapes e₁).initCfg (encDL a))
      (2 * t₁ (encDL a).length + 3 * s₁ (encDL a).length + c₀) =
      wordsCfg (encDL a) none (fun _ => []) (delimit (encDL a)) := by
    have h1 : p.head = (tm₁.extendTapes e₁).initCfg (encDL a) :=
      hhead.trans (Cfg.init_eq_wordsCfg _ _).symm
    have h2 : MultiTapeTM.runFrom (tm := tm₁.extendTapes e₁)
        ((tm₁.extendTapes e₁).initCfg (encDL a)) p.time =
        wordsCfg (encDL a) none (fun _ => []) (delimit (encDL a)) :=
      h1 ▸ (runPath_apply_eq_runFrom p (.last _)).symm.trans hlast
    have hhalt : (MultiTapeTM.runFrom (tm := tm₁.extendTapes e₁)
        ((tm₁.extendTapes e₁).initCfg (encDL a)) p.time).state = none := by rw [h2]; rfl
    exact (MultiTapeTM.runFrom_eq_of_halt (tm₁.extendTapes e₁) _ hpt hhalt).trans h2
  have hsrc := runClosedConfigFrom_extendTapes_halted_dl m₂ e₂
    (tp (a.1, encProd F.encDesc encBits a.2)) (encDL a)
    (hm₂ (a.1, encProd F.encDesc encBits a.2)).2
  refine ⟨?_, seq_prependOutput_halted (tm₁.extendTapes e₁) (m₂.extendTapes e₂) (encDL a) _ _ _
    hprep hsrc⟩
  have hm₂a : (ProbComp.eval (adversary a.1 (encProd F.encDesc encBits a.2))).map
      encPedersenBindingOut =
      ProbComp.eval (m₂.runClosed (tp (a.1, encProd F.encDesc encBits a.2)) (encDL a)) :=
    (hm₂ (a.1, encProd F.encDesc encBits a.2)).1
  rw [eval_seq_prependOutput (tm₁.extendTapes e₁) (m₂.extendTapes e₂) (encDL a) _ _ _ hprep hsrc,
    runClosed_extendTapes, ← hm₂a, ProbComp.eval_map, PMF.map_comp, PMF.map_comp]
  rfl

private lemma computesInTimeOn_pedersenToDL_raw :
    ∃ c₁ d₁ c₂ d₂ : ℕ,
      ∀ {adversary : ℕ → List Bool → ProbComp PedersenBindingOut} {tp : ℕ × List Bool → ℕ},
        ComputesInTimeOn (encProd encUnary encBits) encPedersenBindingOut tp
          (fun p => adversary p.1 p.2) →
        ComputesInTimeOn (encProd encUnary (encProd F.encDesc encBits)) encBits
          (fun input =>
            let L := (encProd encUnary (encProd F.encDesc encBits) input).length
            let s := c₁ * (L + 1) ^ d₁ + tp (input.1, encProd F.encDesc encBits input.2)
            2 * s + c₂ * (s + 1) ^ d₂ + 4)
          (fun input => F.pedersenToDLAdversary adversary input.1 input.2) := by
  obtain ⟨c₁, d₁, hpairPoly⟩ := F.computesInTimeOn_pedersenPair
  have hproj : ComputableInPolyTime
      (fun p : (ℕ × F.Desc × List Bool) × PedersenBindingOut => (p.1.2, p.2))
      (encProd (encProd encUnary (encProd F.encDesc encBits)) encPedersenBindingOut)
      (encProd (encProd F.encDesc encBits) encPedersenBindingOut) := by
    fun_prop
  have hpost : ComputableInPolyTime
      (fun p : (ℕ × F.Desc × List Bool) × PedersenBindingOut =>
        F.pedersenDLExtractPost p.1.2 p.2)
      (encProd (encProd encUnary (encProd F.encDesc encBits)) encPedersenBindingOut) encBits :=
    F.computableInPolyTime_pedersenDLExtractPost.comp hproj
  obtain ⟨t₂, s₂, ht₂, _, hcomp₂⟩ := hpost.exists_bounds
  obtain ⟨c₂, d₂, hle₂⟩ := polynomiallyBounded_iff_le.mp ht₂
  refine ⟨c₁, d₁, c₂, d₂, fun {adversary tp} hadv => ?_⟩
  have hpair := hpairPoly hadv
  have hmapped := hpair.map hcomp₂ fun a b hb =>
    (hle₂ _).trans (Nat.mul_le_mul_left c₂
      (Nat.pow_le_pow_left (Nat.add_le_add_right (hpair.length_le a hb) 1) d₂))
  refine hmapped.congr fun a => ?_
  simp only [pedersenToDLAdversary, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_pure, PMF.map_comp]
  rfl

/-- **Explicit scalar concrete TM step transfer for `pedersenToDLAdversary`**: constants
`(c₁, d₁, c₂, d₂)` depend only on the group family `F` and map any binding adversary satisfying
`Game.WithinTimeUpTo encPedersenBindingOut keyLen n t` to a discrete-logarithm adversary
satisfying `F.WithinDLTimeUpTo keyLen n (pedersenToDLTimeBound c₁ d₁ c₂ d₂ n (keyLen n) t)`. -/
theorem exists_pedersenToDL_timeOverhead :
    ∃ c₁ d₁ c₂ d₂ : ℕ,
      ∀ (keyLen : ℕ → ℕ) (n t : ℕ)
        (adversary : ℕ → List Bool → ProbComp PedersenBindingOut),
        Game.WithinTimeUpTo encPedersenBindingOut keyLen n t adversary →
        F.WithinDLTimeUpTo keyLen n (pedersenToDLTimeBound c₁ d₁ c₂ d₂ n (keyLen n) t)
          (F.pedersenToDLAdversary adversary) := by
  obtain ⟨c₁, d₁, c₂, d₂, hraw⟩ := F.computesInTimeOn_pedersenToDL_raw
  refine ⟨c₁, d₁, c₂, d₂, fun keyLen n t adversary ⟨T, hTle, hT⟩ => ?_⟩
  refine ⟨fun n' m' => pedersenToDLTimeBound c₁ d₁ c₂ d₂ n' m' (T n' m'),
    fun m hm => pedersenToDLTimeBound_mono hm (hTle m hm), ?_⟩
  refine (hraw hT.on).mono fun input => ?_
  have hlen : (encProd encUnary (encProd F.encDesc encBits) input).length =
      2 * input.1 + (encProd F.encDesc encBits input.2).length + 1 := by
    rw [length_encProd, encUnary_apply, List.length_replicate]
    omega
  simp only [pedersenToDLTimeBound, pedersenToDLTimeProfile, hlen, le_rfl]

/-! ### Concrete binding reductions (`Game.SuccWithin`) -/

/-- **Concrete factor-`1` binding reduction under `pedersenKeyDist` (`WithinDLTimeUpTo`)**:
when `keyLen n` covers every encoded Pedersen key in `pedersenKeyDist setup` and `discreteLogGame
setup` (which share the exact framed key `encProd F.encDesc encBits (d, F.encode d h)`), concrete
`WithinDLTimeUpTo` DL hardness implies concrete `Game.WithinTimeUpTo` binding security with exact
factor-`1` loss and explicit overhead `pedersenToDLTimeBound c₁ d₁ c₂ d₂ n (keyLen n) t`. Clients
needing `Game.IndistinguishableWithin` can convert via
`Game.indistinguishableWithin_pure_false_iff`.
Note: `WithinDLTimeUpTo` bounds halting steps without bounding installed code size. -/
theorem succWithin_pedersenBindingGame_of_discreteLogWithinUpTo
    {setup : ℕ → PMF F.Desc} {keyLen : ℕ → ℕ}
    (_hkey : ∀ n, ∀ d ∈ (setup n).support, ∀ h : F.Carrier d,
      (F.pedersenScheme.encodeKey ⟨d, h⟩).length ≤ keyLen n)
    {ε : ℕ → ℕ → ℝ≥0}
    (hDL : Game.SuccWithin (F.discreteLogGame setup) (F.WithinDLTimeUpTo keyLen) ε) :
    ∃ c₁ d₁ c₂ d₂ : ℕ,
      Game.SuccWithin (F.pedersenScheme.bindingGame (F.pedersenKeyDist setup))
        (Game.WithinTimeUpTo encPedersenBindingOut keyLen)
        (fun n t => ε n (pedersenToDLTimeBound c₁ d₁ c₂ d₂ n (keyLen n) t)) := by
  obtain ⟨c₁, d₁, c₂, d₂, htime⟩ := F.exists_pedersenToDL_timeOverhead
  refine ⟨c₁, d₁, c₂, d₂, ?_⟩
  simpa only [one_mul, add_zero] using
    hDL.of_reduction F.pedersenToDLAdversary
      (fun n t => pedersenToDLTimeBound c₁ d₁ c₂ d₂ n (keyLen n) t)
      (fun _ _ => 1) (fun _ _ => 0)
      (fun n t adversary hw => htime keyLen n t adversary hw)
      (fun n _ adversary _ => by
        simpa using F.succProbability_pedersenBindingGame_le_discreteLogGame setup adversary n)

/-- **Concrete factor-`1` binding reduction under `pedersenKeyDistProb` (`WithinDLTimeUpTo`)**:
when `keyLen n` covers every supported framed key word `F.pedersenScheme.encodeKey ⟨d, h⟩`,
concrete `WithinDLTimeUpTo` DL hardness implies concrete binding security for `F.pedersenScheme`
under `F.pedersenKeyDistProb setup`, with exact loss
`ε n (pedersenToDLTimeBound c₁ d₁ c₂ d₂ n (keyLen n) t) + 1 / 2 ^ n`. Clients needing
`Game.IndistinguishableWithin` can convert via `Game.indistinguishableWithin_pure_false_iff`. -/
theorem succWithin_pedersenBindingGame_pedersenKeyDistProb_of_discreteLogWithinUpTo
    {setup : ℕ → PMF F.Desc} {keyLen : ℕ → ℕ}
    (_hkey : ∀ n, ∀ key ∈ (F.pedersenKeyDistProb setup n).support,
      (F.pedersenScheme.encodeKey key).length ≤ keyLen n)
    {ε : ℕ → ℕ → ℝ≥0}
    (hDL : Game.SuccWithin (F.discreteLogGame setup) (F.WithinDLTimeUpTo keyLen) ε) :
    ∃ c₁ d₁ c₂ d₂ : ℕ,
      Game.SuccWithin (F.pedersenScheme.bindingGame (F.pedersenKeyDistProb setup))
        (Game.WithinTimeUpTo encPedersenBindingOut keyLen)
        (fun n t => ε n (pedersenToDLTimeBound c₁ d₁ c₂ d₂ n (keyLen n) t) + 1 / 2 ^ n) := by
  obtain ⟨c₁, d₁, c₂, d₂, htime⟩ := F.exists_pedersenToDL_timeOverhead
  refine ⟨c₁, d₁, c₂, d₂, ?_⟩
  simpa only [one_mul] using
    hDL.of_reduction F.pedersenToDLAdversary
      (fun n t => pedersenToDLTimeBound c₁ d₁ c₂ d₂ n (keyLen n) t)
      (fun _ _ => 1) (fun n _ => 1 / 2 ^ n)
      (fun n t adversary hw => htime keyLen n t adversary hw)
      (fun n _ adversary _ => by
        simpa using
          F.succProbability_pedersenBindingGame_pedersenKeyDistProb_le setup adversary n)

end Cslib.Crypto.PrimeOrderGroupFamily
