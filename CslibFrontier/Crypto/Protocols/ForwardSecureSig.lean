/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.PMF
import CslibFrontier.Probability.PMF.Uniform

/-!
# Forward-secure key-evolving signatures: Bellare–Miner algebraic and finite-PMF core

This module formalizes the fixed-group algebraic and finite-`PMF` core of key-evolving
forward-secure signature and identification schemes following Bellare and Miner (CRYPTO 1999) and
the general key-evolving framework of Itkis and Reyzin (CRYPTO 2001).

A `KeyEvolvingScheme` models deterministic period-indexed key updates `update : ℕ → SK → SK` across
valid periods `0, …, maxPeriod`, explicit-coin signing `sign`, and verification `verify`. Iterating
`update` gives `KeyEvolvingScheme.evolve`: compromising a period-`t` key deterministically derives
every future period key (`KeyEvolvingScheme.evolve_add`, `KeyEvolvingScheme.evolve_evolve_sub`).

In the Bellare–Miner iterated-squaring instantiation (`BellareMiner.scheme`) over a monoid or
commutative group `G` with `T := maxPeriod` and `k` parallel Fiat–Shamir rounds:

* From an initial secret `s₀`, the period-`t` key is `s₀ ^ (2 ^ t)` (`BellareMiner.evolve_eq`),
  the public key is `pubKey T s₀ = s₀ ^ (2 ^ (T + 1))`, and for `0 ≤ t ≤ T` the period-`t` key
  satisfies `sk_t ^ (2 ^ (T + 1 - t)) = pubKey T s₀` (`BellareMiner.root_invariant`).
* Any period-`t` root `w` evolves forward to valid roots for all `t' ∈ [t, T]`
  (`BellareMiner.forward_root_invariant`) and produces verifying signatures
  (`BellareMiner.verify_sign_of_root`, `BellareMiner.scheme_complete`).
* For a fixed commitment and two distinct challenge vectors `c₁ ≠ c₂ : Fin k → Bool`, dividing
  the differing coordinate responses extracts an exact `2 ^ (T + 1 - t)`-th root of `pk`
  (`BellareMiner.extractRoot`, `BellareMiner.pow_extractRoot_of_accepts`) without coprimality or
  Shamir's trick. Consequently, if `pk` has no `2 ^ (T + 1 - t)`-th root, any cheating prover is
  accepted with probability at most `2 ^ (-k)` (`BellareMiner.toOuterMeasure_accepts_le`).
* Whenever two distinct keys collide after `Δ` squaring steps, the quotient chain yields a
  step `j < Δ` whose element is a nontrivial square root of `1`
  (`BellareMiner.exists_nontrivial_sqrt_one_of_evolve_eq`).
* For finite `[CommGroup G]`, the period-`t` simulator `BellareMiner.simTranscript` outputs
  accepting transcripts (`BellareMiner.simTranscript_accepts`) distributed identically to honest
  transcripts `BellareMiner.honestTranscript` whenever `sk ^ (2 ^ (T + 1 - t)) = pk`
  (`BellareMiner.simTranscript_eq_honestTranscript`).

## Main definitions

* `Cslib.Crypto.Protocols.ForwardSecureSig.KeyEvolvingScheme`,
  `Cslib.Crypto.Protocols.ForwardSecureSig.KeyEvolvingScheme.evolve`: generic key-evolving
  signature syntax and iterated period updates.
* `Cslib.Crypto.Protocols.ForwardSecureSig.BellareMiner.Signature`,
  `Cslib.Crypto.Protocols.ForwardSecureSig.BellareMiner.pubKey`,
  `Cslib.Crypto.Protocols.ForwardSecureSig.BellareMiner.Accepts`,
  `Cslib.Crypto.Protocols.ForwardSecureSig.BellareMiner.scheme`: Bellare–Miner squaring key
  evolution, period-`t` verification predicate, and `KeyEvolvingScheme` instantiation.
* `Cslib.Crypto.Protocols.ForwardSecureSig.BellareMiner.extractRoot`: explicit constructive root
  extractor from two distinct challenge vectors.
* `Cslib.Crypto.Protocols.ForwardSecureSig.BellareMiner.honestTranscript`,
  `Cslib.Crypto.Protocols.ForwardSecureSig.BellareMiner.simTranscript`: honest and simulated
  period-`t` transcript distributions.

## Main results

All theorems below are fixed-group exact statements (no asymptotic security claim):

* `Cslib.Crypto.Protocols.ForwardSecureSig.KeyEvolvingScheme.evolve_add`,
  `Cslib.Crypto.Protocols.ForwardSecureSig.KeyEvolvingScheme.evolve_evolve_sub`: composition of
  key updates and forward-compromise key derivation.
* `Cslib.Crypto.Protocols.ForwardSecureSig.BellareMiner.evolve_eq`,
  `Cslib.Crypto.Protocols.ForwardSecureSig.BellareMiner.root_invariant`,
  `Cslib.Crypto.Protocols.ForwardSecureSig.BellareMiner.forward_root_invariant`: squaring-chain
  exponent formula and period-`t` root invariants.
* `Cslib.Crypto.Protocols.ForwardSecureSig.BellareMiner.verify_sign_of_root`,
  `Cslib.Crypto.Protocols.ForwardSecureSig.BellareMiner.scheme_complete`: completeness for any
  period-`t` root and for keys evolved from `s₀`.
* `Cslib.Crypto.Protocols.ForwardSecureSig.BellareMiner.pow_extractRoot_of_accepts`,
  `Cslib.Crypto.Protocols.ForwardSecureSig.BellareMiner.toOuterMeasure_accepts_le`: two-fork
  root extraction and `2 ^ (-k)` false-statement soundness error.
* `Cslib.Crypto.Protocols.ForwardSecureSig.BellareMiner.exists_nontrivial_sqrt_one_of_evolve_eq`:
  colliding pre-compromise keys expose a nontrivial square root of `1`.
* `Cslib.Crypto.Protocols.ForwardSecureSig.BellareMiner.simTranscript_accepts`,
  `Cslib.Crypto.Protocols.ForwardSecureSig.BellareMiner.simTranscript_eq_honestTranscript`:
  per-period honest-verifier zero knowledge at the exact `PMF` level.

## Scope

Everything here operates in a fixed group or monoid `G` with fixed period bound `T` and round count
`k`. No `(ZMod N)ˣ` modulus generator, `IsPPT` adversary model, factoring/RSA hardness assumption,
or random-oracle EUF-CMA / forward-secure EUF-CMA game reduction is formalized (generic Fiat–Shamir
ROM reductions live in `CslibFrontier/Crypto/Protocols/SigmaProtocol/FiatShamir.lean`, and modulus
factoring / Rabin reductions over `BlumGen` live in
`CslibFrontier/Crypto/Computational/Factoring.lean` and
`CslibFrontier/Crypto/Computational/RabinFactoring.lean`).
Forward-key derivation proves deterministic computation of future keys (`t' ≥ t`), while
pre-compromise unforgeability is only characterized algebraically through root extraction and
colliding square roots of `1`.

## References

* M. Bellare and S. K. Miner, "A Forward-Secure Digital Signature Scheme", CRYPTO 1999.
* G. Itkis and L. Reyzin, "Forward-Secure Signatures with Optimal Signing and Verifying", CRYPTO
  2001.
-/

public section

namespace Cslib.Crypto.Protocols.ForwardSecureSig

open Cslib.Probability
open scoped ENNReal

/-! ### Generic key-evolving framework -/

/-- Syntax and validity of a key-evolving signature scheme with explicit signing coins across valid
periods `0, …, maxPeriod`. -/
structure KeyEvolvingScheme (PK SK Coins Msg Sig : Type*) where
  /-- Maximum valid period index (valid periods are `0 ≤ t ≤ maxPeriod`). -/
  maxPeriod : ℕ
  /-- Deterministic key update advancing a secret key from period `t` to period `t + 1`. -/
  update : ℕ → SK → SK
  /-- Explicit-coin signing algorithm for period `t`. -/
  sign : ℕ → SK → Coins → Msg → Sig
  /-- Verification predicate for a public key, period, message, and signature. -/
  verify : PK → ℕ → Msg → Sig → Prop

namespace KeyEvolvingScheme

variable {PK SK Coins Msg Sig : Type*}

/-- Iterate `E.update` for `Δ` steps starting at period `t`, producing the secret key for period
`t + Δ`. -/
@[expose] def evolve (E : KeyEvolvingScheme PK SK Coins Msg Sig) (t : ℕ) : ℕ → SK → SK
  | 0, sk => sk
  | Δ + 1, sk => E.update (t + Δ) (evolve E t Δ sk)

/-- Iterated key updates compose additively across intervals. -/
theorem evolve_add (E : KeyEvolvingScheme PK SK Coins Msg Sig) (t Δ₁ Δ₂ : ℕ) (sk : SK) :
    E.evolve t (Δ₁ + Δ₂) sk = E.evolve (t + Δ₁) Δ₂ (E.evolve t Δ₁ sk) := by
  induction Δ₂ with
  | zero => rfl
  | succ d ih =>
    calc
      E.evolve t (Δ₁ + (d + 1)) sk
          = E.update (t + (Δ₁ + d)) (E.evolve t (Δ₁ + d) sk) := rfl
      _ = E.update ((t + Δ₁) + d) (E.evolve (t + Δ₁) d (E.evolve t Δ₁ sk)) := by
        rw [ih, Nat.add_assoc]
      _ = E.evolve (t + Δ₁) (d + 1) (E.evolve t Δ₁ sk) := rfl

/-- **Forward key-derivation invariance**: evolving a period-`t` key to any later period `t' ≥ t`
matches evolving from period `0` directly to `t'`. -/
theorem evolve_evolve_sub (E : KeyEvolvingScheme PK SK Coins Msg Sig) {t t' : ℕ} (ht : t ≤ t')
    (sk₀ : SK) :
    E.evolve t (t' - t) (E.evolve 0 t sk₀) = E.evolve 0 t' sk₀ := by
  have h := E.evolve_add 0 t (t' - t) sk₀
  simpa only [Nat.zero_add, Nat.add_sub_of_le ht] using h.symm

end KeyEvolvingScheme

/-! ### Bellare–Miner iterated-squaring instantiation -/

namespace BellareMiner

/-- A `k`-round commitment–response pair, used both as an identification transcript and as the body
of a period-`t` Fiat–Shamir signature. -/
structure Signature (G : Type*) (k : ℕ) where
  /-- The `k` commitment group elements. -/
  commit : Fin k → G
  /-- The `k` response group elements. -/
  response : Fin k → G

section Monoid

variable {G : Type*} [Monoid G]

/-- The Bellare–Miner public key `s₀ ^ (2 ^ (T + 1))` for maximum period `T` and initial secret
`s₀`. -/
@[expose] def pubKey (T : ℕ) (s₀ : G) : G := s₀ ^ (2 ^ (T + 1))

/-- Period-`t` verification equation for `k`-round Bellare–Miner identification/Fiat–Shamir: the
period satisfies `t ≤ T`, and each coordinate `i` satisfies `y_i ^ (2 ^ (T + 1 - t)) = x_i * pk`
when `c_i = true` and `y_i ^ (2 ^ (T + 1 - t)) = x_i` when `c_i = false`. -/
@[expose] def Accepts {k : ℕ} (T : ℕ) (pk : G) (t : ℕ) (x : Fin k → G) (c : Fin k → Bool)
    (y : Fin k → G) : Prop :=
  t ≤ T ∧ ∀ i : Fin k, (y i) ^ (2 ^ (T + 1 - t)) = if c i then x i * pk else x i

instance instDecidableAccepts [DecidableEq G] {k : ℕ} (T : ℕ) (pk : G) (t : ℕ)
    (x : Fin k → G) (c : Fin k → Bool) (y : Fin k → G) : Decidable (Accepts T pk t x c y) :=
  inferInstanceAs (Decidable (t ≤ T ∧
    ∀ i : Fin k, (y i) ^ (2 ^ (T + 1 - t)) = if c i then x i * pk else x i))

/-- The Bellare–Miner iterated-squaring key-evolving signature scheme with maximum period `T`,
`k` parallel rounds, and Fiat–Shamir hash function `H`. -/
@[expose] def scheme {k : ℕ} {Msg : Type*} (T : ℕ)
    (H : ℕ → Msg → (Fin k → G) → (Fin k → Bool)) :
    KeyEvolvingScheme G G (Fin k → G) Msg (Signature G k) where
  maxPeriod := T
  update := fun _ sk => sk ^ 2
  sign := fun t sk r m =>
    { commit := fun i => (r i) ^ (2 ^ (T + 1 - t))
      response := fun i =>
        if H t m (fun j => (r j) ^ (2 ^ (T + 1 - t))) i then r i * sk else r i }
  verify := fun pk t m σ => Accepts T pk t σ.commit (H t m σ.commit) σ.response

/-- Iterating the Bellare–Miner squaring update `Δ` times raises the key to the power `2 ^ Δ`. -/
theorem evolve_eq {k : ℕ} {Msg : Type*} (T : ℕ) (H : ℕ → Msg → (Fin k → G) → (Fin k → Bool))
    (t Δ : ℕ) (sk : G) :
    (scheme T H).evolve t Δ sk = sk ^ (2 ^ Δ) := by
  induction Δ with
  | zero => exact (pow_one sk).symm
  | succ d ih =>
    calc
      (scheme T H).evolve t (d + 1) sk
          = ((scheme T H).evolve t d sk) ^ 2 := rfl
      _ = (sk ^ (2 ^ d)) ^ 2 := by rw [ih]
      _ = sk ^ (2 ^ (d + 1)) := by rw [← pow_mul, ← Nat.pow_succ]

/-- **Period-`t` root invariant**: evolving initial secret `s₀` to any valid period `t ≤ T` yields
a `2 ^ (T + 1 - t)`-th root of `pubKey T s₀`. -/
theorem root_invariant {T k t : ℕ} {Msg : Type*}
    (H : ℕ → Msg → (Fin k → G) → (Fin k → Bool)) (ht : t ≤ T) (s₀ : G) :
    ((scheme T H).evolve 0 t s₀) ^ (2 ^ (T + 1 - t)) = pubKey T s₀ := by
  rw [evolve_eq, ← pow_mul, ← Nat.pow_add, Nat.add_sub_of_le (Nat.le_trans ht (Nat.le_succ T)),
    pubKey]

/-- **Forward-evolution root invariant**: evolving any period-`t` root `w` (`w ^ (2 ^ (T + 1 - t))
= pk`) to any later valid period `t' ∈ [t, T]` yields a `2 ^ (T + 1 - t')`-th root of `pk`. -/
theorem forward_root_invariant {T k t t' : ℕ} {Msg : Type*} {pk w : G}
    (H : ℕ → Msg → (Fin k → G) → (Fin k → Bool)) (htt' : t ≤ t') (ht' : t' ≤ T)
    (hroot : w ^ (2 ^ (T + 1 - t)) = pk) :
    ((scheme T H).evolve t (t' - t) w) ^ (2 ^ (T + 1 - t')) = pk := by
  rw [evolve_eq, ← pow_mul, ← Nat.pow_add]
  have hexp : (t' - t) + (T + 1 - t') = T + 1 - t := by omega
  rw [hexp, hroot]

end Monoid

section CommMonoid

variable {G : Type*} [CommMonoid G]

/-- Any period-`t` root `sk` (`sk ^ (2 ^ (T + 1 - t)) = pk`) produces verifying signatures at
period `t ≤ T`. -/
theorem verify_sign_of_root {T k t : ℕ} {Msg : Type*}
    (H : ℕ → Msg → (Fin k → G) → (Fin k → Bool)) {pk sk : G} (ht : t ≤ T)
    (hroot : sk ^ (2 ^ (T + 1 - t)) = pk) (r : Fin k → G) (m : Msg) :
    (scheme T H).verify pk t m ((scheme T H).sign t sk r m) := by
  refine ⟨ht, fun i => ?_⟩
  simp only [scheme]
  by_cases hb : H t m (fun j => (r j) ^ (2 ^ (T + 1 - t))) i = true
  · simp [hb, mul_pow, hroot]
  · simp [hb]

/-- **Completeness**: for every valid period `t ≤ T`, signatures produced using the evolved key
`evolve 0 t s₀` verify against `pubKey T s₀`. -/
theorem scheme_complete {T k t : ℕ} {Msg : Type*}
    (H : ℕ → Msg → (Fin k → G) → (Fin k → Bool)) (ht : t ≤ T) (s₀ : G) (r : Fin k → G)
    (m : Msg) :
    (scheme T H).verify (pubKey T s₀) t m ((scheme T H).sign t ((scheme T H).evolve 0 t s₀) r m) :=
  verify_sign_of_root H ht (root_invariant H ht s₀) r m

end CommMonoid

section CommGroup

variable {G : Type*} [CommGroup G]

/-- Explicit constructive root extractor from two challenge vectors `c₁`, `c₂ : Fin k → Bool` and
responses `y₁`, `y₂` at the first index where `c₁` and `c₂` differ. -/
@[expose] def extractRoot {k : ℕ} (c₁ c₂ : Fin k → Bool) (y₁ y₂ : Fin k → G) : G :=
  match (List.finRange k).find? (fun i => c₁ i != c₂ i) with
  | some i => if c₁ i then y₁ i / y₂ i else y₂ i / y₁ i
  | none => 1

/-- **Two-fork root extraction**: from any two accepting transcripts `(x, c₁, y₁)` and
`(x, c₂, y₂)` at period `t` with `c₁ ≠ c₂`, `extractRoot c₁ c₂ y₁ y₂` is an exact
`2 ^ (T + 1 - t)`-th root of `pk`. -/
theorem pow_extractRoot_of_accepts {T k t : ℕ} {pk : G} {x : Fin k → G}
    {c₁ c₂ : Fin k → Bool} {y₁ y₂ : Fin k → G}
    (hc : c₁ ≠ c₂) (h₁ : Accepts T pk t x c₁ y₁) (h₂ : Accepts T pk t x c₂ y₂) :
    (extractRoot c₁ c₂ y₁ y₂) ^ (2 ^ (T + 1 - t)) = pk := by
  unfold extractRoot
  cases hfind : (List.finRange k).find? (fun i => c₁ i != c₂ i) with
  | none =>
    exfalso
    apply hc
    funext i
    have hnone := List.find?_eq_none.mp hfind i (List.mem_finRange i)
    simpa [bne_iff_ne] using hnone
  | some i =>
    have hdiff := List.find?_some hfind
    have hne : c₁ i ≠ c₂ i := bne_iff_ne.mp hdiff
    have hy₁ := h₁.right i
    have hy₂ := h₂.right i
    cases hb : c₁ i
    · have hb₂ : c₂ i = true := by
        cases h2b : c₂ i
        · exact absurd (hb.trans h2b.symm) hne
        · rfl
      simp only [Bool.false_eq_true, ↓reduceIte, hb, hb₂] at hy₁ hy₂ ⊢
      rw [div_pow, hy₂, hy₁, mul_div_cancel_left]
    · have hb₂ : c₂ i = false := by
        cases h2b : c₂ i
        · rfl
        · exact absurd (hb.trans h2b.symm) hne
      simp only [↓reduceIte, hb, hb₂, Bool.false_eq_true] at hy₁ hy₂ ⊢
      rw [div_pow, hy₁, hy₂, mul_div_cancel_left]

/-- Helper for `exists_nontrivial_sqrt_one_of_evolve_eq`: an element `x ≠ 1` with `x ^ (2 ^ Δ) = 1`
exhibits a step `j < Δ` whose power `x ^ (2 ^ j)` is a nontrivial square root of `1`. -/
private theorem exists_pow_two_pow_ne_one_sq_eq_one {x : G} {Δ : ℕ}
    (hx : x ≠ 1) (hpow : x ^ (2 ^ Δ) = 1) :
    ∃ j < Δ, x ^ (2 ^ j) ≠ 1 ∧ (x ^ (2 ^ j)) ^ 2 = 1 := by
  induction Δ with
  | zero =>
    simp only [pow_zero, pow_one] at hpow
    exact absurd hpow hx
  | succ d ih =>
    by_cases hd : x ^ (2 ^ d) = 1
    · obtain ⟨j, hj, hju, hjsq⟩ := ih hd
      exact ⟨j, Nat.lt_succ_of_lt hj, hju, hjsq⟩
    · refine ⟨d, Nat.lt_succ_self d, hd, ?_⟩
      rw [← pow_mul, ← Nat.pow_succ]
      exact hpow

/-- **Pre-compromise key collision**: if two distinct elements `w₁ ≠ w₂` evolve to the same key
after `Δ` squaring steps, the quotient chain exhibits an intermediate step `j < Δ` whose element is
a nontrivial square root of `1`. -/
theorem exists_nontrivial_sqrt_one_of_evolve_eq (T : ℕ) {k : ℕ} {Msg : Type*}
    (H : ℕ → Msg → (Fin k → G) → (Fin k → Bool)) {t Δ : ℕ} {w₁ w₂ : G}
    (hne : w₁ ≠ w₂) (heq : (scheme T H).evolve t Δ w₁ = (scheme T H).evolve t Δ w₂) :
    ∃ j < Δ, (scheme T H).evolve t j (w₁ / w₂) ≠ 1 ∧
      ((scheme T H).evolve t j (w₁ / w₂)) ^ 2 = 1 := by
  have hdiv : (w₁ / w₂) ^ (2 ^ Δ) = 1 := by
    rw [evolve_eq, evolve_eq] at heq
    rw [div_pow, heq, div_self']
  obtain ⟨j, hj, hju, hjsq⟩ :=
    exists_pow_two_pow_ne_one_sq_eq_one (fun h => hne (div_eq_one.mp h)) hdiv
  refine ⟨j, hj, ?_, ?_⟩ <;> simpa only [evolve_eq]

/-- **False-statement soundness (`2 ^ (-k)`)**: whenever `pk` has no `2 ^ (T + 1 - t)`-th root in
`G`, any fixed commitment `x` and cheating response strategy `resp` is accepted with probability at
most `2 ^ (-k)` over uniform `c : Fin k → Bool`. -/
theorem toOuterMeasure_accepts_le {T k t : ℕ} {pk : G}
    (hno : ∀ w : G, w ^ (2 ^ (T + 1 - t)) ≠ pk)
    (x : Fin k → G) (resp : (Fin k → Bool) → (Fin k → G)) :
    (PMF.uniformOfFintype (Fin k → Bool)).toOuterMeasure
      {c | Accepts T pk t x c (resp c)} ≤ (2 ^ k : ℝ≥0∞)⁻¹ := by
  classical
  rw [PMF.toOuterMeasure_uniformOfFintype]
  have hle : (Finset.univ.filter fun c => Accepts T pk t x c (resp c)).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun c₁ hc₁ c₂ hc₂ => ?_
    by_contra hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
    exact hno _ (pow_extractRoot_of_accepts hne hc₁ hc₂)
  have hcard : Fintype.card (Fin k → Bool) = 2 ^ k := by simp
  have hcast : ((2 ^ k : ℕ) : ℝ≥0∞) = (2 ^ k : ℝ≥0∞) := by push_cast; rfl
  rw [hcard, hcast]
  calc
    ((Finset.univ.filter fun c => Accepts T pk t x c (resp c)).card : ℝ≥0∞) *
        (2 ^ k : ℝ≥0∞)⁻¹
      ≤ ((1 : ℕ) : ℝ≥0∞) * (2 ^ k : ℝ≥0∞)⁻¹ :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) zero_le
    _ = (2 ^ k : ℝ≥0∞)⁻¹ := by simp

section ZeroKnowledge

variable [Fintype G]

/-- The honest period-`t` identification transcript distribution for fixed challenge `c` and
secret `sk`. -/
@[expose] noncomputable def honestTranscript (T k : ℕ) (sk : G) (t : ℕ)
    (c : Fin k → Bool) : PMF (Signature G k) :=
  (PMF.uniformOfFintype (Fin k → G)).map fun r =>
    { commit := fun i => (r i) ^ (2 ^ (T + 1 - t))
      response := fun i => if c i then r i * sk else r i }

/-- The period-`t` HVZK simulator distribution for fixed challenge `c` and public key `pk`,
sampling responses uniformly without the secret key. -/
@[expose] noncomputable def simTranscript (T k : ℕ) (pk : G) (t : ℕ)
    (c : Fin k → Bool) : PMF (Signature G k) :=
  (PMF.uniformOfFintype (Fin k → G)).map fun y =>
    { commit := fun i => if c i then (y i) ^ (2 ^ (T + 1 - t)) / pk else (y i) ^ (2 ^ (T + 1 - t))
      response := y }

/-- Every transcript produced by `simTranscript` is accepting when `t ≤ T`, for every `pk` and
challenge `c`. -/
theorem simTranscript_accepts {T k t : ℕ} (ht : t ≤ T) (pk : G) (c : Fin k → Bool)
    {σ : Signature G k} (hσ : σ ∈ (simTranscript T k pk t c).support) :
    Accepts T pk t σ.commit c σ.response := by
  obtain ⟨y, -, rfl⟩ := (_root_.PMF.mem_support_map_iff _ _ _).mp hσ
  refine ⟨ht, fun i => ?_⟩
  cases hci : c i
  · simp only [Bool.false_eq_true, ↓reduceIte, hci]
  · simp only [↓reduceIte, hci, div_mul_cancel]

/-- **Per-period exact special HVZK**: whenever `sk ^ (2 ^ (T + 1 - t)) = pk`, `simTranscript` and
`honestTranscript` induce the exact same `PMF` for every challenge `c`. -/
theorem simTranscript_eq_honestTranscript {T k t : ℕ} {pk sk : G}
    (hroot : sk ^ (2 ^ (T + 1 - t)) = pk) (c : Fin k → Bool) :
    simTranscript T k pk t c = honestTranscript T k sk t c := by
  have hmul : ∀ r : Fin k → G,
      (fun i => if c i then (if c i then r i * sk else r i) ^ (2 ^ (T + 1 - t)) / pk
          else (if c i then r i * sk else r i) ^ (2 ^ (T + 1 - t))) =
        fun i => (r i) ^ (2 ^ (T + 1 - t)) := by
    intro r
    funext i
    cases hci : c i
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte, mul_pow, hroot, mul_div_cancel_right]
  have heqv : ∀ r : Fin k → G,
      (Equiv.piCongrRight fun j => if c j then Equiv.mulRight sk else Equiv.refl G) r =
        fun i => if c i then r i * sk else r i := by
    intro r
    funext i
    rw [Equiv.piCongrRight_apply]
    cases hci : c i <;> simp [hci]
  rw [simTranscript, ← PMF.uniformOfFintype_map_equiv
    (Equiv.piCongrRight fun i => if c i then Equiv.mulRight sk else Equiv.refl G),
    _root_.PMF.map_comp]
  congr 1
  funext r
  simp only [Function.comp_def, heqv]
  exact congrArg (fun x => Signature.mk x (fun i => if c i then r i * sk else r i)) (hmul r)

end ZeroKnowledge

end CommGroup

end BellareMiner

end Cslib.Crypto.Protocols.ForwardSecureSig
