/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.DDHOT
public import CslibFrontier.Probability.Uniform.Translate
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Module

/-!
# Diffie–Hellman oblivious transfer: the receiver's message

Two oblivious transfer protocols in a group written additively as a `ZMod q`-module, with a
public element `g`: the textbook `g ^ x` is `x • g`. In both, the receiver's only message is built
from a group element `u` that the other side supplies, and the receiver's choice stays hidden
exactly when `u` is a multiple of `g`.

**Bellare–Micali.** The receiver with choice bit `σ` and secret `b` sends two keys `(w₀, w₁)` with
`w_σ = b • g` and `w₀ + w₁ = u`, and the sender encrypts each message under the matching key.
This message is `Cslib.Crypto.Protocols.MPC.ddhOTReceiverMsg` of
`CslibFrontier/Crypto/Protocols/MPC/DDHOT.lean`, which also has the encryption, correctness, the
sender's check `w₀ + w₁ = u`, and the attack when the check is omitted; none of that is repeated
here. That file proves the receiver's choice hidden from a sender who follows the protocol and
picks `u = a • g`. This module settles every `u`: the two distributions of the receiver's message
are equal iff `u` is a multiple of `g` (`map_ddhOTReceiverMsg_eq_iff`), and otherwise no message
is possible under both choices (`exists_ddhOTReceiverMsg_eq_iff`), so the sender reads `σ` off
the message. On the other side, a receiver that passes the check and knows the discrete logarithm
of one key knows that of the other iff it knows that of `u` (`exists_key_iff_exists_dlog`).

**Chou–Orlandi.** The sender picks `a` and sends `A = a • g`. The receiver with choice `c` and
secret `k` sends `B = c • A + k • g` (`coReceiverMsg`). For each index `j` the sender derives a
key from `a • (B - j • A)` (`coSenderKey`), and the receiver derives its key from `k • A`. The
choice is a scalar, so this is one-out-of-`n` transfer for `n ≤ q`, with `c ∈ {0, 1}` the
one-out-of-two case.

* The sender's value for index `j` is the receiver's value plus `(c - j) • a • A`
  (`coSenderKey_coReceiverMsg`): they agree at `j = c`, and with a key-derivation function `H`
  and additive masking the receiver decrypts its message (`coDec_coEnc`).
* For every `B`, the sender's values for two indices differ by a multiple of `a • A`
  (`coSenderKey_sub`), so in prime order any two of them determine `a • A`
  (`inv_smul_coSenderKey_sub`). Conversely a receiver that knows `a • A` decrypts every message
  (`coEnc_sub_kdf`). The sender's privacy therefore rests on `a • A` being hard to compute from
  `A = a • g`.
* With the identity as `H`, the difference of two ciphertexts is the difference of the messages
  plus a multiple of `a • A` (`coEnc_id_sub`): one pair of known messages reveals `a • A`.
* The receiver's message is a uniform multiple of `g` for every choice when `A` is a multiple of
  `g` (`map_coReceiverMsg`). In prime order, for two distinct choices the distributions are equal
  iff `A` is a multiple of `g` (`map_coReceiverMsg_eq_iff`), and otherwise no message is possible
  under both choices (`exists_coReceiverMsg_eq_iff`).

## Main definitions

* `Cslib.Crypto.Protocols.BellareMicaliOT.coReceiverMsg`: the Chou–Orlandi receiver's message.
* `Cslib.Crypto.Protocols.BellareMicaliOT.coSenderKey`: the sender's Diffie–Hellman value for one
  index.
* `Cslib.Crypto.Protocols.BellareMicaliOT.coEnc`, `Cslib.Crypto.Protocols.BellareMicaliOT.coDec`:
  additive masking with a key-derivation function.

## Main results

* `Cslib.Crypto.Protocols.BellareMicaliOT.map_ddhOTReceiverMsg_eq_iff`,
  `Cslib.Crypto.Protocols.BellareMicaliOT.exists_ddhOTReceiverMsg_eq_iff`: the Bellare–Micali
  receiver's choice is hidden iff `u` is a multiple of `g`, and is otherwise revealed.
* `Cslib.Crypto.Protocols.BellareMicaliOT.exists_key_iff_exists_dlog`: both keys against the
  discrete logarithm of `u`.
* `Cslib.Crypto.Protocols.BellareMicaliOT.coSenderKey_coReceiverMsg`,
  `Cslib.Crypto.Protocols.BellareMicaliOT.coDec_coEnc`,
  `Cslib.Crypto.Protocols.BellareMicaliOT.coEnc_sub_kdf`: key agreement, correctness, and
  decryption of every message from `a • A`.
* `Cslib.Crypto.Protocols.BellareMicaliOT.coSenderKey_sub`,
  `Cslib.Crypto.Protocols.BellareMicaliOT.inv_smul_coSenderKey_sub`,
  `Cslib.Crypto.Protocols.BellareMicaliOT.coEnc_id_sub`: two of the sender's values determine
  `a • A`.
* `Cslib.Crypto.Protocols.BellareMicaliOT.map_coReceiverMsg`,
  `Cslib.Crypto.Protocols.BellareMicaliOT.map_coReceiverMsg_eq_iff`,
  `Cslib.Crypto.Protocols.BellareMicaliOT.exists_coReceiverMsg_eq_iff`: the Chou–Orlandi
  receiver's choice is hidden iff `A` is a multiple of `g`, and is otherwise revealed.

## Scope

The protocols are those of Bellare and Micali (CRYPTO 1989) and of Chou and Orlandi
(LATINCRYPT 2015), in additive notation; the module is not a line-by-line rendering of either
paper. The results are algebraic identities and exact equalities of distributions over the
receiver's uniform secret. They hold against a sender with unbounded computing power and concern
one message of one execution.

The privacy of the sender's messages is **not** proved, for either protocol. It is computational:
the module shows only which group element a cheating receiver would have to compute, the discrete
logarithm of `u` or the value `a • A`. There is no hardness assumption, no reduction, no random
oracle, and no simulation-based or composable security statement. The key-derivation function `H`
is an arbitrary function of one group element, and `coEnc_id_sub` is a statement about masking
with the group element itself, which the protocol does not do. Nothing here is a group family or
an efficiency claim.

## References

* M. Bellare and S. Micali, "Non-Interactive Oblivious Transfer and Applications", CRYPTO 1989.
* T. Chou and C. Orlandi, "The Simplest Protocol for Oblivious Transfer", LATINCRYPT 2015.
-/

public section

namespace Cslib.Crypto.Protocols.BellareMicaliOT

open Cslib.Probability Cslib.Crypto.Protocols.MPC

/-! ### Bellare–Micali: the receiver's two keys -/

section KeyPair

variable {q : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod q) G]

/-- A receiver that passes the sender's check `w₀ + w₁ = u` and knows the discrete logarithm of
`w₀` knows that of `w₁` iff it knows that of `u`. -/
theorem exists_key_iff_exists_dlog {g u w₀ w₁ : G} (h : w₀ + w₁ = u) {k₀ : ZMod q}
    (h₀ : k₀ • g = w₀) : (∃ k₁ : ZMod q, k₁ • g = w₁) ↔ ∃ c : ZMod q, c • g = u := by
  subst h h₀
  constructor
  · rintro ⟨k₁, rfl⟩
    exact ⟨k₀ + k₁, add_smul k₀ k₁ g⟩
  · rintro ⟨c, hc⟩
    exact ⟨c - k₀, by rw [sub_smul, hc, add_sub_cancel_left]⟩

/-- Some message of the receiver is possible under both choices iff `u` is a multiple of `g`.
When it is not, the message determines the choice. -/
theorem exists_ddhOTReceiverMsg_eq_iff (g u : G) :
    (∃ b b' : ZMod q, ddhOTReceiverMsg g false b u = ddhOTReceiverMsg g true b' u) ↔
      ∃ c : ZMod q, u = c • g := by
  have hmsg (b b' : ZMod q) :
      ddhOTReceiverMsg g false b u = ddhOTReceiverMsg g true b' u ↔ u = (b + b') • g := by
    rw [show ddhOTReceiverMsg g false b u = (b • g, u - b • g) from rfl,
      show ddhOTReceiverMsg g true b' u = (u - b' • g, b' • g) from rfl, Prod.mk.injEq, add_smul]
    constructor
    · rintro ⟨h, -⟩
      rw [h, sub_add_cancel]
    · intro h
      rw [h]
      exact ⟨(add_sub_cancel_right _ _).symm, add_sub_cancel_left _ _⟩
  constructor
  · rintro ⟨b, b', h⟩
    exact ⟨b + b', (hmsg b b').mp h⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, 0, (hmsg c 0).mpr (by rw [add_zero, hc])⟩

variable [NeZero q]

/-- If two functions of a uniform scalar have the same distribution, every value of the first is
a value of the second. -/
private theorem exists_eq_of_map_eq {β : Type} {f f' : ZMod q → β}
    (h : (PMF.uniformOfFintype (ZMod q)).map f = (PMF.uniformOfFintype (ZMod q)).map f')
    (k : ZMod q) : ∃ k', f k = f' k' := by
  have hmem : f k ∈ ((PMF.uniformOfFintype (ZMod q)).map f).support := by
    rw [PMF.support_map]
    exact ⟨k, PMF.mem_support_uniformOfFintype k, rfl⟩
  rw [h, PMF.support_map] at hmem
  obtain ⟨k', -, hk'⟩ := hmem
  exact ⟨k', hk'.symm⟩

/-- When `u` is a multiple of `g`, the receiver's message has the same distribution for both
choices. -/
theorem map_ddhOTReceiverMsg_smul (g : G) (c : ZMod q) :
    ((PMF.uniformOfFintype (ZMod q)).map fun b => ddhOTReceiverMsg g true b (c • g)) =
      (PMF.uniformOfFintype (ZMod q)).map fun b => ddhOTReceiverMsg g false b (c • g) := by
  conv_lhs => rw [← PMF.uniformOfFintype_map_sub_left c, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun b => ?_)
  rw [Function.comp_apply,
    show ddhOTReceiverMsg g true (c - b) (c • g) = (c • g - (c - b) • g, (c - b) • g) from rfl,
    show ddhOTReceiverMsg g false b (c • g) = (b • g, c • g - b • g) from rfl, sub_smul,
    sub_sub_cancel]

/-- The receiver's choice is hidden from the sender, whatever its computing power, iff `u` is a
multiple of `g`: the receiver's message has the same distribution for both choices exactly
then. -/
theorem map_ddhOTReceiverMsg_eq_iff (g u : G) :
    ((PMF.uniformOfFintype (ZMod q)).map fun b => ddhOTReceiverMsg g false b u) =
        (PMF.uniformOfFintype (ZMod q)).map (fun b => ddhOTReceiverMsg g true b u) ↔
      ∃ c : ZMod q, u = c • g := by
  constructor
  · intro h
    obtain ⟨b', hb'⟩ := exists_eq_of_map_eq h 0
    exact (exists_ddhOTReceiverMsg_eq_iff g u).mp ⟨0, b', hb'⟩
  · rintro ⟨c, rfl⟩
    exact (map_ddhOTReceiverMsg_smul g c).symm

end KeyPair

/-! ### Chou–Orlandi -/

section ChouOrlandi

variable {q : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod q) G]

/-- The receiver's message for the choice `c` and the secret `k`, given the sender's `A`. -/
@[expose] def coReceiverMsg (g A : G) (c k : ZMod q) : G := c • A + k • g

/-- The sender's Diffie–Hellman value for the message with index `j`, from its secret `a`, its
first message `A` and the receiver's message `B`. -/
@[expose] def coSenderKey (a : ZMod q) (A B : G) (j : ZMod q) : G := a • (B - j • A)

/-- For every message of the receiver, the sender's values for two indices differ by a multiple
of `a • A`. -/
theorem coSenderKey_sub (a : ZMod q) (A B : G) (j j' : ZMod q) :
    coSenderKey a A B j - coSenderKey a A B j' = (j' - j) • a • A := by
  simp only [coSenderKey]
  module

/-- For an honest receiver with choice `c`, the sender's value for index `j` is the receiver's
value `k • A` plus `(c - j) • a • A`. -/
theorem coSenderKey_coReceiverMsg (g : G) (a c k j : ZMod q) :
    coSenderKey a (a • g) (coReceiverMsg g (a • g) c k) j =
      k • a • g + (c - j) • a • a • g := by
  simp only [coSenderKey, coReceiverMsg]
  module

variable {M : Type} [AddCommGroup M]

/-- The sender's ciphertext for the message `m` with index `j`: the message masked with the key
derived by `H`. -/
@[expose] def coEnc (H : G → M) (a : ZMod q) (A B : G) (j : ZMod q) (m : M) : M :=
  m + H (coSenderKey a A B j)

/-- The receiver's decryption with its secret `k`. -/
@[expose] def coDec (H : G → M) (k : ZMod q) (A : G) (e : M) : M := e - H (k • A)

/-- A receiver that knows `a • A` unmasks the message with every index `j`, for every
key-derivation function. -/
theorem coEnc_sub_kdf (H : G → M) (g : G) (a c k j : ZMod q) (m : M) :
    coEnc H a (a • g) (coReceiverMsg g (a • g) c k) j m -
        H (k • a • g + (c - j) • a • a • g) = m := by
  rw [coEnc, coSenderKey_coReceiverMsg, add_sub_cancel_right]

/-- Correctness: the receiver decrypts the message with the index it chose. -/
theorem coDec_coEnc (H : G → M) (g : G) (a c k : ZMod q) (m : M) :
    coDec H k (a • g) (coEnc H a (a • g) (coReceiverMsg g (a • g) c k) c m) = m := by
  rw [coDec, coEnc, coSenderKey_coReceiverMsg, sub_self, zero_smul, add_zero,
    add_sub_cancel_right]

/-- With the identity as key derivation, two ciphertexts differ by the difference of the messages
plus a multiple of `a • A`, for every message of the receiver. -/
theorem coEnc_id_sub (a : ZMod q) (A B : G) (j j' : ZMod q) (m m' : G) :
    coEnc id a A B j m - coEnc id a A B j' m' = m - m' + (j' - j) • a • A := by
  rw [← coSenderKey_sub a A B j j']
  simp only [coEnc, id]
  abel

/-- When `A` is a multiple of `g`, the receiver's message is a uniform multiple of `g`, whatever
the choice. -/
theorem map_coReceiverMsg [NeZero q] (g : G) (a c : ZMod q) :
    (PMF.uniformOfFintype (ZMod q)).map (coReceiverMsg g (a • g) c) =
      (PMF.uniformOfFintype (ZMod q)).map fun k => k • g := by
  conv_rhs => rw [← PMF.uniformOfFintype_map_add_left (c * a), PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun k => ?_)
  simp only [coReceiverMsg, Function.comp_def, smul_smul, add_smul]

end ChouOrlandi

/-! ### Chou–Orlandi in prime order -/

section Prime

variable {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G]

/-- Two of the sender's values with distinct indices determine `a • A`, for every message of the
receiver. -/
theorem inv_smul_coSenderKey_sub (a : ZMod q) (A B : G) {j j' : ZMod q} (hj : j ≠ j') :
    (j' - j)⁻¹ • (coSenderKey a A B j - coSenderKey a A B j') = a • A := by
  have hinv : (j' - j)⁻¹ * (j' - j) = 1 := inv_mul_cancel₀ (G₀ := ZMod q) (sub_ne_zero.mpr hj.symm)
  rw [coSenderKey_sub, smul_smul, hinv, one_smul]

/-- For two distinct choices, some message of the receiver is possible under both iff `A` is a
multiple of `g`. When it is not, the message determines the choice. -/
theorem exists_coReceiverMsg_eq_iff (g A : G) {c c' : ZMod q} (hc : c ≠ c') :
    (∃ k k' : ZMod q, coReceiverMsg g A c k = coReceiverMsg g A c' k') ↔
      ∃ t : ZMod q, A = t • g := by
  have hinv : (c - c')⁻¹ * (c - c') = 1 := inv_mul_cancel₀ (G₀ := ZMod q) (sub_ne_zero.mpr hc)
  constructor
  · rintro ⟨k, k', h⟩
    have hA : (c - c') • A = (k' - k) • g := by
      rw [coReceiverMsg, coReceiverMsg] at h
      rw [sub_smul, sub_smul, sub_eq_sub_iff_add_eq_add, h, add_comm]
    refine ⟨(c - c')⁻¹ * (k' - k), ?_⟩
    rw [mul_smul, ← hA, smul_smul, hinv, one_smul]
  · rintro ⟨t, rfl⟩
    refine ⟨0, (c - c') * t, ?_⟩
    simp only [coReceiverMsg]
    module

/-- For two distinct choices, the receiver's choice is hidden from the sender, whatever its
computing power, iff `A` is a multiple of `g`: the receiver's message has the same distribution
for both choices exactly then. -/
theorem map_coReceiverMsg_eq_iff (g A : G) {c c' : ZMod q} (hc : c ≠ c') :
    (PMF.uniformOfFintype (ZMod q)).map (coReceiverMsg g A c) =
        (PMF.uniformOfFintype (ZMod q)).map (coReceiverMsg g A c') ↔
      ∃ t : ZMod q, A = t • g := by
  constructor
  · intro h
    obtain ⟨k', hk'⟩ := exists_eq_of_map_eq h 0
    exact (exists_coReceiverMsg_eq_iff g A hc).mp ⟨0, k', hk'⟩
  · rintro ⟨t, rfl⟩
    rw [map_coReceiverMsg, map_coReceiverMsg]

end Prime

end Cslib.Crypto.Protocols.BellareMicaliOT
