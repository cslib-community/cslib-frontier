/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
public import CslibFrontier.Crypto.Computational.DiscreteLog
public import CslibFrontier.Crypto.Computational.DiscreteLog.WordArithmetic
public import CslibFrontier.Crypto.Computational.Paillier
public import CslibFrontier.Crypto.Game.StatisticalIndistinguishability
public import CslibFrontier.Crypto.Protocols.Threshold.LindellECDSA

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.Paillier.Statistical
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Probability.StatisticalDistance.BindBad
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Lindell '17 Two-Party ECDSA: Word-Level Signing and Semi-Honest Corrupt-Party-1 Simulation

Word-level two-party signing execution, exact pointwise correctness, and semi-honest
Corrupt-Party-1 statistical simulation bridging `Paillier.encrypt`'s dyadic unit sampler,
extending `CslibFrontier.Crypto.Protocols.Threshold.LindellECDSA` toward Yehuda Lindell's
two-party ECDSA protocol ([Lindell2017ECDSA]; [Lindell2021ECDSA]; tracked in #13744).

## Main components

1. **Validated word-level signing and exact correctness**:
   `Option`-returning `lindellWordMtilde`, `lindellWordVtilde`, `lindellWordScaleAddC3`,
   `lindellWordParty2Msg`, `lindellWordParty1Finish`, and `ecdsaWordSign` enforce canonical
   `encNat` / `encProd encNat encNat` framing and Paillier unit-group membership via
   `Paillier.validCiphertext`, `Paillier.addCiphertexts`, and `Paillier.decrypt`, canonical
   nonzero unit shares and nonces in `[1, q - 1]`, nonzero `r ∈ [1, q - 1]`, `0 < B_ρ`, `0 < ṽ`,
   and nonzero signature coordinate `s ≠ 0`. Under `B_ρ * q + q ^ 2 ≤ N`, `lindellWordParty2Msg`
   and `lindellWordParty1Finish` satisfy exact pointwise ECDSA `s`-coordinate recovery and abort
   alignment on the full encryption support
   (`lindellWordParty1Finish_mem_support_lindellWordParty2Msg`), alongside the polynomial-time
   single-party signing baseline `ecdsaWordSign` (`computableInPolyTime_ecdsaWordSign`). Separate
   `IsPPTOn` / `ComputableInPolyTime` certificates for `lindellWordParty2Msg`,
   `lindellWordParty1Finish`, and `lindellWordPostKeygenRealView` are not proved in this
   file.
2. **Word-level semi-honest Corrupt-Party-1 statistical simulation**:
   Separating protocol-only parameters `LindellWordParams F` (`rxWord`, `blindingBound`) from
   runtime corrupt shares `(x₁, k₁)` and arbitrary post-keygen message selectors
   `msgFn : List Bool → ℕ`, a single schedule-independent uniform strict PPT simulator
   `lindellWordParty1RuntimeSim` (`isPPTOn_lindellWordParty1RuntimeSim`, on
   `LindellParty1RuntimeSimInput F`) reconstructs `nonceWord` on valid `sig = some (r, s)` via
   `ecdsaWordRecoverNoncePoint` (`F.add` and `F.smul`) from runtime inputs `(B_ρ, x₁, k₁, m')`
   on its tape. Without commuting `x` past `k`, `closeTo_lindellWordPostKeygenRealView_simView`
   bounds the session statistical distance by
   `q / B_ρ + 16 / 2 ^ n + 2 * params.rxMaxFiberCard d / (q - 1)` for arbitrary runtime nonzero
   shares `(x₁, k₁)` and arbitrary post-keygen `msgFn`, lifting to
   `StatisticallyIndistinguishable` randomized-share ensembles
   (`lindell_semiHonest_party1_postKeygen_stat_indistinguishable`) where Party 1 draws
   `x₁, k₁ ← F.sampleNonzeroExp n d`. Conversely, `not_closeTo_lindellWordPostKeygen_constRx`
   proves that constant `rx ≡ 1` (which has no `r = 0` nonces yet `rxMaxFiberCard = q - 1`)
   incurs statistical distance `1` under post-keygen `m' = -x`.

## Scope and remaining gaps (tracked in #13744)

This module is a **single-session word-level signing and semi-honest Corrupt-Party-1 step**, not
full malicious Lindell '17 security (no `CslibFrontierResults/` registration is claimed here):

* **Semi-honest single-session Corrupt Party 1**:
  The randomized-share post-keygen ensembles (`lindellWordPostKeygenRealEnsemble`,
  `lindellWordPostKeygenSimEnsemble`) assume Party 1's Paillier key pair
  `(pk, sk) ← Paillier.keyGen gen n` and canonical-range key ciphertext
  `cKey ← Paillier.encrypt n pk x₁` are honestly generated (supported in `Paillier.encrypt`) and
  omit Party 2's Schnorr PoKs for `Q₂`/`R₂`, matching
  `CslibFrontier.Crypto.Protocols.Threshold.LindellECDSA`.
* **Post-keygen messages and `rxMaxFiberCard`**:
  Allowing arbitrary post-keygen messages `msgFn pkWord` prevents commuting the key draw `x` past
  the nonce draw `k`; bounding all fibers of `rx` via `LindellWordParams.rxMaxFiberCard` is
  necessary because constant `rx ≡ 1` has no `r = 0` nonces yet incurs statistical distance `1`
  (see `not_closeTo_lindellWordPostKeygen_constRx`).
* **Abort divergence (`r = 0 ∨ s = 0`)**: when the ideal functionality returns `sig = none`
  (because `r = 0` or `s = 0`), the simulator has no access to `(x, k)` and outputs a deterministic
  abort view (`nonceWord = F.encode d 0`, `sigR = 0`, `sigS = none`, `c3 = none`). Under arbitrary
  post-keygen messages this divergence is bounded by `2 * params.rxMaxFiberCard d / (q - 1)` in
  `closeTo_lindellWordPostKeygenRealView_simView`.
* Group parameters `d : F.Desc` are drawn from an arbitrary setup `setup : ℕ → PMF F.Desc` (with no
  deterministic poly-time prime-generation requirement, matching
  `PrimeOrderGroupFamily.DiscreteLog`) and passed as an explicit public input to algorithms and
  simulators; protocol parameters `(rxWord, blindingBound)` are specified by `LindellWordParams F`.
* Semi-honest Corrupt-Party-2 `c_key` ciphertext hybridization and Paillier IND-CPA / `DCR`
  reductions, interactive multi-round commitments/coin-tossing, Schnorr PoK rewinding extraction,
  and Paillier range/well-formedness ZK proofs blocking `lindellMaliciousC3` are tracked in
  #13744. Bibliographic metadata for [Lindell2017ECDSA] and [Lindell2021ECDSA] is Crossref-checked
  only, so internal theorem/section locators are omitted.

## Main definitions

* `Cslib.Crypto.Protocols.Threshold.lindellWordMtilde`,
  `Cslib.Crypto.Protocols.Threshold.lindellWordVtilde`,
  `Cslib.Crypto.Protocols.Threshold.lindellWordScaleAddC3`,
  `Cslib.Crypto.Protocols.Threshold.lindellWordParty2Msg`,
  `Cslib.Crypto.Protocols.Threshold.lindellWordParty1Finish`,
  `Cslib.Crypto.Protocols.Threshold.ecdsaWordSign`,
  `Cslib.Crypto.Protocols.Threshold.ecdsaWordRecoverNoncePoint`: validated `Option`-returning
  word-level 2P ECDSA signing primitives and word-level nonce-point recovery.
* `Cslib.Crypto.Protocols.Threshold.LindellWordParams`,
  `Cslib.Crypto.Protocols.Threshold.LindellWordParams.rx`,
  `Cslib.Crypto.Protocols.Threshold.LindellWordParams.rxMaxFiberCard`: protocol-only parameters
  and maximum `rx`-fiber count.
* `Cslib.Crypto.Protocols.Threshold.LindellSemiHonestParty1WordView`,
  `Cslib.Crypto.Protocols.Threshold.encLindellSemiHonestParty1WordView`,
  `Cslib.Crypto.Protocols.Threshold.lindellWordParty1SimC3`,
  `Cslib.Crypto.Protocols.Threshold.LindellParty1RuntimeSimInput`,
  `Cslib.Crypto.Protocols.Threshold.encLindellParty1RuntimeSimInput`,
  `Cslib.Crypto.Protocols.Threshold.lindellWordParty1RuntimeSim`,
  `Cslib.Crypto.Protocols.Threshold.ecdsaWordPostKeygenIdeal`,
  `Cslib.Crypto.Protocols.Threshold.lindellWordPostKeygenRealView`,
  `Cslib.Crypto.Protocols.Threshold.lindellWordPostKeygenSimView`,
  `Cslib.Crypto.Protocols.Threshold.lindellWordPostKeygenRealEnsemble`,
  `Cslib.Crypto.Protocols.Threshold.lindellWordPostKeygenSimEnsemble`: schedule-independent
  runtime-input simulator, post-keygen-message ideal functionality, and randomized-share real and
  ideal views and ensembles.

## Main results

* `Cslib.Crypto.Protocols.Threshold.computableInPolyTime_ecdsaWordSign`,
  `Cslib.Crypto.Protocols.Threshold.ecdsaWordSign_eq`,
  `Cslib.Crypto.Protocols.Threshold.computableInPolyTime_ecdsaWordRecoverNoncePoint`,
  `Cslib.Crypto.Protocols.Threshold.ecdsaWordRecoverNoncePoint_eq`: polynomial-time certificates
  and field-level equivalences for single-party `ecdsaWordSign` and `ecdsaWordRecoverNoncePoint`.
* `Cslib.Crypto.Protocols.Threshold.lindellWordParty1Finish_mem_support_lindellWordParty2Msg`:
  exact pointwise word-level signing correctness on the full `Paillier.encrypt` support.
* `Cslib.Crypto.Protocols.Threshold.isPPTOn_lindellWordParty1RuntimeSim`: uniform strict PPT
  certificate for the schedule-independent runtime-input simulator `lindellWordParty1RuntimeSim`.
* `Cslib.Crypto.Protocols.Threshold.closeTo_lindellWordParty2Msg_simC3`,
  `Cslib.Crypto.Protocols.Threshold.closeTo_lindellWordPostKeygenRealView_simView`,
  `Cslib.Crypto.Protocols.Threshold.lindell_semiHonest_party1_postKeygen_stat_indistinguishable`,
  `Cslib.Crypto.Protocols.Threshold.not_closeTo_lindellWordPostKeygen_constRx`: word-level
  semi-honest Corrupt-Party-1 statistical closeness bridges, randomized-share post-keygen
  `StatisticallyIndistinguishable` ensembles, and constant-`rx` post-keygen distance-`1`
  separation witness.

## References

* [Y. Lindell, *Fast Secure Two-Party ECDSA Signing* (CRYPTO 2017)][Lindell2017ECDSA];
  journal version [*Journal of Cryptology* 34(4) (2021)][Lindell2021ECDSA].
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], Chapter 15.
-/

public section

namespace Cslib.Crypto.Protocols.Threshold

open Cslib Cslib.Crypto Cslib.Crypto.Paillier Cslib.Probability Cslib.Probability.PMF
open Turing.MultiTapeTM BalancedModulus
open scoped Cslib.Probability.PMF ENNReal NNReal

/-! ### 1. Word-Level Lindell '17 Signing Primitives and Exact Correctness -/

section WordSigning

/-- Word-level lifted message term `m̃ = k₂⁻¹ * m' mod q`, returning `none` when `k₂` is outside
`[1, q - 1]` or not coprime to `q`. -/
@[expose] def lindellWordMtilde (q k₂ m' : ℕ) : Option ℕ :=
  if 0 < k₂ ∧ k₂ < q ∧ k₂.Coprime q then
    some (PrimeOrderGroupFamily.invModNat q k₂ * (m' % q) % q)
  else
    none

/-- Word-level lifted key-share multiplier `ṽ = k₂⁻¹ * r * x₂ mod q`, returning `none` when `k₂`
or `x₂` is outside `[1, q - 1]` or not coprime to `q`, `r` is outside `[1, q - 1]`, or the
resulting multiplier is `0`. -/
@[expose] def lindellWordVtilde (q k₂ x₂ r : ℕ) : Option ℕ :=
  if 0 < k₂ ∧ k₂ < q ∧ k₂.Coprime q ∧ 0 < x₂ ∧ x₂ < q ∧ x₂.Coprime q ∧ 0 < r ∧ r < q then
    let v := PrimeOrderGroupFamily.invModNat q k₂ * r % q * x₂ % q
    if v ≠ 0 then some v else none
  else
    none

/-- Word-level homomorphic scaling and addition `ctShift * cKey ^ ṽ mod N ^ 2`: validates
canonical `encNat` framing on `pk`, canonical Paillier unit ciphertexts `cKey` and `ctShift` via
`Paillier.validCiphertext` (which enforces `1 < N`), and `0 < vTilde`, then combines via
`Paillier.addCiphertexts` (returning `none` on invalid inputs). -/
@[expose] def lindellWordScaleAddC3 (pk cKey ctShift : List Bool) (vTilde : ℕ) :
    Option (List Bool) :=
  let N := ofBits pk
  if (encNat N == pk) && Paillier.validCiphertext N cKey &&
      Paillier.validCiphertext N ctShift && decide (0 < vTilde) then
    some (Paillier.addCiphertexts pk ctShift (encNat (powMod (N ^ 2) (ofBits cKey) vTilde)))
  else
    none

/-- Word-level computation of Party 2's Paillier-encrypted signing message `c₃`: validates
canonical `pk` and unit ciphertext `cKey` (`Paillier.validCiphertext`, enforcing `1 < N`),
`0 < B_ρ`, and canonical nonzero `(x₂, k₂, r)` via `lindellWordMtilde` and `lindellWordVtilde`
(returning `pure none` on any invalid input), then samples blinding
`ρ ← sampleModNat (n + |B_ρ|) B_ρ`, encrypts `ρ * q + m̃` with `Paillier.encrypt`, and combines
homomorphically via `lindellWordScaleAddC3`. -/
@[expose] noncomputable def lindellWordParty2Msg (n : ℕ) (pk : List Bool) (q B_ρ : ℕ)
    (cKey : List Bool) (x₂ k₂ r m' : ℕ) : ProbComp (Option (List Bool)) :=
  let N := ofBits pk
  match lindellWordMtilde q k₂ m', lindellWordVtilde q k₂ x₂ r with
  | some mTilde, some vTilde =>
    if (encNat N == pk) && Paillier.validCiphertext N cKey && decide (0 < B_ρ) then do
      let ρ ← ProbComp.sampleModNat (n + (encNat B_ρ).length) B_ρ
      let ctShift ← Paillier.encrypt n pk (ρ * q + mTilde)
      return lindellWordScaleAddC3 pk cKey ctShift vTilde
    else
      return none
  | _, _ => return none

/-- Word-level Party 1 signing finalization: validates canonical unit nonce share
`k₁ ∈ [1, q - 1]` coprime to `q`, decrypts `c₃` with `Paillier.decrypt` (enforcing canonical `sk`
and unit `c₃` framing with `1 < N` and `N.Coprime t`), reduces modulo `q`, multiplies by
`k₁⁻¹ mod q`, and returns `some s` iff `s ≠ 0` (`none` otherwise). -/
@[expose] def lindellWordParty1Finish (sk : List Bool) (q k₁ : ℕ) (c₃ : List Bool) : Option ℕ :=
  if 0 < k₁ ∧ k₁ < q ∧ k₁.Coprime q then
    (Paillier.decrypt sk c₃).bind fun mWord =>
      let s := PrimeOrderGroupFamily.invModNat q k₁ * (ofBits mWord % q) % q
      if s ≠ 0 then some s else none
  else
    none

/-- Word-level ECDSA signature `some (r, k⁻¹ * (m' + r * x) mod q)`: validates canonical unit key
`x ∈ [1, q - 1]` (`x.Coprime q`), canonical unit nonce `k ∈ [1, q - 1]` (`k.Coprime q`), canonical
nonzero `r ∈ [1, q - 1]`, and nonzero signature coordinate `s ≠ 0`, returning `none` otherwise. -/
@[expose] def ecdsaWordSign (q x k r m' : ℕ) : Option (ℕ × ℕ) :=
  if 0 < x ∧ x < q ∧ x.Coprime q ∧ 0 < k ∧ k < q ∧ k.Coprime q ∧ 0 < r ∧ r < q then
    let s := PrimeOrderGroupFamily.invModNat q k * ((m' + r * x) % q) % q
    if s ≠ 0 then some (r, s) else none
  else
    none

attribute [local fun_prop] ComputableInPolyTime.binary_gcd'

/-- `ecdsaWordSign` is computable in polynomial time over any `PrimeOrderGroupFamily`. -/
@[fun_prop]
theorem computableInPolyTime_ecdsaWordSign {F : PrimeOrderGroupFamily} {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {x k r m' : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc) (hx : ComputableInPolyTime x enc encNat)
    (hk : ComputableInPolyTime k enc encNat) (hr : ComputableInPolyTime r enc encNat)
    (hm : ComputableInPolyTime m' enc encNat) :
    ComputableInPolyTime (fun a => ecdsaWordSign (F.order (d a)) (x a) (k a) (r a) (m' a))
      enc (encOption (encProd encNat encNat)) := by
  have _ := F.computableInPolyTime_order_comp hd
  have _ := PrimeOrderGroupFamily.computableInPolyTime_invModNat F hd hk
  realize_ppt [ecdsaWordSign, Nat.Coprime]

/-- Word-level ECDSA nonce-point reconstruction `(s⁻¹ * m') • g + (s⁻¹ * r) • Q` from public key
word `pkWord`, message scalar `m'`, and signature coordinates `(r, s)` using `F.add` and `F.smul`.
Recovers `F.encode d (ecdsaRecoverNoncePoint (F.generator d) Q m' (r, s))` whenever `s ≠ 0`
(`ecdsaWordRecoverNoncePoint_eq`). -/
@[expose] def ecdsaWordRecoverNoncePoint (F : PrimeOrderGroupFamily) (d : F.Desc)
    (pkWord : List Bool) (m' r s : ℕ) : List Bool :=
  let q := F.order d
  let sInv := PrimeOrderGroupFamily.invModNat q s
  let u₁ := sInv * (m' % q) % q
  let u₂ := sInv * (r % q) % q
  F.add (d, F.smul (d, u₁, F.encode d (F.generator d)), F.smul (d, u₂, pkWord))

/-- `ecdsaWordRecoverNoncePoint` is uniformly computable in polynomial time over any
`PrimeOrderGroupFamily`. -/
@[fun_prop]
theorem computableInPolyTime_ecdsaWordRecoverNoncePoint {F : PrimeOrderGroupFamily} {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {pkWord : α → List Bool} {m' r s : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hpk : ComputableInPolyTime pkWord enc encBits)
    (hm : ComputableInPolyTime m' enc encNat) (hr : ComputableInPolyTime r enc encNat)
    (hs : ComputableInPolyTime s enc encNat) :
    ComputableInPolyTime
      (fun a => ecdsaWordRecoverNoncePoint F (d a) (pkWord a) (m' a) (r a) (s a))
      enc encBits := by
  have hq := F.computableInPolyTime_order_comp hd
  have hsInv := PrimeOrderGroupFamily.computableInPolyTime_invModNat F hd hs
  have hu₁ : ComputableInPolyTime (fun a =>
      PrimeOrderGroupFamily.invModNat (F.order (d a)) (s a) * (m' a % F.order (d a)) %
        F.order (d a)) enc encNat :=
    (hsInv.binary_mul' (hm.binary_mod' hq)).binary_mod' hq
  have hu₂ : ComputableInPolyTime (fun a =>
      PrimeOrderGroupFamily.invModNat (F.order (d a)) (s a) * (r a % F.order (d a)) %
        F.order (d a)) enc encNat :=
    (hsInv.binary_mul' (hr.binary_mod' hq)).binary_mod' hq
  exact F.computableInPolyTime_add_comp hd
    (F.computableInPolyTime_smul_comp hd hu₁ (F.computableInPolyTime_encode_generator hd))
    (F.computableInPolyTime_smul_comp hd hu₂ hpk)

/-- On an encoded public key `F.encode d Q` and canonical `ZMod (F.order d)` scalars with `s ≠ 0`,
`ecdsaWordRecoverNoncePoint` computes the encoded algebraic nonce point
`ecdsaRecoverNoncePoint (F.generator d) Q m' (r, s)`. -/
theorem ecdsaWordRecoverNoncePoint_eq (F : PrimeOrderGroupFamily) (d : F.Desc)
    (Q : F.Carrier d) (m' r s : ZMod (F.order d)) (hs : s ≠ 0) :
    ecdsaWordRecoverNoncePoint F d (F.encode d Q) m'.val r.val s.val =
      F.encode d (ecdsaRecoverNoncePoint (F.generator d) Q m' (r, s)) := by
  have hs' : ((s.val : ℕ) : ZMod (F.order d)) ≠ 0 := by rwa [ZMod.natCast_zmod_val]
  simp only [ecdsaWordRecoverNoncePoint, ecdsaRecoverNoncePoint, F.smul_encode, F.add_encode,
    ZMod.natCast_mod, Nat.cast_mul, PrimeOrderGroupFamily.invModNat_cast hs',
    ZMod.natCast_zmod_val]

/-- Casting `invModNat q u.val` into `ZMod q` equals `u⁻¹` for any unit `u : (ZMod q)ˣ`. -/
private theorem invModNat_unit_cast {q : ℕ} [Fact q.Prime] (u : (ZMod q)ˣ) :
    ((PrimeOrderGroupFamily.invModNat q (u : ZMod q).val : ℕ) : ZMod q) = (u : ZMod q)⁻¹ := by
  rw [PrimeOrderGroupFamily.invModNat_unit_val Fact.out, ZMod.natCast_zmod_val,
    Units.val_inv_eq_inv_val]

private theorem unit_val_bounds {q : ℕ} [Fact q.Prime] (u : (ZMod q)ˣ) :
    0 < (u : ZMod q).val ∧ (u : ZMod q).val < q ∧ (u : ZMod q).val.Coprime q :=
  ⟨ZMod.val_pos.mpr (Units.ne_zero u), ZMod.val_lt _, ZMod.val_coe_unit_coprime u⟩

private theorem lindellWordMtilde_eq {q : ℕ} [Fact q.Prime] (k₂ : (ZMod q)ˣ) (m' : ZMod q) :
    lindellWordMtilde q (k₂ : ZMod q).val m'.val = some (lindellMtilde k₂ m') := by
  rw [lindellWordMtilde, ite_eq_left (unit_val_bounds k₂)]
  congr 1
  rw [← ZMod.val_natCast]
  simp only [lindellMtilde, Nat.cast_mul, ZMod.natCast_mod, invModNat_unit_cast,
    ZMod.natCast_zmod_val]

private theorem lindellVtilde_pos {q : ℕ} [Fact q.Prime] (k₂ x₂ : (ZMod q)ˣ) {r : ZMod q}
    (hr : r ≠ 0) : 0 < lindellVtilde k₂ x₂ r :=
  ZMod.val_pos.mpr
    (mul_ne_zero (mul_ne_zero (inv_ne_zero (Units.ne_zero k₂)) hr) (Units.ne_zero x₂))

private theorem lindellWordVtilde_eq {q : ℕ} [Fact q.Prime] (k₂ x₂ : (ZMod q)ˣ) {r : ZMod q}
    (hr : r ≠ 0) :
    lindellWordVtilde q (k₂ : ZMod q).val (x₂ : ZMod q).val r.val =
      some (lindellVtilde k₂ x₂ r) := by
  obtain ⟨hk0, hklt, hkcop⟩ := unit_val_bounds k₂
  obtain ⟨hx0, hxlt, hxcop⟩ := unit_val_bounds x₂
  have hval : PrimeOrderGroupFamily.invModNat q (k₂ : ZMod q).val * r.val % q *
      (x₂ : ZMod q).val % q = lindellVtilde k₂ x₂ r := by
    rw [← ZMod.val_natCast]
    simp only [lindellVtilde, Nat.cast_mul, ZMod.natCast_mod, invModNat_unit_cast,
      ZMod.natCast_zmod_val]
  rw [lindellWordVtilde,
    ite_eq_left ⟨hk0, hklt, hkcop, hx0, hxlt, hxcop, ZMod.val_pos.mpr hr, ZMod.val_lt r⟩,
    hval, ite_eq_left (lindellVtilde_pos k₂ x₂ hr).ne']

/-- `ecdsaWordSign` on canonical `ZMod q` representatives matches field-level ECDSA signing
whenever both signature coordinates are nonzero, and returns `none` when `r = 0` or `s = 0`. -/
theorem ecdsaWordSign_eq {q : ℕ} [Fact q.Prime] (x k : (ZMod q)ˣ) (r m' : ZMod q) :
    let s : ZMod q := (k : ZMod q)⁻¹ * (m' + r * (x : ZMod q))
    ecdsaWordSign q (x : ZMod q).val (k : ZMod q).val r.val m'.val =
      if r ≠ 0 ∧ s ≠ 0 then some (r.val, s.val) else none := by
  intro s
  obtain ⟨hx0, hxlt, hxcop⟩ := unit_val_bounds x
  obtain ⟨hk0, hklt, hkcop⟩ := unit_val_bounds k
  by_cases hr : r = 0
  · subst hr
    simp [ecdsaWordSign]
  · have hsval : PrimeOrderGroupFamily.invModNat q (k : ZMod q).val *
        ((m'.val + r.val * (x : ZMod q).val) % q) % q = s.val := by
      rw [← ZMod.val_natCast]
      simp only [s, Nat.cast_mul, Nat.cast_add, ZMod.natCast_mod, invModNat_unit_cast,
        ZMod.natCast_zmod_val]
    rw [ecdsaWordSign,
      ite_eq_left ⟨hx0, hxlt, hxcop, hk0, hklt, hkcop, ZMod.val_pos.mpr hr, ZMod.val_lt r⟩,
      hsval]
    by_cases hs : s = 0
    · simp [hs]
    · simp [hr, hs, (ZMod.val_pos.mpr hs).ne']

private theorem lindellWordScaleAddC3_eq_encNat_val {N cKey cShift vTilde : ℕ}
    (hN : 1 < N) (hcKey_lt : cKey < N ^ 2) (hcKey_cop : cKey.Coprime N)
    (hcShift_lt : cShift < N ^ 2) (hcShift_cop : cShift.Coprime N) (hv : 0 < vTilde) :
    lindellWordScaleAddC3 (encNat N) (encNat cKey) (encNat cShift) vTilde =
      some (encNat (((cShift : ZMod (N ^ 2)) * (cKey : ZMod (N ^ 2)) ^ vTilde).val)) := by
  have hN0 : N ≠ 0 := by omega
  have hpow_lt : powMod (N ^ 2) cKey vTilde < N ^ 2 := by
    rw [powMod_of_ne_zero (pow_ne_zero 2 hN0)]
    exact Nat.mod_lt _ (pow_pos (Nat.pos_of_ne_zero hN0) 2)
  have hpow_cop : (powMod (N ^ 2) cKey vTilde).Coprime N :=
    (coprime_powMod (hcKey_cop.pow_right 2) vTilde).coprime_dvd_right (dvd_pow_self N two_ne_zero)
  simp only [lindellWordScaleAddC3, ofBits_encNat, beq_self_eq_true,
    Paillier.validCiphertext_encNat hN hcKey_lt hcKey_cop,
    Paillier.validCiphertext_encNat hN hcShift_lt hcShift_cop, hv, decide_true, Bool.and_self,
    ↓reduceIte, Paillier.addCiphertexts_encNat hcShift_lt hcShift_cop hpow_lt hpow_cop]
  congr 2
  rw [← ZMod.val_natCast]
  simp only [ZMod.natCast_mod, Nat.cast_mul, powMod_of_ne_zero (pow_ne_zero 2 hN0),
    Nat.cast_pow]

private theorem lindellWordParty2Msg_eval_zero_r (n : ℕ) (pk : List Bool) (q B_ρ : ℕ)
    (cKey : List Bool) (x₂ k₂ m' : ℕ) :
    ProbComp.eval (lindellWordParty2Msg n pk q B_ρ cKey x₂ k₂ 0 m') = PMF.pure none := by
  unfold lindellWordParty2Msg lindellWordVtilde
  cases lindellWordMtilde q k₂ m' <;> simp

/-- Exact word-level signing correctness: under `B_ρ * q + q ^ 2 ≤ d_p.modulus`, for every
`cKey` in the support of `Paillier.encrypt` of `x₁` and every `c₃Opt` in the support of
`lindellWordParty2Msg`:
1. `c₃Opt.isSome = decide (r ≠ 0)` (Party 2 produces a ciphertext iff `r ≠ 0`);
2. `c₃Opt.bind (lindellWordParty1Finish sk q k₁)` recovers `some s.val` when `r ≠ 0 ∧ s ≠ 0` and
   `none` otherwise, where `s = (k₁ * k₂)⁻¹ * (m' + r * (x₁ * x₂))`. -/
theorem lindellWordParty1Finish_mem_support_lindellWordParty2Msg {q : ℕ} [Fact q.Prime]
    (d_p : Desc) (n B_ρ : ℕ) [NeZero B_ρ] (hguard : B_ρ * q + q ^ 2 ≤ d_p.modulus)
    (x₁ k₁ x₂ k₂ : (ZMod q)ˣ) (r m' : ZMod q) {cKey : List Bool}
    {c₃Opt : Option (List Bool)}
    (hcKey : cKey ∈ (ProbComp.eval (Paillier.encrypt n (encNat d_p.modulus)
      (x₁ : ZMod q).val)).support)
    (hc₃ : c₃Opt ∈ (ProbComp.eval (lindellWordParty2Msg n (encNat d_p.modulus) q B_ρ cKey
      (x₂ : ZMod q).val (k₂ : ZMod q).val r.val m'.val)).support) :
    let s : ZMod q :=
      ((k₁ * k₂ : (ZMod q)ˣ) : ZMod q)⁻¹ * (m' + r * ((x₁ * x₂ : (ZMod q)ˣ) : ZMod q))
    c₃Opt.isSome = decide (r ≠ 0) ∧
    c₃Opt.bind (lindellWordParty1Finish (encProd encNat encNat (d_p.modulus, d_p.totient)) q
      (k₁ : ZMod q).val) =
      if r ≠ 0 ∧ s ≠ 0 then some s.val else none := by
  intro s
  by_cases hr : r = 0
  · subst hr
    rw [ZMod.val_zero, lindellWordParty2Msg_eval_zero_r, PMF.mem_support_pure_iff] at hc₃
    simp [hc₃]
  · obtain ⟨r_key, hr_key, rfl⟩ := Paillier.exists_of_mem_support_encrypt hcKey
    have hN0 : d_p.modulus ≠ 0 := NeZero.ne _
    have hB : 0 < B_ρ := NeZero.pos B_ρ
    simp only [lindellWordParty2Msg, lindellWordMtilde_eq, lindellWordVtilde_eq k₂ x₂ hr,
      ofBits_encNat, beq_self_eq_true,
      Paillier.validCiphertext_encNat d_p.one_lt_modulus (Paillier.ciphertext_lt hN0 _ _)
        (Paillier.coprime_ciphertext hr_key),
      hB, decide_true, Bool.and_self, ↓reduceIte, ProbComp.eval_bind,
      ProbComp.eval_sampleModNat] at hc₃
    supp_cases hc₃ with ⟨_, ⟨xρ, rfl⟩, ctShift, hctShift, rfl⟩
    obtain ⟨r₃, hr₃, rfl⟩ := Paillier.exists_of_mem_support_encrypt hctShift
    rw [lindellWordScaleAddC3_eq_encNat_val d_p.one_lt_modulus
      (Paillier.ciphertext_lt hN0 _ _) (Paillier.coprime_ciphertext hr_key)
      (Paillier.ciphertext_lt hN0 _ _) (Paillier.coprime_ciphertext hr₃)
      (lindellVtilde_pos k₂ x₂ hr)]
    simp only [hr, ne_eq, not_false_eq_true, decide_true, true_and, Option.isSome_some,
      Option.bind_some, lindellWordParty1Finish, ite_eq_left (unit_val_bounds k₁),
      Paillier.decrypt_encNat, d_p.totient_eq]
    rw [Paillier.decryptNat_eq d_p.one_lt_modulus d_p.coprime_totient (ZMod.val_lt _)
      (hr₃.mul_left (hr_key.pow_left (lindellVtilde k₂ x₂ r)))
      (m := xρ.val % B_ρ * q + lindellMtilde k₂ m' +
        lindellVtilde k₂ x₂ r * (x₁ : ZMod q).val) (by
        simp only [ZMod.natCast_zmod_val, Paillier.natCast_ciphertext hN0,
          Nat.cast_mul, Nat.cast_pow]
        rw [mul_pow (M := ZMod (d_p.modulus ^ 2)), mul_pow (M := ZMod (d_p.modulus ^ 2)),
          ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (x₁ : ZMod q).val, mul_comm d_p.modulus,
          pow_add]
        ring),
      Option.map_some, Option.bind_some, ofBits_encNat,
      Nat.mod_eq_of_lt (lindell_mta_no_wraparound (mTilde := lindellMtilde k₂ m')
        (vTilde := lindellVtilde k₂ x₂ r) ⟨xρ.val % B_ρ, Nat.mod_lt _ hB⟩
        (ZMod.val_lt _) (ZMod.val_lt _) (ZMod.val_lt _) hguard)]
    have hs_eq : PrimeOrderGroupFamily.invModNat q (k₁ : ZMod q).val *
        ((xρ.val % B_ρ * q + lindellMtilde k₂ m' +
          lindellVtilde k₂ x₂ r * (x₁ : ZMod q).val) % q) % q = s.val := by
      rw [← ZMod.val_natCast]
      simp only [s, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add, invModNat_unit_cast,
        ZMod.natCast_self, mul_zero, zero_add, lindellMtilde, lindellVtilde,
        ZMod.natCast_zmod_val, Units.val_mul, mul_inv]
      congr 1
      ring
    rw [hs_eq]
    by_cases hs : s = 0
    · simp [hs]
    · simp [hs, (ZMod.val_pos.mpr hs).ne']

end WordSigning

/-! ### 2. Protocol Parameters and Word-Level Corrupt-Party-1 Statistical Simulation -/

section WordParamsAndParty1

/-- Protocol-only polynomial-time parameters for word-level Lindell '17 signing over a
`PrimeOrderGroupFamily`, separating public protocol parameters (`rxWord`, `blindingBound`) from
session-level runtime inputs (corrupt shares `(x₁, k₁)` and potentially post-keygen messages `m'`).
The blinding bound `blindingBound n d` is encoded in binary (`encNat`) so exponentially large
blinding ranges (such as `q * 2 ^ n`) remain polynomial-time computable. -/
structure LindellWordParams (F : PrimeOrderGroupFamily) where
  /-- Polynomial-time word projection representing the ECDSA `x`-coordinate map `rx` on encoded
  group elements (read modulo `F.order d`). -/
  rxWord : F.Desc → List Bool → ℕ
  /-- Blinding bound `B_ρ` at security parameter `n` and group `d` (positive, binary-encoded). -/
  blindingBound : ℕ → F.Desc → ℕ
  /-- Blinding bound is positive at every security parameter and group description. -/
  blindingBound_pos : ∀ n d, 0 < blindingBound n d
  /-- `rxWord` is computable in polynomial time. -/
  computableInPolyTime_rxWord :
    ComputableInPolyTime (fun p : F.Desc × List Bool => rxWord p.1 p.2)
      (encProd F.encDesc encBits) encNat
  /-- Blinding bound is computable in polynomial time from unary `n` and `d` (binary output). -/
  computableInPolyTime_blindingBound :
    ComputableInPolyTime (fun p : ℕ × F.Desc => blindingBound p.1 p.2)
      (encProd encUnary F.encDesc) encNat

instance {F : PrimeOrderGroupFamily} (params : LindellWordParams F) (n : ℕ) (d : F.Desc) :
    NeZero (params.blindingBound n d) := ⟨(params.blindingBound_pos n d).ne'⟩

/-- Composition rule: `params.blindingBound` on computed `(n, d)` is computable in polynomial time.
-/
@[fun_prop] theorem LindellWordParams.computableInPolyTime_blindingBound_comp
    {F : PrimeOrderGroupFamily} (params : LindellWordParams F) {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {d : α → F.Desc}
    (hn : ComputableInPolyTime n enc encUnary) (hd : ComputableInPolyTime d enc F.encDesc) :
    ComputableInPolyTime (fun a => params.blindingBound (n a) (d a)) enc encNat :=
  params.computableInPolyTime_blindingBound.comp (hn.prod hd)

/-- The `rx` projection induced by `params.rxWord` on group elements of `F.Carrier d`. -/
@[expose] def LindellWordParams.rx {F : PrimeOrderGroupFamily} (params : LindellWordParams F)
    (d : F.Desc) (P : F.Carrier d) : ZMod (F.order d) :=
  (params.rxWord d (F.encode d P) : ZMod (F.order d))

/-- Maximum fiber cardinality of `params.rx d` over all nonzero session nonces
`k ∈ (ZMod (F.order d))ˣ`. Controls both `r = 0` and post-keygen `s = 0` abort probabilities
without commuting the secret key draw past the nonce draw. -/
@[expose] noncomputable def LindellWordParams.rxMaxFiberCard {F : PrimeOrderGroupFamily}
    (params : LindellWordParams F) (d : F.Desc) : ℕ :=
  Finset.univ.sup fun c : ZMod (F.order d) =>
    (Finset.univ.filter fun k : (ZMod (F.order d))ˣ =>
      params.rx d ((k : ZMod (F.order d)) • F.generator d) = c).card

/-- Every fiber of `params.rx d` over `(ZMod (F.order d))ˣ` has cardinality at most
`params.rxMaxFiberCard d`. -/
theorem LindellWordParams.card_rx_fiber_le_rxMaxFiberCard {F : PrimeOrderGroupFamily}
    (params : LindellWordParams F) (d : F.Desc) (c : ZMod (F.order d)) :
    (Finset.univ.filter fun k : (ZMod (F.order d))ˣ =>
      params.rx d ((k : ZMod (F.order d)) • F.generator d) = c).card ≤
      params.rxMaxFiberCard d :=
  Finset.le_sup (f := fun a : ZMod (F.order d) =>
    (Finset.univ.filter fun k : (ZMod (F.order d))ˣ =>
      params.rx d ((k : ZMod (F.order d)) • F.generator d) = a).card) (Finset.mem_univ c)

/-- Because `F.order d` is prime (`≥ 2`), `(ZMod (F.order d))ˣ` is nonempty and hence
`1 ≤ params.rxMaxFiberCard d`. -/
theorem LindellWordParams.one_le_rxMaxFiberCard {F : PrimeOrderGroupFamily}
    (params : LindellWordParams F) (d : F.Desc) :
    1 ≤ params.rxMaxFiberCard d := by
  let c := params.rx d (((1 : (ZMod (F.order d))ˣ) : ZMod (F.order d)) • F.generator d)
  have hmem : (1 : (ZMod (F.order d))ˣ) ∈ Finset.univ.filter fun k : (ZMod (F.order d))ˣ =>
      params.rx d ((k : ZMod (F.order d)) • F.generator d) = c := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, c]
  exact (Finset.one_le_card.mpr ⟨1, hmem⟩).trans (params.card_rx_fiber_le_rxMaxFiberCard d c)

/-- When `params.rx d` is injective on `F.Carrier d`, every nonce fiber has size at most `1`, so
`params.rxMaxFiberCard d = 1`. -/
theorem LindellWordParams.rxMaxFiberCard_eq_one_of_injective {F : PrimeOrderGroupFamily}
    (params : LindellWordParams F) (d : F.Desc) (hinj : Function.Injective (params.rx d)) :
    params.rxMaxFiberCard d = 1 := by
  refine le_antisymm ?_ (params.one_le_rxMaxFiberCard d)
  refine Finset.sup_le fun c _ => Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ => ?_
  have h1 := (Finset.mem_filter.mp hk₁).2
  have h2 := (Finset.mem_filter.mp hk₂).2
  exact Units.ext (F.smul_generator_injective d (hinj (h1.trans h2.symm)))

/-- When `params.rx d` is constant, all `F.order d - 1` nonzero nonces collapse into a single
fiber, so `params.rxMaxFiberCard d = F.order d - 1`. -/
theorem LindellWordParams.rxMaxFiberCard_of_const {F : PrimeOrderGroupFamily}
    (params : LindellWordParams F) (d : F.Desc) (c : ZMod (F.order d))
    (hconst : ∀ P, params.rx d P = c) :
    params.rxMaxFiberCard d = F.order d - 1 := by
  have hcard : Fintype.card (ZMod (F.order d))ˣ = F.order d - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime (F.prime_order d)]
  refine le_antisymm (Finset.sup_le fun a _ => ?_) ?_
  · exact (Finset.card_le_univ _).trans_eq hcard
  · have hfilt : (Finset.univ.filter fun k : (ZMod (F.order d))ˣ =>
        params.rx d ((k : ZMod (F.order d)) • F.generator d) = c) = Finset.univ :=
      Finset.filter_true_of_mem fun k _ => hconst _
    simpa only [hfilt, Finset.card_univ, hcard] using params.card_rx_fiber_le_rxMaxFiberCard d c

private theorem LindellWordParams.rxWord_mod_eq {F : PrimeOrderGroupFamily}
    (params : LindellWordParams F) (d : F.Desc) (P : F.Carrier d) :
    params.rxWord d (F.encode d P) % F.order d = (params.rx d P).val := by
  simp only [LindellWordParams.rx, ZMod.val_natCast]

/-- Single-session **semi-honest** word-level Corrupt-Party-1 view including Party 1's
Paillier key pair `(paillierPk, paillierSk)` and `cKey`, public ECDSA points (omitting Party 2's
Schnorr PoK transcripts for `Q₂`/`R₂`), resulting signature `(sigR, sigS)` (`none` on `r = 0` or
`s = 0` abort), and Party 2's optional ciphertext `c3` (`none` on invalid or degenerate inputs). -/
@[ext] structure LindellSemiHonestParty1WordView where
  /-- Encoded Paillier public key `encNat N`. -/
  paillierPk : List Bool
  /-- Encoded Paillier secret key `encProd encNat encNat (N, φ(N))`. -/
  paillierSk : List Bool
  /-- Party 1's key ciphertext `c_key`. -/
  cKey : List Bool
  /-- Encoded joint public key `Q`. -/
  pk : List Bool
  /-- Encoded Party 2 key share `Q₂`. -/
  pk2 : List Bool
  /-- Encoded joint nonce point `R`. -/
  noncePoint : List Bool
  /-- Encoded Party 2 nonce share `R₂`. -/
  noncePoint2 : List Bool
  /-- Signature `r`-coordinate modulo `q`. -/
  sigR : ℕ
  /-- Validated nonzero signature `s`-coordinate modulo `q` (`none` on abort). -/
  sigS : Option ℕ
  /-- Party 2's Paillier ciphertext `c₃` (`none` on abort). -/
  c3 : Option (List Bool)

/-- Canonical framed bit-string encoding of `LindellSemiHonestParty1WordView`. -/
enc_structure encLindellSemiHonestParty1WordView : LindellSemiHonestParty1WordView where
  paillierPk : encBits,
  paillierSk : encBits,
  cKey : encBits,
  pk : encBits,
  pk2 : encBits,
  noncePoint : encBits,
  noncePoint2 : encBits,
  sigR : encNat,
  sigS : (encOption encNat),
  c3 : (encOption encBits)

/-- Word-level PPT simulated ciphertext `c₃` for Corrupt Party 1: validates canonical Paillier
public key `pk = encNat N` (`1 < N`), `0 < B_ρ`, and canonical unit `k₁ ∈ [1, q - 1]` coprime to
`q`, then draws `ρ` via `sampleModNat`, encrypts `ρ * q + (k₁ * s) mod q` with `Paillier.encrypt`,
and wraps the result in `some` (returning `pure none` on malformed parameters). -/
@[expose] noncomputable def lindellWordParty1SimC3 (n : ℕ) (pk : List Bool) (q B_ρ k₁ s : ℕ) :
    ProbComp (Option (List Bool)) :=
  let N := ofBits pk
  if (encNat N == pk) && decide (1 < N ∧ 0 < B_ρ ∧ 0 < k₁ ∧ k₁ < q ∧ k₁.Coprime q) then do
    let ρ ← ProbComp.sampleModNat (n + (encNat B_ρ).length) B_ρ
    let ct ← Paillier.encrypt n pk (ρ * q + k₁ * s % q)
    return some ct
  else
    return none

@[local fun_prop]
private theorem isPPTOn_lindellWordParty1SimC3 {α : Type} {enc : α ↪ List Bool}
    {n q B_ρ k₁ s : α → ℕ} {pk : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary) (hpk : ComputableInPolyTime pk enc encBits)
    (hq : ComputableInPolyTime q enc encNat) (hB : ComputableInPolyTime B_ρ enc encNat)
    (hk₁ : ComputableInPolyTime k₁ enc encNat) (hs : ComputableInPolyTime s enc encNat) :
    IsPPTOn enc (encOption encBits)
      (fun a => lindellWordParty1SimC3 (n a) (pk a) (q a) (B_ρ a) (k₁ a) (s a)) := by
  have _ := @isPPTOn_sampleModNat
  have _ := Paillier.isPPTOn_encrypt
  have _ : ComputableInPolyTime (fun a => (encNat (ofBits (pk a)) : List Bool)) enc encBits :=
    (by realize_ppt : ComputableInPolyTime (fun a => ofBits (pk a)) enc encNat).encoding_comp
  realize_ppt [lindellWordParty1SimC3, Nat.Coprime]

/-- Schedule-independent runtime input bundle for `lindellWordParty1RuntimeSim`: security parameter
`secParam`, public group parameters `desc`, blinding bound `blindingBound`, runtime corrupt shares
`(corruptKeyShare, corruptNonceShare)`, runtime (possibly post-keygen) message scalar `msg`,
Party 1's Paillier key pair `(paillierPk, paillierSk)` and key ciphertext `cKey`, and the ideal
ECDSA functionality's public output `(pk, sig)`. -/
@[ext] structure LindellParty1RuntimeSimInput (F : PrimeOrderGroupFamily) where
  /-- Unary security parameter `n`. -/
  secParam : ℕ
  /-- Public prime-order group parameters `d`. -/
  desc : F.Desc
  /-- Binary-encoded blinding bound `B_ρ`. -/
  blindingBound : ℕ
  /-- Corrupt Party 1's runtime secret key share `x₁`. -/
  corruptKeyShare : ℕ
  /-- Corrupt Party 1's runtime ephemeral nonce share `k₁`. -/
  corruptNonceShare : ℕ
  /-- Runtime hashed message scalar `m'` (may depend on `pk`). -/
  msg : ℕ
  /-- Encoded Paillier public key `encNat N`. -/
  paillierPk : List Bool
  /-- Encoded Paillier secret key `encProd encNat encNat (N, φ(N))`. -/
  paillierSk : List Bool
  /-- Party 1's key ciphertext `c_key`. -/
  cKey : List Bool
  /-- Encoded joint ECDSA public key `Q`. -/
  pk : List Bool
  /-- Optional ideal ECDSA signature `(r, s)` (`none` on abort). -/
  sig : Option (ℕ × ℕ)

/-- Canonical framed bit-string encoding of `LindellParty1RuntimeSimInput F`. -/
enc_structure encLindellParty1RuntimeSimInput (F : PrimeOrderGroupFamily) :
    LindellParty1RuntimeSimInput F where
  secParam : encUnary,
  desc : F.encDesc,
  blindingBound : encNat,
  corruptKeyShare : encNat,
  corruptNonceShare : encNat,
  msg : encNat,
  paillierPk : encBits,
  paillierSk : encBits,
  cKey : encBits,
  pk : encBits,
  sig : (encOption (encProd encNat encNat))

/-- Schedule-independent secret-free PPT semi-honest Corrupt-Party-1 simulator: reads runtime
`(B_ρ, x₁, k₁, m')`, `(n, d, pk, sk, cKey)`, and the public ideal ECDSA output `(pkWord, sig)` on
its input tape (with no access to `x` or `k`), sets `Q₂ = x₁⁻¹ • Q`; on valid `sig = some (r, s)`
recovers `R` via `ecdsaWordRecoverNoncePoint`, sets `R₂ = k₁⁻¹ • R`, and samples `c₃` via
`lindellWordParty1SimC3`; otherwise emits the deterministic abort view. -/
@[expose] noncomputable def lindellWordParty1RuntimeSim (F : PrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (B_ρ x₁ k₁ m' : ℕ) (pk sk cKey pkWord : List Bool)
    (sig : Option (ℕ × ℕ)) : ProbComp LindellSemiHonestParty1WordView := do
  let q := F.order d
  let x₁' := x₁ % q
  let k₁' := k₁ % q
  let m'' := m' % q
  let pk2Word := F.smul (d, PrimeOrderGroupFamily.invModNat q x₁', pkWord)
  match sig with
  | some (r, s) =>
    if 0 < r ∧ r < q ∧ 0 < s ∧ s < q then
      let nonceWord := ecdsaWordRecoverNoncePoint F d pkWord m'' r s
      let nonce2Word := F.smul (d, PrimeOrderGroupFamily.invModNat q k₁', nonceWord)
      let c₃ ← lindellWordParty1SimC3 n pk q B_ρ k₁' s
      return ⟨pk, sk, cKey, pkWord, pk2Word, nonceWord, nonce2Word, r, some s, c₃⟩
    else
      let zeroWord := F.smul (d, 0, F.encode d (F.generator d))
      return ⟨pk, sk, cKey, pkWord, pk2Word, zeroWord, zeroWord, 0, none, none⟩
  | none =>
    let zeroWord := F.smul (d, 0, F.encode d (F.generator d))
    return ⟨pk, sk, cKey, pkWord, pk2Word, zeroWord, zeroWord, 0, none, none⟩

/-- One schedule-independent uniform strict PPT machine realizes `lindellWordParty1RuntimeSim` on
`LindellParty1RuntimeSimInput F`, reading runtime `(B_ρ, x₁, k₁, m')` from its input tape without
access to the secret key `x` or session nonce `k`. -/
theorem isPPTOn_lindellWordParty1RuntimeSim (F : PrimeOrderGroupFamily) :
    IsPPTOn (encLindellParty1RuntimeSimInput F) encLindellSemiHonestParty1WordView
      (fun inp : LindellParty1RuntimeSimInput F =>
        lindellWordParty1RuntimeSim F inp.secParam inp.desc inp.blindingBound inp.corruptKeyShare
          inp.corruptNonceShare inp.msg inp.paillierPk inp.paillierSk inp.cKey inp.pk inp.sig) := by
  let isValid (inp : LindellParty1RuntimeSimInput F) : Prop :=
    inp.sig.elim false (fun _ => true) = true ∧ 0 < (inp.sig.getD (0, 0)).1 ∧
      (inp.sig.getD (0, 0)).1 < F.order inp.desc ∧
      0 < (inp.sig.getD (0, 0)).2 ∧ (inp.sig.getD (0, 0)).2 < F.order inp.desc
  have hsig : ComputableInPolyTime (fun inp : LindellParty1RuntimeSimInput F => inp.sig)
      (encLindellParty1RuntimeSimInput F) (encOption (encProd encNat encNat)) := by realize_ppt
  have hpair := hsig.optionGetDWithInput (.const (0, 0))
  have _ := hsig.optionElimWithInput (encC := encBool) (.const false) (body := fun _ _ => true)
    (.const true)
  have hvalid :
      ComputableInPolyTime (fun inp : LindellParty1RuntimeSimInput F => decide (isValid inp))
        (encLindellParty1RuntimeSimInput F) encBool := by
    dsimp only [isValid]
    realize_ppt
  have hc3 : IsPPTOn (encLindellParty1RuntimeSimInput F) (encOption encBits)
      (fun inp : LindellParty1RuntimeSimInput F =>
        if isValid inp then lindellWordParty1SimC3 inp.secParam inp.paillierPk (F.order inp.desc)
          inp.blindingBound (inp.corruptNonceShare % F.order inp.desc) (inp.sig.getD (0, 0)).2
        else pure none) :=
    IsPPTOn.ite hvalid (isPPTOn_lindellWordParty1SimC3 (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) hpair.snd')
      (ComputableInPolyTime.const none).isPPTOn
  have _ := hpair.comp (.fst (encLindellParty1RuntimeSimInput F) (encOption encBits))
  have hasm :
      ComputableInPolyTime (fun q : LindellParty1RuntimeSimInput F × Option (List Bool) =>
      let inp := q.1
      let d := inp.desc
      let qOrd := F.order d
      let rs := inp.sig.getD (0, 0)
      let pk2 := F.smul (d, PrimeOrderGroupFamily.invModNat qOrd (inp.corruptKeyShare % qOrd),
        inp.pk)
      let z := F.smul (d, 0, F.encode d (F.generator d))
      if isValid inp then
        let nonce := ecdsaWordRecoverNoncePoint F d inp.pk (inp.msg % qOrd) rs.1 rs.2
        LindellSemiHonestParty1WordView.mk inp.paillierPk inp.paillierSk inp.cKey inp.pk pk2 nonce
          (F.smul (d, PrimeOrderGroupFamily.invModNat qOrd (inp.corruptNonceShare % qOrd), nonce))
          rs.1 (some rs.2) q.2
      else
        LindellSemiHonestParty1WordView.mk inp.paillierPk inp.paillierSk inp.cKey inp.pk pk2 z z 0
          none none)
      (encProd (encLindellParty1RuntimeSimInput F) (encOption encBits))
      encLindellSemiHonestParty1WordView :=
    ComputableInPolyTime.ite_decide (hvalid.comp (.fst _ _))
      (encLindellSemiHonestParty1WordView_mk_polyTime (by realize_ppt) (by realize_ppt)
        (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
        (by realize_ppt) (by realize_ppt) (by realize_ppt))
      (encLindellSemiHonestParty1WordView_mk_polyTime (by realize_ppt) (by realize_ppt)
        (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
        (.const 0) (.const none) (.const none))
  exact (hc3.keep_input.map hasm).congr fun ⟨n, d, B, x₁, k₁, m', pk, sk, cKey, pkWord, sig⟩ => by
    rcases sig with _ | ⟨r, s⟩
    · simp only [lindellWordParty1RuntimeSim, isValid, Option.elim_none, Bool.false_eq_true,
        false_and, ↓reduceIte, pmf_norm]
    · simp only [lindellWordParty1RuntimeSim, isValid, Option.elim_some, Option.getD_some, true_and]
      split_ifs with h
      · simp only [pmf_norm, ← PMF.bind_pure_comp, Function.comp_def, Option.elim_some,
          Option.getD_some, true_and, h, ↓reduceIte]
      · simp only [pmf_norm, Option.elim_some, Option.getD_some, true_and, h, ↓reduceIte]

/-- Post-keygen, runtime-share **semi-honest** word-level Corrupt-Party-1 real view: given protocol
parameters `params`, public group `d`, Party 1's key pair `(pk, sk)`, `cKey`, runtime corrupt
shares `(x₁, k₁)`, and an arbitrary post-keygen message selector `msgFn : List Bool → ℕ`, honest
Party 2 draws `x₂`, computes `pkWord = (x₁ * x₂) • g`, evaluates `m' = msgFn pkWord % q` *after*
key generation, draws `k₂`, computes `c₃` via `lindellWordParty2Msg`, and Party 1 finishes `s`. -/
@[expose] noncomputable def lindellWordPostKeygenRealView (F : PrimeOrderGroupFamily)
    (params : LindellWordParams F) (n : ℕ) (d : F.Desc) (pk sk cKey : List Bool)
    (x₁ k₁ : ℕ) (msgFn : List Bool → ℕ) : ProbComp LindellSemiHonestParty1WordView := do
  let q := F.order d
  let gWord := F.encode d (F.generator d)
  let x₁' := x₁ % q
  let k₁' := k₁ % q
  let x₂ ← F.sampleNonzeroExp n d
  let pkWord := F.smul (d, x₁' * x₂ % q, gWord)
  let pk2Word := F.smul (d, x₂, gWord)
  let m' := msgFn pkWord % q
  let k₂ ← F.sampleNonzeroExp n d
  let nonceWord := F.smul (d, k₁' * k₂ % q, gWord)
  let nonce2Word := F.smul (d, k₂, gWord)
  let r := params.rxWord d nonceWord % q
  let c₃ ← lindellWordParty2Msg n pk q (params.blindingBound n d) cKey x₂ k₂ r m'
  let s := c₃.bind (lindellWordParty1Finish sk q k₁')
  return ⟨pk, sk, cKey, pkWord, pk2Word, nonceWord, nonce2Word, r, s, c₃⟩

/-- Secret-hiding word-level ideal ECDSA functionality with post-keygen message selection `msgFn`:
samples secret key `x`, exposes `pkWord = x • g` to `msgFn` to obtain `m' = msgFn pkWord % q`,
then samples nonce `k` and returns only public `(pkWord, sig)` (`none` on `r = 0 ∨ s = 0`). -/
@[expose] noncomputable def ecdsaWordPostKeygenIdeal (F : PrimeOrderGroupFamily)
    (params : LindellWordParams F) (n : ℕ) (d : F.Desc) (msgFn : List Bool → ℕ) :
    ProbComp (List Bool × Option (ℕ × ℕ)) := do
  let q := F.order d
  let gWord := F.encode d (F.generator d)
  let x ← F.sampleNonzeroExp n d
  let pkWord := F.smul (d, x, gWord)
  let m' := msgFn pkWord % q
  let k ← F.sampleNonzeroExp n d
  let nonceWord := F.smul (d, k, gWord)
  let r := params.rxWord d nonceWord % q
  return (pkWord, ecdsaWordSign q x k r m')

/-- Factored post-keygen ideal-world view: runs `ecdsaWordPostKeygenIdeal` and passes public
`(pkWord, sig)` together with runtime `(B_ρ, x₁, k₁, msgFn pkWord)` to the single
schedule-independent simulator `lindellWordParty1RuntimeSim`. -/
@[expose] noncomputable def lindellWordPostKeygenSimView (F : PrimeOrderGroupFamily)
    (params : LindellWordParams F) (n : ℕ) (d : F.Desc) (pk sk cKey : List Bool)
    (x₁ k₁ : ℕ) (msgFn : List Bool → ℕ) : ProbComp LindellSemiHonestParty1WordView := do
  let (pkWord, sig) ← ecdsaWordPostKeygenIdeal F params n d msgFn
  lindellWordParty1RuntimeSim F n d (params.blindingBound n d) x₁ k₁ (msgFn pkWord)
    pk sk cKey pkWord sig

/-- Randomized-share post-keygen real view ensemble: draws `d ← setup n`,
`(pk, sk) ← Paillier.keyGen gen n`, randomized semi-honest Party 1 shares
`x₁, k₁ ← F.sampleNonzeroExp n d`, `cKey ← Paillier.encrypt n pk x₁`, and runs
`lindellWordPostKeygenRealView` for arbitrary post-keygen message selector `msgFn n d`, encoding
`(d, x₁, k₁, v)`. -/
@[expose] noncomputable def lindellWordPostKeygenRealEnsemble (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (gen : ℕ → ProbComp Desc) (params : LindellWordParams F)
    (msgFn : ℕ → F.Desc → List Bool → ℕ) (n : ℕ) : PMF (List Bool) :=
  (setup n).bind fun d =>
    ProbComp.eval do
      let (pk, sk) ← Paillier.keyGen gen n
      let x₁ ← F.sampleNonzeroExp n d
      let k₁ ← F.sampleNonzeroExp n d
      let cKey ← Paillier.encrypt n pk x₁
      let v ← lindellWordPostKeygenRealView F params n d pk sk cKey x₁ k₁ (msgFn n d)
      return encProd F.encDesc (encProd encNat (encProd encNat encLindellSemiHonestParty1WordView))
        (d, x₁, k₁, v)

/-- Randomized-share post-keygen factored ideal ensemble paired with the single schedule-independent
simulator `lindellWordParty1RuntimeSim` (via `lindellWordPostKeygenSimView`), encoding
`(d, x₁, k₁, v)`. -/
@[expose] noncomputable def lindellWordPostKeygenSimEnsemble (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (gen : ℕ → ProbComp Desc) (params : LindellWordParams F)
    (msgFn : ℕ → F.Desc → List Bool → ℕ) (n : ℕ) : PMF (List Bool) :=
  (setup n).bind fun d =>
    ProbComp.eval do
      let (pk, sk) ← Paillier.keyGen gen n
      let x₁ ← F.sampleNonzeroExp n d
      let k₁ ← F.sampleNonzeroExp n d
      let cKey ← Paillier.encrypt n pk x₁
      let v ← lindellWordPostKeygenSimView F params n d pk sk cKey x₁ k₁ (msgFn n d)
      return encProd F.encDesc (encProd encNat (encProd encNat encLindellSemiHonestParty1WordView))
        (d, x₁, k₁, v)

/-- Blinding with `sampleModNat (n + |B_ρ|) B_ρ` followed by `Paillier.encrypt` is within
`6 / 2 ^ n` (`1 / 2 ^ n` from `sampleModNat` plus `5 / 2 ^ n` from `Paillier.encrypt`) of
uniform `Fin B_ρ` blinding followed by encoded `paillierEncrypt`. -/
private theorem closeTo_sampleModNat_paillierEncrypt (d_p : Desc) (n q B_ρ m : ℕ) [NeZero B_ρ]
    (hsize : n ≤ d_p.p.size ∧ n ≤ d_p.q.size) :
    CloseTo
      ((ProbComp.eval (ProbComp.sampleModNat (n + (encNat B_ρ).length) B_ρ)).bind fun ρ =>
        ProbComp.eval (Paillier.encrypt n (encNat d_p.modulus) (ρ * q + m)))
      (((PMF.uniformOfFintype (Fin B_ρ)).map Fin.val).bind fun ρ =>
        (ProbComp.eval (paillierEncrypt d_p.modulus ((ρ * q + m : ℕ) : ZMod d_p.modulus))).map
          fun c : (ZMod (d_p.modulus ^ 2))ˣ => encNat (c : ZMod (d_p.modulus ^ 2)).val)
      (6 / 2 ^ n) := by
  refine (((Game.closeTo_iff_forall_advantage_bind_le (ε := (1 : ℝ≥0) / 2 ^ n)).2 fun test => by
      simpa only [PMF.bind_map, Function.comp_def, PMF.uniformOfFintype_fin_bind] using
        Game.advantage_sampleModNat_zmod_le B_ρ n test).bind fun ρ _ =>
    Paillier.closeTo_encrypt_paillierEncrypt d_p n (ρ * q + m) hsize).mono (le_of_eq ?_)
  simp only [ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_one, ENNReal.coe_pow,
    ENNReal.coe_ofNat, ← ENNReal.add_div]
  norm_num

/-- Statistical closeness bridge for Party 2's word-level ciphertext `lindellWordParty2Msg` vs
`lindellWordParty1SimC3` (tracked in #13744): for any nonzero `r ≠ 0`, bridging both sides to the
algebraic Paillier ciphertext laws via `Paillier.closeTo_encrypt_paillierEncrypt` and applying
`lindell_semiHonest_party1_c3_stat_sim_le` yields error at most `q / B_ρ + 12 / 2 ^ n` (and at
`B_ρ = 0`, both sides deterministically abort to `PMF.pure none`). -/
theorem closeTo_lindellWordParty2Msg_simC3 {q : ℕ} [Fact q.Prime] (d_p : Desc) (n B_ρ : ℕ)
    (hsize : n ≤ d_p.p.size ∧ n ≤ d_p.q.size)
    (x₁ k₁ x₂ k₂ : (ZMod q)ˣ) (r m' : ZMod q) (hr : r ≠ 0) {cKey : List Bool}
    (hcKey : cKey ∈ (ProbComp.eval (Paillier.encrypt n (encNat d_p.modulus)
      (x₁ : ZMod q).val)).support) :
    let s : ZMod q :=
      ((k₁ * k₂ : (ZMod q)ˣ) : ZMod q)⁻¹ * (m' + r * ((x₁ * x₂ : (ZMod q)ˣ) : ZMod q))
    CloseTo
      (ProbComp.eval (lindellWordParty2Msg n (encNat d_p.modulus) q B_ρ cKey
        (x₂ : ZMod q).val (k₂ : ZMod q).val r.val m'.val))
      (ProbComp.eval (lindellWordParty1SimC3 n (encNat d_p.modulus) q B_ρ
        (k₁ : ZMod q).val s.val))
      ((q : ℝ≥0∞) / B_ρ + 12 / 2 ^ n) := by
  intro s
  rcases eq_or_ne B_ρ 0 with rfl | hB0
  · rw [lindellWordParty2Msg, lindellWordMtilde_eq, lindellWordVtilde_eq k₂ x₂ hr,
      lindellWordParty1SimC3]
    simp only [lt_self_iff_false, and_false, false_and, decide_false, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure]
    exact (CloseTo.refl _).mono zero_le
  let _ : NeZero B_ρ := ⟨hB0⟩
  obtain ⟨r_key, hr_key, rfl⟩ := Paillier.exists_of_mem_support_encrypt hcKey
  let cKey_unit : (ZMod (d_p.modulus ^ 2))ˣ :=
    oneAddPowHom d_p.modulus (.ofAdd ((x₁ : ZMod q).val : ZMod d_p.modulus)) *
      powSelfHom d_p.modulus (ZMod.unitOfCoprime r_key hr_key)
  have hreal := (closeTo_sampleModNat_paillierEncrypt d_p n q B_ρ (lindellMtilde k₂ m') hsize).map
    (lindellWordScaleAddC3 (encNat d_p.modulus)
      (encNat (Paillier.ciphertext d_p.modulus (x₁ : ZMod q).val r_key)) · (lindellVtilde k₂ x₂ r))
  have hmid := (closeTo_of_dist_le (ε := (q : ℝ≥0) / B_ρ) (by
    simpa only [NNReal.coe_div, NNReal.coe_natCast] using
      lindell_semiHonest_party1_c3_stat_sim_le d_p.modulus B_ρ (x₁ := x₁) (c_key := cKey_unit)
        (mem_support_paillierEncrypt.2 ⟨ZMod.unitOfCoprime r_key hr_key, rfl⟩)
        x₂ k₁ k₂ r m')).map fun c : (ZMod (d_p.modulus ^ 2))ˣ =>
    some (encNat (c : ZMod (d_p.modulus ^ 2)).val)
  have hsim := ((closeTo_sampleModNat_paillierEncrypt d_p n q B_ρ ((k₁ : ZMod q) * s).val
    hsize).map Option.some).symm
  have hks : (k₁ : ZMod q).val * s.val % q = ((k₁ : ZMod q) * s).val := by
    rw [← ZMod.val_natCast (n := q), Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  simp only [lindellWordParty1SimC3, lindellWordParty2Msg, lindellWordMtilde_eq,
    lindellWordVtilde_eq k₂ x₂ hr, ofBits_encNat, beq_self_eq_true,
    decide_eq_true (And.intro d_p.one_lt_modulus (And.intro (NeZero.pos B_ρ) (unit_val_bounds k₁))),
    Paillier.validCiphertext_encNat d_p.one_lt_modulus (Paillier.ciphertext_lt (NeZero.ne _) _ _)
      (Paillier.coprime_ciphertext hr_key),
    decide_eq_true (NeZero.pos B_ρ), Bool.and_self, ↓reduceIte, hks, pmf_norm]
  simp only [lindellParty1SimC3, lindellParty1SimSPrime, ← PMF.bind_pure_comp, Function.comp_def,
    pmf_norm] at hreal hmid hsim
  refine ((hreal.trans (δ := (((q : ℝ≥0) / B_ρ : ℝ≥0) : ℝ≥0∞)) ?_).trans hsim).mono (le_of_eq ?_)
  · convert hmid using 1
    simp only [lindellParty1RealC3, paillierEncrypt, ProbComp.eval_uniform, lindellParty2Msg,
      ← PMF.bind_pure_comp, Function.comp_def, pmf_norm]
    refine congrArg _ (funext fun ρ => congrArg _ (funext fun r₃ => congrArg PMF.pure ?_))
    let cShift_unit : (ZMod (d_p.modulus ^ 2))ˣ :=
      oneAddPowHom d_p.modulus (.ofAdd (((ρ : ℕ) * q + lindellMtilde k₂ m' : ℕ) :
        ZMod d_p.modulus)) * powSelfHom d_p.modulus r₃
    rw [lindellWordScaleAddC3_eq_encNat_val d_p.one_lt_modulus
      (Paillier.ciphertext_lt (NeZero.ne _) _ _) (Paillier.coprime_ciphertext hr_key)
      (ZMod.val_lt (cShift_unit : ZMod (d_p.modulus ^ 2)))
      ((ZMod.val_coe_unit_coprime cShift_unit).coprime_dvd_right (dvd_pow_self _ two_ne_zero))
      (lindellVtilde_pos k₂ x₂ hr)]
    congr 3
    simp only [ZMod.natCast_zmod_val, Paillier.natCast_ciphertext (NeZero.ne _),
      lindellEvalC3, cKey_unit, cShift_unit, oneAddPowHom_apply, toAdd_ofAdd, ZMod.val_natCast,
      ← oneAddUnit_pow_mod, powSelfHom_apply, Units.val_mul, Units.val_pow_eq_pow_val,
      coe_oneAddUnit, coe_liftUnit, ZMod.coe_unitOfCoprime, ← ZMod.natCast_pow_self_mod]
    ring
  · simp only [ENNReal.coe_div (Nat.cast_ne_zero.mpr hB0), ENNReal.coe_natCast]
    rw [add_comm ((6 : ℝ≥0∞) / 2 ^ n), add_assoc, ← ENNReal.add_div]
    norm_num

/-- Word-level Corrupt-Party-1 real view continuation parameterized by runtime shares `(x₁, k₁)`,
post-keygen message selector `msgFn`, and natural honest scalars `(x₂v, k₂v)`. -/
private noncomputable def party1RealRaw (F : PrimeOrderGroupFamily) (params : LindellWordParams F)
    (n : ℕ) (d : F.Desc) (pk sk cKey : List Bool) (x₁ k₁ : ℕ) (msgFn : List Bool → ℕ)
    (x₂v k₂v : ℕ) : PMF LindellSemiHonestParty1WordView :=
  let q := F.order d
  let gWord := F.encode d (F.generator d)
  let pkWord := F.smul (d, x₁ % q * x₂v % q, gWord)
  let nonceWord := F.smul (d, k₁ % q * k₂v % q, gWord)
  let r := params.rxWord d nonceWord % q
  ProbComp.eval do
    let c₃ ← lindellWordParty2Msg n pk q (params.blindingBound n d) cKey x₂v k₂v r
      (msgFn pkWord % q)
    return ⟨pk, sk, cKey, pkWord, F.smul (d, x₂v, gWord), nonceWord, F.smul (d, k₂v, gWord), r,
      c₃.bind (lindellWordParty1Finish sk q (k₁ % q)), c₃⟩

/-- Word-level Corrupt-Party-1 simulated view continuation parameterized by runtime shares
`(x₁, k₁)`, post-keygen message selector `msgFn`, and ideal-functionality scalars `(xv, kv)`
passed only through `ecdsaWordPostKeygenIdeal` and `lindellWordParty1RuntimeSim`. -/
private noncomputable def party1SimRaw (F : PrimeOrderGroupFamily) (params : LindellWordParams F)
    (n : ℕ) (d : F.Desc) (pk sk cKey : List Bool) (x₁ k₁ : ℕ) (msgFn : List Bool → ℕ)
    (xv kv : ℕ) : PMF LindellSemiHonestParty1WordView :=
  let q := F.order d
  let gWord := F.encode d (F.generator d)
  let pkWord := F.smul (d, xv, gWord)
  let nonceWord := F.smul (d, kv, gWord)
  let r := params.rxWord d nonceWord % q
  ProbComp.eval (lindellWordParty1RuntimeSim F n d (params.blindingBound n d) x₁ k₁ (msgFn pkWord)
    pk sk cKey pkWord (ecdsaWordSign q xv kv r (msgFn pkWord % q)))

/-- Word-level Corrupt-Party-1 real view body at exact uniform `(x₂, k₂)`. -/
private noncomputable def party1RealBody (F : PrimeOrderGroupFamily) (params : LindellWordParams F)
    (n : ℕ) (d : F.Desc) (pk sk cKey : List Bool) (x₁ k₁ : (ZMod (F.order d))ˣ)
    (msgFn : List Bool → ℕ) (x₂ k₂ : (ZMod (F.order d))ˣ) :
    PMF LindellSemiHonestParty1WordView :=
  let Q := lindellJointPublicKey (F.generator d) x₁ x₂
  let Q₂ := ecdsaPublicKey (F.generator d) x₂
  let m' : ZMod (F.order d) := (msgFn (F.encode d Q) : ZMod (F.order d))
  let R := ((k₁ * k₂ : (ZMod (F.order d))ˣ) : ZMod (F.order d)) • F.generator d
  let R₂ := (k₂ : ZMod (F.order d)) • F.generator d
  let r := params.rx d R
  let s := (ecdsaSign (F.generator d) (params.rx d) (x₁ * x₂) (k₁ * k₂) m').2
  let sOpt : Option ℕ := if r ≠ 0 ∧ s ≠ 0 then some s.val else none
  (ProbComp.eval (lindellWordParty2Msg n pk (F.order d) (params.blindingBound n d) cKey
    (x₂ : ZMod (F.order d)).val (k₂ : ZMod (F.order d)).val r.val m'.val)).map fun c₃ =>
    ⟨pk, sk, cKey, F.encode d Q, F.encode d Q₂, F.encode d R, F.encode d R₂, r.val, sOpt, c₃⟩

/-- Word-level Corrupt-Party-1 simulated view body at exact uniform `(x, k)`: reconstructs `R`
from `(pkWord, sig)` on `r ≠ 0 ∧ s ≠ 0`, and emits the deterministic abort view otherwise. -/
private noncomputable def party1SimBody (F : PrimeOrderGroupFamily) (params : LindellWordParams F)
    (n : ℕ) (d : F.Desc) (pk sk cKey : List Bool) (x₁ k₁ : (ZMod (F.order d))ˣ)
    (msgFn : List Bool → ℕ) (x k : (ZMod (F.order d))ˣ) :
    PMF LindellSemiHonestParty1WordView :=
  let Q := ecdsaPublicKey (F.generator d) x
  let Q₂ := (x₁ : ZMod (F.order d))⁻¹ • Q
  let m' : ZMod (F.order d) := (msgFn (F.encode d Q) : ZMod (F.order d))
  let R := (k : ZMod (F.order d)) • F.generator d
  let R₂ := (k₁ : ZMod (F.order d))⁻¹ • R
  let r := params.rx d R
  let s := (ecdsaSign (F.generator d) (params.rx d) x k m').2
  if r ≠ 0 ∧ s ≠ 0 then
    (ProbComp.eval (lindellWordParty1SimC3 n pk (F.order d) (params.blindingBound n d)
      (k₁ : ZMod (F.order d)).val s.val)).map fun c₃ =>
      ⟨pk, sk, cKey, F.encode d Q, F.encode d Q₂, F.encode d R, F.encode d R₂,
        r.val, some s.val, c₃⟩
  else
    PMF.pure ⟨pk, sk, cKey, F.encode d Q, F.encode d Q₂, F.encode d 0, F.encode d 0, 0, none, none⟩

/-- Replacing two sequential `F.sampleNonzeroExp` draws by exact uniform `(ZMod q)ˣ` draws incurs
`CloseTo` error at most `2 / 2 ^ n`. -/
private theorem closeTo_two_unit_draws {α : Type} (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (k : ℕ → ℕ → PMF α) (k' : (ZMod (F.order d))ˣ → (ZMod (F.order d))ˣ → PMF α)
    (hk : ∀ a b : (ZMod (F.order d))ˣ,
      k (a : ZMod (F.order d)).val (b : ZMod (F.order d)).val = k' a b) :
    CloseTo
      ((ProbComp.eval (F.sampleNonzeroExp n d)).bind fun a =>
        (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun b => k a b)
      ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun a =>
        (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun b => k' a b)
      (2 / 2 ^ n) := by
  have hu := (F.closeTo_sampleNonzeroExp_units n d).map ZMod.val
  rw [PMF.map_comp, (PMF.map_congr_on_support _ (ZMod.val ∘ Nat.cast) id fun r hr =>
    ZMod.val_natCast_of_lt (F.mem_support_sampleNonzeroExp n d hr).2).trans (PMF.map_id _),
    PMF.map_comp] at hu
  have h := hu.bind fun a _ => hu.bind_left (k a)
  simp only [PMF.bind_map, Function.comp_def, hk] at h
  refine h.mono (le_of_eq ?_)
  simp only [ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_one, ENNReal.coe_pow,
    ENNReal.coe_ofNat, ← ENNReal.add_div]
  norm_num

private theorem mod_order_eq_unit_val {q : ℕ} [Fact q.Prime] {x : ℕ} (hx : (x : ZMod q) ≠ 0) :
    x % q = (Units.mk0 (x : ZMod q) hx : ZMod q).val := by
  simp only [Units.val_mk0, ZMod.val_natCast]

private theorem unit_val_of_mem_sampleNonzeroExp (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {x : ℕ} (hx : x ∈ (ProbComp.eval (F.sampleNonzeroExp n d)).support) :
    (Units.mk0 (x : ZMod (F.order d)) (F.natCast_ne_zero_of_mem_sampleNonzeroExp n d hx) :
      ZMod (F.order d)).val = x := by
  rw [Units.val_mk0, ZMod.val_natCast_of_lt (F.mem_support_sampleNonzeroExp n d hx).2]

private theorem party1RealRaw_eq_body (F : PrimeOrderGroupFamily) (params : LindellWordParams F)
    (n : ℕ) (d : F.Desc) (d_p : Desc)
    (hguard : params.blindingBound n d * F.order d + (F.order d) ^ 2 ≤ d_p.modulus)
    {x₁ k₁ : ℕ} (hx₁ : (x₁ : ZMod (F.order d)) ≠ 0) (hk₁ : (k₁ : ZMod (F.order d)) ≠ 0)
    (msgFn : List Bool → ℕ) {cKey : List Bool}
    (hcKey : cKey ∈ (ProbComp.eval (Paillier.encrypt n (encNat d_p.modulus)
      (x₁ % F.order d))).support)
    (x₂ k₂ : (ZMod (F.order d))ˣ) :
    party1RealRaw F params n d (encNat d_p.modulus)
        (encProd encNat encNat (d_p.modulus, d_p.totient)) cKey x₁ k₁ msgFn
        (x₂ : ZMod (F.order d)).val (k₂ : ZMod (F.order d)).val =
      party1RealBody F params n d (encNat d_p.modulus)
        (encProd encNat encNat (d_p.modulus, d_p.totient)) cKey
        (Units.mk0 (x₁ : ZMod (F.order d)) hx₁) (Units.mk0 (k₁ : ZMod (F.order d)) hk₁)
        msgFn x₂ k₂ := by
  rw [mod_order_eq_unit_val hx₁] at hcKey
  simp only [party1RealRaw, party1RealBody, mod_order_eq_unit_val hx₁, mod_order_eq_unit_val hk₁,
    ← ZMod.val_natCast, F.smul_encode, Nat.cast_mul, ZMod.natCast_zmod_val, Units.val_mul,
    params.rxWord_mod_eq, lindellJointPublicKey, ecdsaPublicKey, ecdsaSign, ← PMF.bind_pure_comp,
    Function.comp_def, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun c₃ hc₃ => ?_
  have hfin := (lindellWordParty1Finish_mem_support_lindellWordParty2Msg d_p n
    (params.blindingBound n d) hguard (Units.mk0 (x₁ : ZMod (F.order d)) hx₁)
    (Units.mk0 (k₁ : ZMod (F.order d)) hk₁) x₂ k₂ _
    ((msgFn (F.encode d (((Units.mk0 (x₁ : ZMod (F.order d)) hx₁ : ZMod (F.order d)) *
      (x₂ : ZMod (F.order d))) • F.generator d)) : ℕ) : ZMod (F.order d)) hcKey hc₃).2
  simp only [Units.val_mul] at hfin
  rw [hfin]
  congr 2

private theorem party1SimRaw_eq_body (F : PrimeOrderGroupFamily) (params : LindellWordParams F)
    (n : ℕ) (d : F.Desc) (pk sk cKey : List Bool)
    {x₁ k₁ : ℕ} (hx₁ : (x₁ : ZMod (F.order d)) ≠ 0) (hk₁ : (k₁ : ZMod (F.order d)) ≠ 0)
    (msgFn : List Bool → ℕ) (x k : (ZMod (F.order d))ˣ) :
    party1SimRaw F params n d pk sk cKey x₁ k₁ msgFn
        (x : ZMod (F.order d)).val (k : ZMod (F.order d)).val =
      party1SimBody F params n d pk sk cKey
        (Units.mk0 (x₁ : ZMod (F.order d)) hx₁) (Units.mk0 (k₁ : ZMod (F.order d)) hk₁)
        msgFn x k := by
  simp only [party1SimRaw, party1SimBody, lindellWordParty1RuntimeSim, ecdsaPublicKey,
    mod_order_eq_unit_val hx₁, mod_order_eq_unit_val hk₁, F.smul_encode, ZMod.natCast_zmod_val,
    ← ZMod.val_natCast (n := F.order d) (msgFn _), invModNat_unit_cast, params.rxWord_mod_eq,
    ecdsaWordSign_eq, Nat.cast_zero, zero_smul]
  dsimp only [ecdsaSign, ecdsaPublicKey]
  by_cases h : params.rx d ((k : ZMod (F.order d)) • F.generator d) ≠ 0 ∧ (k : ZMod (F.order d))⁻¹ *
      ((msgFn (F.encode d ((x : ZMod (F.order d)) • F.generator d)) : ZMod (F.order d)) +
        params.rx d ((k : ZMod (F.order d)) • F.generator d) * (x : ZMod (F.order d))) ≠ 0
  · have hrec := ecdsaRecoverNoncePoint_ecdsaSign (F.generator d) (params.rx d) x k _ h.2
    dsimp only [ecdsaSign, ecdsaPublicKey] at hrec
    simp only [eq_true h, ↓reduceIte, ZMod.val_pos.mpr h.1, ZMod.val_lt, ZMod.val_pos.mpr h.2,
      and_self, ecdsaWordRecoverNoncePoint_eq _ _ _ _ _ _ h.2, hrec, F.smul_encode,
      invModNat_unit_cast, pmf_norm, ← PMF.bind_pure_comp, Function.comp_def]
  · simp only [eq_false h, ↓reduceIte, ProbComp.eval_pure]

/-- For any fixed secret key `x` and arbitrary (possibly key-dependent) message `m'`, at most
`2 * params.rxMaxFiberCard d` nonces `k ∈ (ZMod (F.order d))ˣ` trigger `r = 0` or `s = 0`. -/
theorem LindellWordParams.card_badNonce_le_two_mul_rxMaxFiberCard {F : PrimeOrderGroupFamily}
    (params : LindellWordParams F) (d : F.Desc) (x : (ZMod (F.order d))ˣ)
    (m' : ZMod (F.order d)) :
    (Finset.univ.filter fun k : (ZMod (F.order d))ˣ =>
      params.rx d ((k : ZMod (F.order d)) • F.generator d) = 0 ∨
        (ecdsaSign (F.generator d) (params.rx d) x k m').2 = 0).card ≤
      2 * params.rxMaxFiberCard d := by
  let q := F.order d
  let c : ZMod q := -(m' * (x : ZMod q)⁻¹)
  have hsub : (Finset.univ.filter fun k : (ZMod q)ˣ =>
      params.rx d ((k : ZMod q) • F.generator d) = 0 ∨
        (ecdsaSign (F.generator d) (params.rx d) x k m').2 = 0) ⊆
      (Finset.univ.filter fun k : (ZMod q)ˣ => params.rx d ((k : ZMod q) • F.generator d) = 0) ∪
      (Finset.univ.filter fun k : (ZMod q)ˣ => params.rx d ((k : ZMod q) • F.generator d) = c) := by
    intro k hk
    rcases (Finset.mem_filter.mp hk).2 with hr0 | hs0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hr0⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩)
      have hmul := eq_neg_of_add_eq_zero_right
        ((mul_eq_zero.mp hs0).resolve_left (inv_ne_zero (Units.ne_zero k)))
      simpa only [c, mul_assoc, mul_inv_cancel₀ (Units.ne_zero x), mul_one, neg_mul] using
        congrArg (· * (x : ZMod q)⁻¹) hmul
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    ((add_le_add (params.card_rx_fiber_le_rxMaxFiberCard d 0)
      (params.card_rx_fiber_le_rxMaxFiberCard d c)).trans_eq (two_mul _).symm))

/-- On non-aborting `(x, k)` (`r ≠ 0 ∧ s ≠ 0`), reindexed `party1RealBody` is within
`q / B_ρ + 12 / 2 ^ n` of `party1SimBody`. -/
private theorem closeTo_party1RealBody_simBody_of_good (F : PrimeOrderGroupFamily)
    (params : LindellWordParams F) (n : ℕ) (d : F.Desc) (d_p : Desc)
    (hsize : n ≤ d_p.p.size ∧ n ≤ d_p.q.size) (x₁ k₁ : (ZMod (F.order d))ˣ)
    (msgFn : List Bool → ℕ) {cKey : List Bool}
    (hcKey : cKey ∈ (ProbComp.eval (Paillier.encrypt n (encNat d_p.modulus)
      (x₁ : ZMod (F.order d)).val)).support)
    {x k : (ZMod (F.order d))ˣ}
    (hr : params.rx d ((k : ZMod (F.order d)) • F.generator d) ≠ 0)
    (hs : (ecdsaSign (F.generator d) (params.rx d) x k
      (msgFn (F.encode d ((x : ZMod (F.order d)) • F.generator d)) : ZMod (F.order d))).2 ≠ 0) :
    CloseTo
      (party1RealBody F params n d (encNat d_p.modulus)
        (encProd encNat encNat (d_p.modulus, d_p.totient)) cKey x₁ k₁ msgFn
        (x₁⁻¹ * x) (k₁⁻¹ * k))
      (party1SimBody F params n d (encNat d_p.modulus)
        (encProd encNat encNat (d_p.modulus, d_p.totient)) cKey x₁ k₁ msgFn x k)
      ((F.order d : ℝ≥0∞) / params.blindingBound n d + 12 / 2 ^ n) := by
  simp only [party1RealBody, party1SimBody, lindellJointPublicKey, ecdsaPublicKey,
    mul_inv_cancel_left, smul_smul, ← Units.val_inv_eq_inv_val, ← Units.val_mul]
  rw [ite_eq_left ⟨hr, hs⟩, ite_eq_left ⟨hr, hs⟩]
  have hc3 := closeTo_lindellWordParty2Msg_simC3 d_p n (params.blindingBound n d) hsize
    x₁ k₁ (x₁⁻¹ * x) (k₁⁻¹ * k) _
    (msgFn (F.encode d ((x : ZMod (F.order d)) • F.generator d)) : ZMod (F.order d)) hr hcKey
  simp only [mul_inv_cancel_left] at hc3
  exact hc3.map _

/-- Post-keygen, runtime-share semi-honest Corrupt-Party-1 session statistical simulation bound
(tracked in #13744): for any protocol parameters `params`, public group `d`, `n`-bit balanced
modulus `d_p` satisfying `B_ρ * q + q ^ 2 ≤ d_p.modulus`, arbitrary runtime nonzero shares
`(x₁, k₁)` with honest `cKey`, and **any** post-keygen message selector `msgFn : List Bool → ℕ`,
the real view is within `q / B_ρ + 16 / 2 ^ n + 2 * params.rxMaxFiberCard d / (q - 1)` of the
factored ideal view `lindellWordPostKeygenSimView` (invoking the single schedule-independent
simulator `lindellWordParty1RuntimeSim`), without commuting the key draw `x` past the nonce draw
`k`. -/
theorem closeTo_lindellWordPostKeygenRealView_simView (F : PrimeOrderGroupFamily)
    (params : LindellWordParams F) (n : ℕ) (d : F.Desc) (d_p : Desc)
    (hsize : n ≤ d_p.p.size ∧ n ≤ d_p.q.size)
    (hguard : params.blindingBound n d * F.order d + (F.order d) ^ 2 ≤ d_p.modulus)
    {x₁ k₁ : ℕ} (hx₁ : (x₁ : ZMod (F.order d)) ≠ 0) (hk₁ : (k₁ : ZMod (F.order d)) ≠ 0)
    (msgFn : List Bool → ℕ) {cKey : List Bool}
    (hcKey : cKey ∈ (ProbComp.eval (Paillier.encrypt n (encNat d_p.modulus)
      (x₁ % F.order d))).support) :
    CloseTo
      (ProbComp.eval (lindellWordPostKeygenRealView F params n d (encNat d_p.modulus)
        (encProd encNat encNat (d_p.modulus, d_p.totient)) cKey x₁ k₁ msgFn))
      (ProbComp.eval (lindellWordPostKeygenSimView F params n d (encNat d_p.modulus)
        (encProd encNat encNat (d_p.modulus, d_p.totient)) cKey x₁ k₁ msgFn))
      (((F.order d : ℝ≥0) / params.blindingBound n d + 16 / 2 ^ n +
        (2 * params.rxMaxFiberCard d : ℝ≥0) / ((F.order d - 1 : ℕ) : ℝ≥0) : ℝ≥0)) := by
  let q := F.order d
  let U := (ZMod q)ˣ
  let pk := encNat d_p.modulus
  let sk := encProd encNat encNat (d_p.modulus, d_p.totient)
  let x₁u : U := Units.mk0 (x₁ : ZMod q) hx₁
  let k₁u : U := Units.mk0 (k₁ : ZMod q) hk₁
  let ε : ℝ≥0∞ := (q : ℝ≥0∞) / params.blindingBound n d + 12 / 2 ^ n
  let abort : ℝ≥0∞ := ((2 * params.rxMaxFiberCard d : ℕ) : ℝ≥0∞) / ((q - 1 : ℕ) : ℝ≥0∞)
  rw [show ProbComp.eval (lindellWordPostKeygenRealView F params n d pk sk cKey x₁ k₁ msgFn) =
      (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun a =>
        (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun b =>
          party1RealRaw F params n d pk sk cKey x₁ k₁ msgFn a b
      by simp only [lindellWordPostKeygenRealView, party1RealRaw, pmf_norm],
    show ProbComp.eval (lindellWordPostKeygenSimView F params n d pk sk cKey x₁ k₁ msgFn) =
      (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun a =>
        (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun b =>
          party1SimRaw F params n d pk sk cKey x₁ k₁ msgFn a b
      by simp only [lindellWordPostKeygenSimView, ecdsaWordPostKeygenIdeal, party1SimRaw, pmf_norm]]
  have hreal_hop := closeTo_two_unit_draws F n d (party1RealRaw F params n d pk sk cKey x₁ k₁ msgFn)
    (party1RealBody F params n d pk sk cKey x₁u k₁u msgFn)
    (party1RealRaw_eq_body F params n d d_p hguard hx₁ hk₁ msgFn hcKey)
  have hsim_hop := (closeTo_two_unit_draws F n d (party1SimRaw F params n d pk sk cKey x₁ k₁ msgFn)
    (party1SimBody F params n d pk sk cKey x₁u k₁u msgFn)
    (party1SimRaw_eq_body F params n d pk sk cKey hx₁ hk₁ msgFn)).symm
  conv at hreal_hop =>
    arg 2
    rw [← PMF.uniformOfFintype_bind_equiv (Equiv.mulLeft x₁u⁻¹)]
    enter [2, x]
    rw [← PMF.uniformOfFintype_bind_equiv (Equiv.mulLeft k₁u⁻¹)]
  simp only [Equiv.coe_mulLeft] at hreal_hop
  refine ((hreal_hop.trans (δ := ε + abort) ?_).trans hsim_hop).mono (le_of_eq ?_)
  · refine CloseTo.bind_right (PMF.uniformOfFintype U) fun x _ => ?_
    let badK : Set U := {k : U | params.rx d ((k : ZMod q) • F.generator d) = 0 ∨
      (ecdsaSign (F.generator d) (params.rx d) x k
        (msgFn (F.encode d ((x : ZMod q) • F.generator d)) : ZMod q)).2 = 0}
    refine (CloseTo.bind_of_bad (PMF.uniformOfFintype U) badK (δ := ε) fun k _ hk => ?_).mono ?_
    · rw [Set.mem_ofPred_eq, not_or] at hk
      exact closeTo_party1RealBody_simBody_of_good F params n d d_p hsize x₁u k₁u msgFn
        (by simpa only [x₁u, Units.val_mk0, ZMod.val_natCast] using hcKey) hk.1 hk.2
    · rw [PMF.toOuterMeasure_uniformOfFintype, ZMod.card_units_eq_totient,
        Nat.totient_prime (F.prime_order d), ← div_eq_mul_inv, add_comm ε]
      simp only [abort, badK, Set.mem_ofPred_eq]
      gcongr
      exact_mod_cast params.card_badNonce_le_two_mul_rxMaxFiberCard d x _
  · have hqm1 : ((q - 1 : ℕ) : ℝ≥0) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt (F.prime_order d).one_lt)
    have hB0 : (params.blindingBound n d : ℝ≥0) ≠ 0 :=
      Nat.cast_ne_zero.mpr (params.blindingBound_pos n d).ne'
    simp only [ENNReal.coe_add, ENNReal.coe_div hB0, ENNReal.coe_div (pow_ne_zero _ two_ne_zero),
      ENNReal.coe_div hqm1, ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_pow,
      ENNReal.coe_ofNat, ε, abort, q, Nat.cast_mul, Nat.cast_ofNat]
    calc (2 : ℝ≥0∞) / 2 ^ n + (((F.order d : ℝ≥0∞) / params.blindingBound n d + 12 / 2 ^ n) +
          (2 * params.rxMaxFiberCard d : ℝ≥0∞) / ((F.order d - 1 : ℕ) : ℝ≥0∞)) + 2 / 2 ^ n
        = (F.order d : ℝ≥0∞) / params.blindingBound n d + (2 / 2 ^ n + 12 / 2 ^ n + 2 / 2 ^ n) +
            (2 * params.rxMaxFiberCard d : ℝ≥0∞) / ((F.order d - 1 : ℕ) : ℝ≥0∞) := by ac_rfl
      _ = _ := by
          rw [← ENNReal.add_div, ← ENNReal.add_div]
          norm_num

/-- Randomized-share post-keygen asymptotic simulation theorem (tracked in #13744): over any group
setup `setup : ℕ → PMF F.Desc`, `n`-bit balanced moduli satisfying `B_ρ * q + q ^ 2 ≤ N`,
negligible bounds on `q / B_ρ` and `params.rxMaxFiberCard d / q` across `(setup n).support` (which
automatically controls `1 / q` since `1 ≤ rxMaxFiberCard d`), and **any** post-keygen message
selector `msgFn : ℕ → F.Desc → List Bool → ℕ`, the randomized-share real and factored ideal-world
ensembles (invoking the single schedule-independent simulator `lindellWordParty1RuntimeSim`) are
`StatisticallyIndistinguishable`. -/
theorem lindell_semiHonest_party1_postKeygen_stat_indistinguishable (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (gen : ℕ → ProbComp Desc) (params : LindellWordParams F)
    (msgFn : ℕ → F.Desc → List Bool → ℕ)
    (hsize : ∀ n, ∀ d_p ∈ (ProbComp.eval (gen n)).support,
      n ≤ d_p.p.size ∧ n ≤ d_p.q.size)
    (hguard : ∀ n, ∀ d ∈ (setup n).support, ∀ d_p ∈ (ProbComp.eval (gen n)).support,
      params.blindingBound n d * F.order d + (F.order d) ^ 2 ≤ d_p.modulus)
    {ε_stat ε_rx : ℕ → ℝ≥0}
    (hstat_neg : Negligible ε_stat)
    (hstat : ∀ n, ∀ d ∈ (setup n).support,
      (F.order d : ℝ≥0) / params.blindingBound n d ≤ ε_stat n)
    (hrx_neg : Negligible ε_rx)
    (hrx : ∀ n, ∀ d ∈ (setup n).support,
      (params.rxMaxFiberCard d : ℝ≥0) / F.order d ≤ ε_rx n) :
    StatisticallyIndistinguishable
      (lindellWordPostKeygenRealEnsemble F setup gen params msgFn)
      (lindellWordPostKeygenSimEnsemble F setup gen params msgFn) := by
  have hdyad : Negligible fun n => (16 : ℝ≥0) / 2 ^ n := by negligible
  have hneg : Negligible fun n => ε_stat n + 16 / 2 ^ n + 4 * ε_rx n :=
    (hstat_neg.add hdyad).add (hrx_neg.const_mul 4)
  refine ⟨_, hneg, fun n => ?_⟩
  simp only [lindellWordPostKeygenRealEnsemble, lindellWordPostKeygenSimEnsemble, Paillier.keyGen,
    pmf_norm]
  peel_binds d d_p x₁ k₁ cKey
  have hq2 : 2 ≤ F.order d := (F.prime_order d).two_le
  have hq0 : (F.order d : ℝ≥0) ≠ 0 := by positivity
  have hqm1 : ((F.order d - 1 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hx₁_ne : (x₁ : ZMod (F.order d)) ≠ 0 :=
    F.natCast_ne_zero_of_mem_sampleNonzeroExp n d x₁_mem
  have hk₁_ne : (k₁ : ZMod (F.order d)) ≠ 0 :=
    F.natCast_ne_zero_of_mem_sampleNonzeroExp n d k₁_mem
  have hcKey' : cKey ∈ (ProbComp.eval (Paillier.encrypt n (encNat d_p.modulus)
      (x₁ % F.order d))).support := by
    rw [Nat.mod_eq_of_lt (F.mem_support_sampleNonzeroExp n d x₁_mem).2]
    exact cKey_mem
  have habort : (2 * params.rxMaxFiberCard d : ℝ≥0) / ((F.order d - 1 : ℕ) : ℝ≥0) ≤ 4 * ε_rx n := by
    have hstep : (2 * params.rxMaxFiberCard d : ℝ≥0) / ((F.order d - 1 : ℕ) : ℝ≥0) ≤
        4 * ((params.rxMaxFiberCard d : ℝ≥0) / F.order d) := by
      rw [div_le_iff₀ (pos_iff_ne_zero.mpr hqm1), mul_div_assoc', div_mul_eq_mul_div,
        le_div_iff₀ (pos_iff_ne_zero.mpr hq0)]
      have hq_le : F.order d ≤ 2 * (F.order d - 1) := by omega
      have hnat : 2 * params.rxMaxFiberCard d * F.order d ≤
          4 * params.rxMaxFiberCard d * (F.order d - 1) :=
        (Nat.mul_le_mul_left _ hq_le).trans_eq (by ring)
      exact_mod_cast hnat
    exact hstep.trans (mul_le_mul_of_nonneg_left (hrx n d d_mem) zero_le)
  refine ((closeTo_lindellWordPostKeygenRealView_simView F params n d d_p (hsize n d_p d_p_mem)
      (hguard n d d_mem d_p d_p_mem) hx₁_ne hk₁_ne (msgFn n d) hcKey').map
    fun v => encProd F.encDesc (encProd encNat (encProd encNat encLindellSemiHonestParty1WordView))
      (d, x₁, k₁, v)).mono ?_
  exact ENNReal.coe_le_coe.mpr (add_le_add (add_le_add (hstat n d d_mem) le_rfl) habort)

private theorem constRx_realView_event_eq_one (F : PrimeOrderGroupFamily)
    (params : LindellWordParams F) (n : ℕ) (d : F.Desc) (pk sk cKey : List Bool) (x₁ k₁ : ℕ)
    (hconst : ∀ P, params.rx d P = 1) (msgFn : List Bool → ℕ) :
    (ProbComp.eval (lindellWordPostKeygenRealView F params n d pk sk cKey x₁ k₁
      msgFn)).toOuterMeasure {v : LindellSemiHonestParty1WordView | v.sigR = 1} = 1 := by
  refine (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr fun v hv => ?_
  supp_cases hv [lindellWordPostKeygenRealView] with ⟨_, _, _, _, _, _, rfl⟩
  simp only [Set.mem_ofPred_eq, F.smul_encode, params.rxWord_mod_eq, hconst, ZMod.val_one]

private theorem constRx_simView_event_eq_zero (F : PrimeOrderGroupFamily)
    (params : LindellWordParams F) (n : ℕ) (d : F.Desc) (pk sk cKey : List Bool) (x₁ k₁ : ℕ)
    (hconst : ∀ P, params.rx d P = 1) (msgFn : List Bool → ℕ)
    (hmsg : ∀ x : ZMod (F.order d),
      (msgFn (F.encode d (x • F.generator d)) : ZMod (F.order d)) = -x) :
    (ProbComp.eval (lindellWordPostKeygenSimView F params n d pk sk cKey x₁ k₁
      msgFn)).toOuterMeasure {v : LindellSemiHonestParty1WordView | v.sigR = 1} = 0 := by
  let q := F.order d
  rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
  intro v hv hE
  supp_cases hv [lindellWordPostKeygenSimView, ecdsaWordPostKeygenIdeal] with
    ⟨⟨pkW, sig⟩, ⟨x, hx, k, hk, hpair⟩, hv'⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair.symm
  have hsig : ecdsaWordSign q x k
      (params.rxWord d (F.smul (d, k, F.encode d (F.generator d))) % q)
      (msgFn (F.smul (d, x, F.encode d (F.generator d))) % q) = none := by
    rw [F.smul_encode, F.smul_encode, params.rxWord_mod_eq, hconst,
      ← unit_val_of_mem_sampleNonzeroExp F n d hx, ← unit_val_of_mem_sampleNonzeroExp F n d hk,
      ← ZMod.val_natCast (n := q) (msgFn _), ecdsaWordSign_eq]
    simp only [hmsg, ZMod.natCast_zmod_val, Units.val_mk0, one_mul, neg_add_cancel, mul_zero,
      ne_eq, not_true_eq_false, and_false, ↓reduceIte]
  rw [hsig, lindellWordParty1RuntimeSim, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hv'
  subst hv'
  exact Nat.zero_ne_one hE

/-- **Post-keygen counterexample (constant `rx ≡ 1` fails simulation with distance `1`)**:
whenever `params.rx d` is identically `1` (so no nonce maps to `0`, yet `rxMaxFiberCard = q - 1`),
there exists a post-keygen message selector `msgFn` (choosing `m' = -x` from `Q = F.encode d
(x • g)`) forcing `s = k⁻¹ * (m' + 1 * x) = 0` for every nonce `k`. For arbitrary
`(pk, sk, cKey)` and runtime shares `(x₁, k₁)`, every real view has `sigR = 1`, whereas every
simulated view has `sigR = 0`, so no `ε < 1` satisfies `CloseTo`. This witnesses why bounding only
the zero-`r` fiber is unsound for post-keygen messages and why `rxMaxFiberCard` is necessary. -/
theorem not_closeTo_lindellWordPostKeygen_constRx (F : PrimeOrderGroupFamily)
    (params : LindellWordParams F) (n : ℕ) (d : F.Desc) (pk sk cKey : List Bool) (x₁ k₁ : ℕ)
    (hconst : ∀ P, params.rx d P = 1) :
    ∃ msgFn : List Bool → ℕ, ∀ ε : ℝ≥0, ε < 1 →
      ¬ CloseTo
        (ProbComp.eval (lindellWordPostKeygenRealView F params n d pk sk cKey x₁ k₁ msgFn))
        (ProbComp.eval (lindellWordPostKeygenSimView F params n d pk sk cKey x₁ k₁ msgFn))
        ε := by
  let q := F.order d
  let encG : ZMod q → List Bool := F.encode d ∘ fun y => y • F.generator d
  let msgFn : List Bool → ℕ := Function.extend encG (fun y => (-y).val) (fun _ => 0)
  have hmsg : ∀ x : ZMod q, (msgFn (F.encode d (x • F.generator d)) : ZMod q) = -x := fun x => by
    have hev : msgFn (F.encode d (x • F.generator d)) = (-x).val :=
      ((F.encode_injective d).comp (F.smul_generator_injective d)).extend_apply
        (fun y => (-y).val) (fun _ => 0) x
    rw [hev, ZMod.natCast_zmod_val]
  refine ⟨msgFn, fun ε hε hclose => ?_⟩
  have h1 := hclose {v : LindellSemiHonestParty1WordView | v.sigR = 1}
  rw [constRx_realView_event_eq_one F params n d pk sk cKey x₁ k₁ hconst msgFn,
    constRx_simView_event_eq_zero F params n d pk sk cKey x₁ k₁ hconst msgFn hmsg, zero_add] at h1
  exact not_lt_of_ge (ENNReal.coe_le_coe.mp (by simpa only [ENNReal.coe_one] using h1)) hε

end WordParamsAndParty1

end Cslib.Crypto.Protocols.Threshold
