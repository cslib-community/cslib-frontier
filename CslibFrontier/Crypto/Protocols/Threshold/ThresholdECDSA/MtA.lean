/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Paillier.Algebra
public import CslibFrontier.Crypto.Computational.Paillier.Finite
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.FROST
public import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformImage
import CslibFrontier.Probability.StatisticalDistance.ClosedForm
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multiplicative-to-Additive (`MtA`) Share Conversion and Committee Multiplication

This module formalizes the additive secret-sharing committee layer and pairwise
Multiplicative-to-Additive (`MtA`) share conversion protocol underlying GG20
([GennaroGoldfeder2020]) and CGGMP21 ([CanettiGennaroGoldfederMakriyannisPeled2021]) threshold
ECDSA signing over `ZMod q` (`[Fact q.Prime]`):

1. **Shamir-to-Additive Committee Conversion (`shamirToAdditive`, `sum_shamirToAdditive`):**
   Reusing `FROST.shamirWeight` and `Shamir.share` ([Shamir1979]), any authorized signing committee
   `S` converts Shamir polynomial shares into additive committee shares summing to the exact secret
   `x : ZMod q` (and lifting to `x • g` in any `ZMod q`-module `G`).
2. **Ideal and Paillier-Instantiated Pairwise `MtA` (`MtAShares`, `mtaIdeal`, `mtaPaillierEval`,
   `mtaPaillierShares`):**
   - Ideal `ZMod q` additive masking sets `α = a * b + mask` and `β = -mask` (`mtaIdeal_correct`).
   - Paillier-instantiated `MtA` reuses `Paillier.oneAddPowHom`, `Paillier.powSelfHom`,
     `paillierEncrypt`, and `paillierDecrypt` ([Paillier1999]; [KatzLindell2020]): given
     `c_a = Enc_N(a)`, the responder computes `c_b = Enc_N(mask) * c_a ^ b * r_b ^ N`, and under
     `N.Coprime N.totient` and the no-wraparound condition `a.val * b.val + maskNat < N` (ensured
     by `q ^ 2 + B_β ≤ N` for `mask : Fin B_β`), decryption recovers `α + β = a * b` in `ZMod q`
     (`mtaPaillier_correct`).
3. **Committee Multiplication (`MtAMatrix`, `committeeMulShare`, `sum_committeeMulShare`):**
   Given additive sharings `∑ i ∈ S, a i = A` and `∑ i ∈ S, b i = B` together with valid pairwise
   `MtA` outputs `(α_{i,j}, β_{i,j})` for distinct `i ≠ j ∈ S`, assembling
   `c_i = a_i * b_i + ∑ j ∈ S.erase i, (α_{i,j} + β_{j,i})` produces additive shares satisfying
   `∑ i ∈ S, c_i = A * B`.
4. **Canonical `Game.advantage` (`ℝ≥0`) Privacy Bounds & Unmasked-`MtA` Leakage Witness:**
   - Ideal `ZMod q` masking achieves exact perfect privacy:
     `Game.advantage (mtaIdealRealGame a b D) (mtaIdealSimGame D) = 0`
     (`advantage_mtaIdealPrivacy_eq_zero`).
   - Bounded integer Paillier masking (`mask ← Uniform(Fin B_β)`) achieves concrete statistical
     privacy `Game.advantage (mtaPaillierRealGame N B_β c_a b D) (mtaPaillierSimGame N B_β D) ≤
     (a.val * b.val : ℝ≥0) / B_β ≤ (q ^ 2 : ℝ≥0) / B_β` (`advantage_mtaPaillierPrivacy_le_exact`,
     `advantage_mtaPaillierPrivacy_le`), yielding the modulus sizing bound
     `q ^ 2 * 2 ^ σ + q ^ 2 ≤ N` (`mtaPaillier_modulus_sizing_bound`).
   - Omitting the blinding mask (`mask = 0`) allows recovery of the counterparty's exact share `a`
     with `Game.advantage = 1` in both the ideal and Paillier unmasked games
     (`advantage_mtaUnmaskedRecovery_eq_one`, `advantage_mtaPaillierUnmaskedRecovery_eq_one`).

## Scope

Fixed-instance algebraic and exact-`PMF` security steps over concrete `(q, N, B_β)` with exact
uniform sampling (`PMF.uniformOfFintype`). Paillier range/well-formedness ZK proofs (`Π^aff-g`,
`Π^enc`), interactive UC composition, and word-level PPT encodings are outside this module's scope.

## Main definitions

* `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.shamirToAdditive`: Lagrange-weighted Shamir
  share conversion to additive committee shares.
* `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.MtAShares`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.mtaIdeal`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.MtAMatrix`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.committeeMulShare`: ideal pairwise `MtA` and
  committee multiplication assembly.
* `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.mtaPaillierEval`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.mtaPaillierDecrypt`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.mtaPaillierShares`: Paillier-instantiated `MtA`.
* `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.mtaIdealRealGame`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.mtaIdealSimGame`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.mtaPaillierRealGame`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.mtaPaillierSimGame`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.mtaUnmaskedRecoveryGame`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.mtaPaillierUnmaskedRecoveryGame`: `MtA` privacy
  and unmasked-leakage games.

## Main results

* `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.sum_shamirToAdditive`: Shamir-to-additive
  committee sum equals the shared secret.
* `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.mtaIdeal_correct`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.mtaPaillier_correct`: pairwise `MtA` correctness
  in `ZMod q` and via Paillier decryption.
* `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.sum_committeeMulShare`: committee multiplication
  theorem assembling pairwise `MtA` shares into additive shares of `A * B`.
* `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.advantage_mtaIdealPrivacy_eq_zero`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.advantage_mtaPaillierPrivacy_le_exact`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.advantage_mtaPaillierPrivacy_le`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.mtaPaillier_modulus_sizing_bound`: ideal and
  Paillier `MtA` privacy bounds in `Game.advantage` (`ℝ≥0`).
* `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.advantage_mtaUnmaskedRecovery_eq_one`,
  `Cslib.Crypto.Protocols.Threshold.ThresholdECDSA.advantage_mtaPaillierUnmaskedRecovery_eq_one`:
  checked unmasked-`MtA` secret-recovery witnesses achieving `Game.advantage = 1`.

## References

* [R. Gennaro, S. Goldfeder, *One Round Threshold ECDSA with Identifiable
  Abort*][GennaroGoldfeder2020].
* [R. Canetti, R. Gennaro, S. Goldfeder, N. Makriyannis, U. Peled, *UC Non-Interactive, Proactive,
  Threshold ECDSA with Identifiable Aborts*][CanettiGennaroGoldfederMakriyannisPeled2021].
* [A. Shamir, *How to Share a Secret*][Shamir1979].
* [P. Paillier, *Public-Key Cryptosystems Based on Composite Degree Residuosity
  Classes*][Paillier1999]; [J. Katz, Y. Lindell, *Introduction to Modern
  Cryptography*][KatzLindell2020], Chapter 15.
-/

public section

namespace Cslib.Crypto.Protocols.Threshold.ThresholdECDSA

open Cslib Cslib.Crypto Cslib.Crypto.Paillier
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability Cslib.Probability.PMF
open scoped Cslib.Probability.PMF ENNReal NNReal

/-! ### 1. Shamir Lagrange-to-Additive Committee Conversion -/

section ShamirToAdditive

variable {q : ℕ} [Fact q.Prime] {Party G : Type*}

/-- Convert Shamir secret shares `shares : Party → ZMod q` to additive shares for a signing
committee `S` by scaling each party's share by its Lagrange weight `FROST.shamirWeight params S i`.
-/
@[expose] noncomputable def shamirToAdditive [Fintype Party] [DecidableEq Party]
    (params : Shamir.Params (ZMod q) Party) (S : Finset Party) (shares : Party → ZMod q)
    (i : Party) : ZMod q :=
  FROST.shamirWeight params S i * shares i

/-- Parties outside the signing committee `S` receive additive share `0`. -/
@[simp, scoped grind =]
theorem shamirToAdditive_of_notMem [Fintype Party] [DecidableEq Party]
    (params : Shamir.Params (ZMod q) Party) {S : Finset Party} {shares : Party → ZMod q}
    {i : Party} (hi : i ∉ S) :
    shamirToAdditive params S shares i = 0 := by
  simp [shamirToAdditive, FROST.shamirWeight, hi]

/-- **Shamir-to-additive conversion correctness**: for any authorized committee `S`
(`params.threshold + 1 ≤ S.card`), the Lagrange-weighted Shamir shares sum over `S` to the exact
secret `x : ZMod q`. -/
theorem sum_shamirToAdditive [Fintype Party] [DecidableEq Party]
    (params : Shamir.Params (ZMod q) Party) (r : Shamir.Randomness params) (x : ZMod q)
    {S : Finset Party} (hS : Shamir.authorized params S) :
    ∑ i ∈ S, shamirToAdditive params S (Shamir.share params r x) i = x := by
  rw [← Finset.sum_attach S]
  have hcongr :
      ∑ p ∈ S.attach, shamirToAdditive params S (Shamir.share params r x) p.val =
        ∑ p : S,
          Shamir.share params r x p.val *
            Shamir.Polynomial.lagrangeWeightAtZero (fun j : S => params.point j) p :=
    Finset.sum_congr rfl fun p _ => by
      simp only [shamirToAdditive, FROST.shamirWeight, p.property, ↓reduceDIte, mul_comm]
  rw [hcongr]
  have hrec := Shamir.reconstruct_share_eq_secret params r x hS
  rwa [Shamir.reconstruct, Shamir.Polynomial.reconstruct_eq_sum_lagrangeWeightAtZero] at hrec

/-- In any `ZMod q`-module `G`, the sum of additive key-share public points from an authorized
Shamir committee equals `x • g`. -/
theorem sum_shamirToAdditive_smul [Fintype Party] [DecidableEq Party]
    [AddCommGroup G] [Module (ZMod q) G]
    (params : Shamir.Params (ZMod q) Party) (r : Shamir.Randomness params) (x : ZMod q)
    {S : Finset Party} (hS : Shamir.authorized params S) (g : G) :
    ∑ i ∈ S, shamirToAdditive params S (Shamir.share params r x) i • g = x • g := by
  rw [← Finset.sum_smul, sum_shamirToAdditive params r x hS]

end ShamirToAdditive

/-! ### 2. Ideal Pairwise `MtA` and Committee Multiplication -/

section IdealMtA

/-- Output pair `(α, β)` of a two-party Multiplicative-to-Additive (`MtA`) share conversion
satisfying `α + β = a * b` in `ZMod q`. -/
@[ext] structure MtAShares (q : ℕ) where
  /-- Initiator (Alice)'s additive output share `α`. -/
  alpha : ZMod q
  /-- Responder (Bob)'s additive output share `β`. -/
  beta : ZMod q

/-- Handwritten `DecidableEq` on `MtAShares` so concrete `decide` checks unfold across `module`
boundaries. -/
instance instDecidableEqMtAShares {q : ℕ} : DecidableEq (MtAShares q)
  | ⟨a₁, b₁⟩, ⟨a₂, b₂⟩ =>
    if ha : a₁ = a₂ then
      if hb : b₁ = b₂ then
        isTrue (by rw [ha, hb])
      else
        isFalse (fun h => hb (congrArg MtAShares.beta h))
    else
      isFalse (fun h => ha (congrArg MtAShares.alpha h))

instance instFintypeMtAShares {q : ℕ} [NeZero q] : Fintype (MtAShares q) :=
  Fintype.ofEquiv (ZMod q × ZMod q)
    { toFun := fun (a, b) => ⟨a, b⟩
      invFun := fun s => (s.alpha, s.beta)
      left_inv := fun (_, _) => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

instance instNonemptyMtAShares {q : ℕ} : Nonempty (MtAShares q) :=
  ⟨⟨0, 0⟩⟩

variable {q : ℕ} {Party : Type*}

/-- Ideal `ZMod q` `MtA` share conversion with additive blinding mask `mask`: Alice receives
`α = a * b + mask` and Bob sets `β = -mask`. -/
@[expose] def mtaIdeal (a b mask : ZMod q) : MtAShares q where
  alpha := a * b + mask
  beta := -mask

/-- Projection equation for `(mtaIdeal a b mask).alpha`. -/
@[simp, scoped grind =]
theorem mtaIdeal_alpha (a b mask : ZMod q) :
    (mtaIdeal a b mask).alpha = a * b + mask := rfl

/-- Projection equation for `(mtaIdeal a b mask).beta`. -/
@[simp, scoped grind =]
theorem mtaIdeal_beta (a b mask : ZMod q) :
    (mtaIdeal a b mask).beta = -mask := rfl

/-- **Ideal pairwise `MtA` correctness**: `α + β = a * b` in `ZMod q` for every mask. -/
theorem mtaIdeal_correct (a b mask : ZMod q) :
    (mtaIdeal a b mask).alpha + (mtaIdeal a b mask).beta = a * b := by
  simp only [mtaIdeal_alpha, mtaIdeal_beta, add_neg_cancel_right]

/-- Collection of pairwise `MtA` outputs indexed by ordered party pairs `(i, j)`. -/
@[ext] structure MtAMatrix (Party : Type*) (q : ℕ) where
  /-- Pairwise `MtA` shares `(α_{i,j}, β_{i,j})` converting `a_i * b_j`. -/
  pair : Party → Party → MtAShares q

/-- Validity of a pairwise `MtA` matrix on committee `S` for input share vectors `a` and `b`:
every ordered pair of distinct parties `i ≠ j ∈ S` satisfies `α_{i,j} + β_{i,j} = a_i * b_j`. -/
@[expose] def MtAMatrix.ValidOn (S : Finset Party) (a b : Party → ZMod q)
    (m : MtAMatrix Party q) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (m.pair i j).alpha + (m.pair i j).beta = a i * b j

/-- Ideal pairwise `MtA` matrix populated by `mtaIdeal` with per-pair blinding masks `masks i j`. -/
@[expose] def idealMtAMatrix (a b : Party → ZMod q) (masks : Party → Party → ZMod q) :
    MtAMatrix Party q where
  pair i j := mtaIdeal (a i) (b j) (masks i j)

/-- Projection equation for `(idealMtAMatrix a b masks).pair`. -/
@[simp, scoped grind =]
theorem idealMtAMatrix_pair (a b : Party → ZMod q) (masks : Party → Party → ZMod q)
    (i j : Party) :
    (idealMtAMatrix a b masks).pair i j = mtaIdeal (a i) (b j) (masks i j) := rfl

/-- Every ideal pairwise `MtA` matrix satisfies `ValidOn` on any committee `S`. -/
theorem idealMtAMatrix_validOn (S : Finset Party) (a b : Party → ZMod q)
    (masks : Party → Party → ZMod q) :
    (idealMtAMatrix a b masks).ValidOn S a b := fun i _ j _ _ =>
  mtaIdeal_correct (a i) (b j) (masks i j)

/-- Party `i`'s assembled additive share of `(∑ a_k) * (∑ b_l)` from pairwise `MtA` outputs:
`c_i = a_i * b_i + ∑ j ∈ S.erase i, (α_{i,j} + β_{j,i})`. -/
@[expose] def committeeMulShare [DecidableEq Party] (S : Finset Party)
    (a b : Party → ZMod q) (m : MtAMatrix Party q) (i : Party) : ZMod q :=
  a i * b i + ∑ j ∈ S.erase i, ((m.pair i j).alpha + (m.pair j i).beta)

private theorem sum_erase_swap [DecidableEq Party] {M : Type*} [AddCommMonoid M]
    (S : Finset Party) (f : Party → Party → M) :
    ∑ i ∈ S, ∑ j ∈ S.erase i, f j i = ∑ i ∈ S, ∑ j ∈ S.erase i, f i j := by
  have hfilter (i : Party) :
      ∑ j ∈ S.erase i, f j i = ∑ j ∈ S, if j ≠ i then f j i else 0 := by
    rw [Finset.erase_eq, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j
    simp [Finset.mem_sdiff, Finset.mem_singleton]
  have hfilter' (i : Party) :
      ∑ j ∈ S.erase i, f i j = ∑ j ∈ S, if j ≠ i then f i j else 0 := by
    rw [Finset.erase_eq, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j
    simp [Finset.mem_sdiff, Finset.mem_singleton]
  simp_rw [hfilter, hfilter']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j <;> simp [h, ne_comm]

/-- **Committee Multiplication Theorem** ([GennaroGoldfeder2020];
[CanettiGennaroGoldfederMakriyannisPeled2021]): given additive sharings `a` and `b` over committee
`S` and any valid pairwise `MtA` matrix `m` (`m.ValidOn S a b`), the assembled additive shares
`committeeMulShare S a b m i` sum over `S` to `(∑ i ∈ S, a i) * (∑ j ∈ S, b j)`. -/
theorem sum_committeeMulShare [DecidableEq Party] (S : Finset Party) (a b : Party → ZMod q)
    (m : MtAMatrix Party q) (hm : m.ValidOn S a b) :
    ∑ i ∈ S, committeeMulShare S a b m i = (∑ i ∈ S, a i) * (∑ j ∈ S, b j) := by
  simp only [committeeMulShare, Finset.sum_add_distrib]
  rw [sum_erase_swap S (fun i j => (m.pair i j).beta), ← Finset.sum_add_distrib]
  have hoff :
      ∑ i ∈ S,
          ((∑ j ∈ S.erase i, (m.pair i j).alpha) + ∑ j ∈ S.erase i, (m.pair i j).beta) =
        ∑ i ∈ S, ∑ j ∈ S.erase i, a i * b j := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rcases Finset.mem_erase.mp hj with ⟨hji, hjS⟩
    exact hm i hi j hjS hji.symm
  rw [hoff, ← Finset.sum_add_distrib]
  have hmerge :
      ∑ i ∈ S, (a i * b i + ∑ j ∈ S.erase i, a i * b j) = ∑ i ∈ S, ∑ j ∈ S, a i * b j :=
    Finset.sum_congr rfl fun i hi => Finset.add_sum_erase S (fun j => a i * b j) hi
  rw [hmerge, Finset.sum_mul_sum]

end IdealMtA

/-! ### 3. Paillier-Instantiated `MtA` (GG20 / CGGMP21) -/

section PaillierMtA

private theorem oneAddPowHom_pow (N : ℕ) [NeZero N] (a : ZMod N) (v : ℕ) :
    oneAddPowHom N (.ofAdd a) ^ v = oneAddPowHom N (.ofAdd ((v : ZMod N) * a)) := by
  rw [← map_pow]
  congr 1
  change Multiplicative.ofAdd (v • a) = Multiplicative.ofAdd ((v : ZMod N) * a)
  rw [nsmul_eq_mul]

/-- Paillier `MtA` responder ciphertext `c_b = (1 + N)^maskNat * c_a^bNat * r_b^N` in
`(ZMod (N ^ 2))ˣ` ([GennaroGoldfeder2020]; [Paillier1999]). -/
@[expose] def mtaPaillierEval (N : ℕ) [NeZero N] (c_a : (ZMod (N ^ 2))ˣ)
    (bNat maskNat : ℕ) (r_b : (ZMod N)ˣ) : (ZMod (N ^ 2))ˣ :=
  oneAddPowHom N (.ofAdd (maskNat : ZMod N)) * c_a ^ bNat * powSelfHom N r_b

/-- Paillier `MtA` initiator decryption step: decrypt `c_b` modulo `N` with secret exponent `t` and
reduce the canonical representative modulo `q`. -/
@[expose] def mtaPaillierDecrypt (N q t : ℕ) (c_b : (ZMod (N ^ 2))ˣ) : ZMod q :=
  ((paillierDecrypt N t c_b).val : ZMod q)

/-- Full Paillier-instantiated `MtA` share pair `(α, β)` with initiator decryption modulo `q` and
responder share `β = -maskNat (mod q)`. -/
@[expose] def mtaPaillierShares (N q : ℕ) [NeZero N] (c_a : (ZMod (N ^ 2))ˣ)
    (b : ZMod q) (maskNat : ℕ) (r_b : (ZMod N)ˣ) : MtAShares q where
  alpha := mtaPaillierDecrypt N q N.totient (mtaPaillierEval N c_a b.val maskNat r_b)
  beta := -((maskNat : ℕ) : ZMod q)

/-- Projection equation for `(mtaPaillierShares N q c_a b maskNat r_b).alpha`. -/
@[simp, scoped grind =]
theorem mtaPaillierShares_alpha (N q : ℕ) [NeZero N] (c_a : (ZMod (N ^ 2))ˣ)
    (b : ZMod q) (maskNat : ℕ) (r_b : (ZMod N)ˣ) :
    (mtaPaillierShares N q c_a b maskNat r_b).alpha =
      mtaPaillierDecrypt N q N.totient (mtaPaillierEval N c_a b.val maskNat r_b) := rfl

/-- Projection equation for `(mtaPaillierShares N q c_a b maskNat r_b).beta`. -/
@[simp, scoped grind =]
theorem mtaPaillierShares_beta (N q : ℕ) [NeZero N] (c_a : (ZMod (N ^ 2))ˣ)
    (b : ZMod q) (maskNat : ℕ) (r_b : (ZMod N)ˣ) :
    (mtaPaillierShares N q c_a b maskNat r_b).beta = -((maskNat : ℕ) : ZMod q) := rfl

/-- Homomorphic ciphertext identity for `mtaPaillierEval`: when `c_a` encrypts `aNat` with unit
randomness `r_a`, `mtaPaillierEval` equals the encryption of `aNat * bNat + maskNat` with combined
randomness `r_a ^ bNat * r_b`. -/
theorem mtaPaillierEval_eq_paillier (N : ℕ) [NeZero N] (aNat : ℕ) (r_a : (ZMod N)ˣ)
    (bNat maskNat : ℕ) (r_b : (ZMod N)ˣ) :
    mtaPaillierEval N (oneAddPowHom N (.ofAdd (aNat : ZMod N)) * powSelfHom N r_a)
        bNat maskNat r_b =
      oneAddPowHom N (.ofAdd ((aNat * bNat + maskNat : ℕ) : ZMod N)) *
        powSelfHom N (r_a ^ bNat * r_b) := by
  unfold mtaPaillierEval
  rw [mul_pow, oneAddPowHom_pow, ← map_pow (powSelfHom N),
    ← mul_assoc (oneAddPowHom N (.ofAdd (maskNat : ZMod N)))
      (oneAddPowHom N (.ofAdd ((bNat : ZMod N) * (aNat : ZMod N))))
      (powSelfHom N (r_a ^ bNat)),
    mul_assoc (oneAddPowHom N (.ofAdd (maskNat : ZMod N)) *
      oneAddPowHom N (.ofAdd ((bNat : ZMod N) * (aNat : ZMod N)))),
    ← map_mul (oneAddPowHom N), ← map_mul (powSelfHom N)]
  congr 2
  change Multiplicative.ofAdd
    ((maskNat : ZMod N) + (bNat : ZMod N) * (aNat : ZMod N)) = _
  push_cast
  ring_nf

/-- Paillier decryption of `mtaPaillierEval` yields `(aNat * bNat + maskNat) mod N`. -/
theorem paillierDecrypt_mtaPaillierEval {N : ℕ} [NeZero N] (hcop : N.Coprime N.totient)
    (aNat bNat maskNat : ℕ) {c_a : (ZMod (N ^ 2))ˣ}
    (hc_a : c_a ∈ (ProbComp.eval (paillierEncrypt N (aNat : ZMod N))).support)
    (r_b : (ZMod N)ˣ) :
    paillierDecrypt N N.totient (mtaPaillierEval N c_a bNat maskNat r_b) =
      ((aNat * bNat + maskNat : ℕ) : ZMod N) := by
  obtain ⟨r_a, rfl⟩ := mem_support_paillierEncrypt.1 hc_a
  rw [mtaPaillierEval_eq_paillier, paillierDecrypt_oneAddPowHom_mul hcop]
  rfl

/-- Rerandomizing `mtaPaillierEval` with uniform `r_b : (ZMod N)ˣ` yields the exact distribution of
a fresh `paillierEncrypt` of `aNat * bNat + maskNat`. -/
theorem eval_mtaPaillierEval_uniform_eq_paillierEncrypt {N : ℕ} [NeZero N]
    (aNat bNat maskNat : ℕ) {c_a : (ZMod (N ^ 2))ˣ}
    (hc_a : c_a ∈ (ProbComp.eval (paillierEncrypt N (aNat : ZMod N))).support) :
    (PMF.uniformOfFintype (ZMod N)ˣ).map (mtaPaillierEval N c_a bNat maskNat) =
      ProbComp.eval (paillierEncrypt N ((aNat * bNat + maskNat : ℕ) : ZMod N)) := by
  obtain ⟨r_a, rfl⟩ := mem_support_paillierEncrypt.1 hc_a
  simp only [paillierEncrypt, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  relabel_uniform (Equiv.mulLeft (r_a ^ bNat)) with r_b
  exact congrArg PMF.pure (mtaPaillierEval_eq_paillier N aNat r_a bNat maskNat r_b)

/-- **No-wraparound guard for Paillier `MtA`**: when `q ^ 2 + B_β ≤ N`, the integer plaintext
`a.val * b.val + mask.val` stays strictly below `N` for all `a, b : ZMod q` and `mask : Fin B_β`. -/
theorem mtaPaillier_no_wraparound {q N B_β : ℕ} [Fact q.Prime] (a b : ZMod q) (mask : Fin B_β)
    (hguard : q ^ 2 + B_β ≤ N) :
    a.val * b.val + mask.val < N := by
  have hmul : a.val * b.val < q ^ 2 := by
    rw [sq]
    exact Nat.mul_lt_mul'' (ZMod.val_lt a) (ZMod.val_lt b)
  omega

/-- **Paillier `MtA` correctness**: under `N.Coprime N.totient`, a valid encryption `c_a` of
`a.val`, and the explicit no-wraparound condition `a.val * b.val + maskNat < N`, the decrypted
initiator share `α` and responder share `β = -maskNat` satisfy `α + β = a * b` in `ZMod q`. -/
theorem mtaPaillier_correct {q N : ℕ} [Fact q.Prime] [NeZero N] (hcop : N.Coprime N.totient)
    {a : ZMod q} {c_a : (ZMod (N ^ 2))ˣ}
    (hc_a : c_a ∈ (ProbComp.eval (paillierEncrypt N (a.val : ZMod N))).support)
    (b : ZMod q) (maskNat : ℕ) (hnowrap : a.val * b.val + maskNat < N) (r_b : (ZMod N)ˣ) :
    (mtaPaillierShares N q c_a b maskNat r_b).alpha +
      (mtaPaillierShares N q c_a b maskNat r_b).beta = a * b := by
  simp only [mtaPaillierShares_alpha, mtaPaillierShares_beta, mtaPaillierDecrypt]
  rw [paillierDecrypt_mtaPaillierEval hcop a.val b.val maskNat hc_a r_b, ZMod.val_natCast,
    Nat.mod_eq_of_lt hnowrap]
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, add_neg_cancel_right]

/-- Pairwise Paillier `MtA` matrix constructed from per-party ciphertexts `c_a`, masks, and
rerandomizers. -/
@[expose] def paillierMtAMatrix {Party : Type*} (N q : ℕ) [NeZero N]
    (c_a : Party → (ZMod (N ^ 2))ˣ) (b : Party → ZMod q)
    (masks : Party → Party → ℕ) (rands : Party → Party → (ZMod N)ˣ) : MtAMatrix Party q where
  pair i j := mtaPaillierShares N q (c_a i) (b j) (masks i j) (rands i j)

/-- A Paillier `MtA` matrix whose pairs satisfy the no-wraparound bound is `ValidOn S a b` and
therefore plugs directly into `sum_committeeMulShare`. -/
theorem paillierMtAMatrix_validOn {Party : Type*} {q N : ℕ} [Fact q.Prime] [NeZero N]
    (hcop : N.Coprime N.totient) (S : Finset Party) (a b : Party → ZMod q)
    (c_a : Party → (ZMod (N ^ 2))ˣ) (masks : Party → Party → ℕ)
    (rands : Party → Party → (ZMod N)ˣ)
    (hc_a : ∀ i ∈ S, c_a i ∈ (ProbComp.eval (paillierEncrypt N ((a i).val : ZMod N))).support)
    (hnowrap : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (a i).val * (b j).val + masks i j < N) :
    (paillierMtAMatrix N q c_a b masks rands).ValidOn S a b := fun i hi j hj hne =>
  mtaPaillier_correct hcop (hc_a i hi) (b j) (masks i j) (hnowrap i hi j hj hne) (rands i j)

end PaillierMtA

/-! ### 4. `MtA` Privacy Games (`Game.advantage : ℝ≥0`) and Unmasked Leakage Witnesses -/

section MtAPrivacy

variable {q : ℕ}

/-- Real distribution of Alice's additive share `α = a * b + mask` in ideal `ZMod q` `MtA` with
uniform `mask ← U(ZMod q)`. -/
@[expose] noncomputable def mtaIdealRealView [NeZero q] (a b : ZMod q) : PMF (ZMod q) :=
  (PMF.uniformOfFintype (ZMod q)).map fun mask => (mtaIdeal a b mask).alpha

/-- Simulated distribution of Alice's additive share in ideal `ZMod q` `MtA`: uniform on `ZMod q`,
independent of Bob's secret `b`. -/
@[expose] noncomputable def mtaIdealSimView [NeZero q] : PMF (ZMod q) :=
  PMF.uniformOfFintype (ZMod q)

/-- Real distinguishing game for ideal `ZMod q` `MtA` privacy against distinguisher `D`. -/
@[expose] noncomputable def mtaIdealRealGame [NeZero q] (a b : ZMod q) (D : ZMod q → Game) : Game :=
  (mtaIdealRealView a b).bind D

/-- Ideal simulated game for ideal `ZMod q` `MtA` privacy against distinguisher `D`. -/
@[expose] noncomputable def mtaIdealSimGame [NeZero q] (D : ZMod q → Game) : Game :=
  (mtaIdealSimView (q := q)).bind D

/-- In ideal `ZMod q` `MtA` with uniform masking, Alice's share `α = a * b + mask` is exact uniform
over `ZMod q`, independent of `b`. -/
theorem mtaIdealRealView_eq_simView [NeZero q] (a b : ZMod q) :
    mtaIdealRealView a b = mtaIdealSimView := by
  simpa only [mtaIdealRealView, mtaIdealSimView, mtaIdeal_alpha] using
    PMF.uniformOfFintype_map_add_left (a * b)

/-- **Perfect privacy of ideal `ZMod q` `MtA`**: every distinguisher `D` has exact `Game.advantage`
`0` between `mtaIdealRealGame` and `mtaIdealSimGame`. -/
theorem advantage_mtaIdealPrivacy_eq_zero [NeZero q] (a b : ZMod q) (D : ZMod q → Game) :
    Game.advantage (mtaIdealRealGame a b D) (mtaIdealSimGame D) = 0 := by
  rw [mtaIdealRealGame, mtaIdealSimGame, mtaIdealRealView_eq_simView]
  exact Game.advantage_self _

/-- Real plaintext distribution `a.val * b.val + mask (mod N)` in bounded-integer Paillier `MtA`
for `mask ← U(Fin B_β)`. -/
@[expose] noncomputable def mtaPaillierRealPlaintext (N B_β : ℕ) [NeZero B_β]
    (a b : ZMod q) : PMF (ZMod N) :=
  (PMF.uniformOfFintype (Fin B_β)).map fun mask => ((a.val * b.val + mask.val : ℕ) : ZMod N)

/-- Simulated plaintext distribution `mask (mod N)` for `mask ← U(Fin B_β)`, independent of
`(a, b)`. -/
@[expose] noncomputable def mtaPaillierSimPlaintext (N B_β : ℕ) [NeZero B_β] :
    PMF (ZMod N) :=
  (PMF.uniformOfFintype (Fin B_β)).map fun mask => (mask.val : ZMod N)

/-- Real responder ciphertext distribution `c_b` in Paillier `MtA` with `mask ← U(Fin B_β)` and
rerandomization unit `r_b ← U((ZMod N)ˣ)`. -/
@[expose] noncomputable def mtaPaillierRealCiphertext (N B_β : ℕ) [NeZero N] [NeZero B_β]
    (c_a : (ZMod (N ^ 2))ˣ) (b : ZMod q) : PMF (ZMod (N ^ 2))ˣ :=
  (PMF.uniformOfFintype (Fin B_β)).bind fun mask =>
    (PMF.uniformOfFintype (ZMod N)ˣ).map (mtaPaillierEval N c_a b.val mask.val)

/-- Simulated responder ciphertext distribution: fresh Paillier encryption of
`mtaPaillierSimPlaintext N B_β`, independent of `b`. -/
@[expose] noncomputable def mtaPaillierSimCiphertext (N B_β : ℕ) [NeZero N] [NeZero B_β] :
    PMF (ZMod (N ^ 2))ˣ :=
  (mtaPaillierSimPlaintext N B_β).bind fun m => ProbComp.eval (paillierEncrypt N m)

/-- Real distinguishing game for Paillier `MtA` privacy against distinguisher `D`. -/
@[expose] noncomputable def mtaPaillierRealGame (N B_β : ℕ) [NeZero N] [NeZero B_β]
    (c_a : (ZMod (N ^ 2))ˣ) (b : ZMod q) (D : (ZMod (N ^ 2))ˣ → Game) : Game :=
  (mtaPaillierRealCiphertext N B_β c_a b).bind D

/-- Ideal simulated distinguishing game for Paillier `MtA` privacy against distinguisher `D`. -/
@[expose] noncomputable def mtaPaillierSimGame (N B_β : ℕ) [NeZero N] [NeZero B_β]
    (D : (ZMod (N ^ 2))ˣ → Game) : Game :=
  (mtaPaillierSimCiphertext N B_β).bind D

/-- **Plaintext smudging bound for Paillier `MtA`**: shifting `U(Fin B_β)` by `d = a.val * b.val`
incurs statistical distance at most `(a.val * b.val : ℝ) / B_β`. -/
theorem dist_mtaPaillierRealPlaintext_simPlaintext_le (N B_β : ℕ) [NeZero N] [NeZero B_β]
    (a b : ZMod q) :
    dist (mtaPaillierRealPlaintext N B_β a b) (mtaPaillierSimPlaintext N B_β) ≤
      (a.val * b.val : ℝ) / B_β := by
  set d : ℕ := a.val * b.val
  let e₀ : Fin B_β ↪ Fin (B_β + d) := Fin.castAddEmb d
  let e₁ : Fin B_β ↪ Fin (B_β + d) :=
    ⟨fun m => ⟨m.val + d, by omega⟩,
      fun _ _ h => Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))⟩
  let f : Fin (B_β + d) → ZMod N := fun j => (j.val : ZMod N)
  have hmap (e : Fin B_β ↪ Fin (B_β + d)) :
      (PMF.uniformOfFintype (Fin B_β)).map e =
        PMF.uniformOfFinset (Finset.univ.image e) (Finset.univ_nonempty.image e) :=
    map_uniformOfFinset_of_injOn _ _ e.injective.injOn
  have hreal : mtaPaillierRealPlaintext N B_β a b =
      ((PMF.uniformOfFintype (Fin B_β)).map e₁).map f := by
    rw [mtaPaillierRealPlaintext, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun m => congrArg (Nat.cast : ℕ → ZMod N) ?_)
    exact Nat.add_comm d m.val
  have hsim : mtaPaillierSimPlaintext N B_β =
      ((PMF.uniformOfFintype (Fin B_β)).map e₀).map f := by
    rw [mtaPaillierSimPlaintext, PMF.map_comp]
    rfl
  have hsdiff : (Finset.univ.image e₀ \ Finset.univ.image e₁).card ≤ d := by
    refine (Finset.card_le_card
        (t := Finset.univ.image (Fin.castLEEmb (by omega : d ≤ B_β + d))) ?_).trans
      (Finset.card_image_le.trans_eq (Fintype.card_fin d))
    intro j hj
    obtain ⟨⟨i, -, hij⟩, h1⟩ := And.imp_left Finset.mem_image.1 (Finset.mem_sdiff.1 hj)
    have hlt : j.val < d := by_contra fun hge => h1 (Finset.mem_image.2
      ⟨⟨j.val - d, (Nat.sub_le _ _).trans_lt (hij ▸ i.isLt)⟩, Finset.mem_univ _,
        Fin.ext (Nat.sub_add_cancel (Nat.le_of_not_gt hge))⟩)
    exact Finset.mem_image.2 ⟨⟨j.val, hlt⟩, Finset.mem_univ _, rfl⟩
  rw [hreal, hsim]
  refine (dist_map_le _ _ f).trans ?_
  rw [hmap e₁, hmap e₀, dist_uniformOfFinset_of_card_le _ _
      ((Finset.card_image_of_injective _ e₁.injective).trans
        (Finset.card_image_of_injective _ e₀.injective).symm).le,
    Finset.card_image_of_injective _ e₀.injective, Finset.card_univ, Fintype.card_fin]
  have hcast : ((Finset.univ.image e₀ \ Finset.univ.image e₁).card : ℝ) ≤ (a.val * b.val : ℝ) := by
    exact_mod_cast hsdiff
  exact div_le_div_of_nonneg_right hcast (Nat.cast_nonneg _)

/-- **Ciphertext statistical privacy of Paillier `MtA`**: rerandomization transfers the plaintext
smudging bound to the responder ciphertext `c_b`. -/
theorem dist_mtaPaillierRealCiphertext_simCiphertext_le (N B_β : ℕ) [NeZero N] [NeZero B_β]
    {a : ZMod q} {c_a : (ZMod (N ^ 2))ˣ}
    (hc_a : c_a ∈ (ProbComp.eval (paillierEncrypt N (a.val : ZMod N))).support)
    (b : ZMod q) :
    dist (mtaPaillierRealCiphertext N B_β c_a b) (mtaPaillierSimCiphertext N B_β) ≤
      (a.val * b.val : ℝ) / B_β := by
  have hreal : mtaPaillierRealCiphertext N B_β c_a b =
      (mtaPaillierRealPlaintext N B_β a b).bind fun m => ProbComp.eval (paillierEncrypt N m) := by
    rw [mtaPaillierRealCiphertext, mtaPaillierRealPlaintext, PMF.bind_map]
    refine congrArg (PMF.bind (PMF.uniformOfFintype (Fin B_β))) (funext fun mask => ?_)
    exact eval_mtaPaillierEval_uniform_eq_paillierEncrypt a.val b.val mask.val hc_a
  rw [hreal, mtaPaillierSimCiphertext]
  exact (dist_bind_le _ _ _).trans (dist_mtaPaillierRealPlaintext_simPlaintext_le N B_β a b)

/-- **Paillier `MtA` privacy in canonical `Game.advantage` (`ℝ≥0`)** (exact input-dependent bound):
every distinguisher `D` has advantage at most `(a.val * b.val : ℝ≥0) / B_β`. -/
theorem advantage_mtaPaillierPrivacy_le_exact (N B_β : ℕ) [NeZero N] [NeZero B_β]
    {a : ZMod q} {c_a : (ZMod (N ^ 2))ˣ}
    (hc_a : c_a ∈ (ProbComp.eval (paillierEncrypt N (a.val : ZMod N))).support)
    (b : ZMod q) (D : (ZMod (N ^ 2))ˣ → Game) :
    Game.advantage (mtaPaillierRealGame N B_β c_a b D) (mtaPaillierSimGame N B_β D) ≤
      ((a.val * b.val : ℝ≥0) / B_β) := by
  have hdist :
      dist (mtaPaillierRealCiphertext N B_β c_a b) (mtaPaillierSimCiphertext N B_β) ≤
        (((a.val * b.val : ℝ≥0) / B_β : ℝ≥0) : ℝ) := by
    simpa only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast] using
      dist_mtaPaillierRealCiphertext_simCiphertext_le N B_β hc_a b
  exact Game.advantage_bind_le_of_closeTo (closeTo_of_dist_le hdist) D

/-- **Paillier `MtA` uniform statistical privacy in canonical `Game.advantage` (`ℝ≥0`)**:
over prime `q`, every distinguisher `D` has advantage at most `(q ^ 2 : ℝ≥0) / B_β`, independent
of `a` and `b`. -/
theorem advantage_mtaPaillierPrivacy_le [Fact q.Prime] (N B_β : ℕ) [NeZero N] [NeZero B_β]
    {a : ZMod q} {c_a : (ZMod (N ^ 2))ˣ}
    (hc_a : c_a ∈ (ProbComp.eval (paillierEncrypt N (a.val : ZMod N))).support)
    (b : ZMod q) (D : (ZMod (N ^ 2))ˣ → Game) :
    Game.advantage (mtaPaillierRealGame N B_β c_a b D) (mtaPaillierSimGame N B_β D) ≤
      ((q ^ 2 : ℝ≥0) / B_β) := by
  refine (advantage_mtaPaillierPrivacy_le_exact N B_β hc_a b D).trans ?_
  have hmul : a.val * b.val ≤ q ^ 2 := by
    rw [sq]
    exact (Nat.mul_lt_mul'' (ZMod.val_lt a) (ZMod.val_lt b)).le
  exact div_le_div_of_nonneg_right (by exact_mod_cast hmul) zero_le

/-- Modulus sizing corollary for Paillier `MtA`: combining the no-wraparound guard
`q ^ 2 + B_β ≤ N` with statistical privacy `(q ^ 2 : ℝ≥0) / B_β ≤ 1 / 2 ^ σ` forces
`q ^ 2 * 2 ^ σ + q ^ 2 ≤ N`. -/
theorem mtaPaillier_modulus_sizing_bound {q N B_β σ : ℕ} [NeZero B_β]
    (hguard : q ^ 2 + B_β ≤ N) (hstat : ((q ^ 2 : ℝ≥0) / B_β) ≤ 1 / (2 ^ σ : ℝ≥0)) :
    q ^ 2 * 2 ^ σ + q ^ 2 ≤ N := by
  have hstatR : ((q ^ 2 : ℕ) : ℝ) / (B_β : ℝ) ≤ 1 / ((2 ^ σ : ℕ) : ℝ) := by
    have := NNReal.coe_le_coe.mpr hstat
    simpa only [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast, NNReal.coe_one,
      NNReal.coe_ofNat, Nat.cast_pow, Nat.cast_ofNat] using this
  have hBpos : (0 : ℝ) < B_β := Nat.cast_pos.mpr (NeZero.pos B_β)
  have h2pos : (0 : ℝ) < ((2 ^ σ : ℕ) : ℝ) := by positivity
  have hBge : ((q ^ 2 : ℕ) : ℝ) * ((2 ^ σ : ℕ) : ℝ) ≤ (B_β : ℝ) := by
    rw [div_le_div_iff₀ hBpos h2pos] at hstatR
    linarith
  have hBnat : q ^ 2 * 2 ^ σ ≤ B_β := by exact_mod_cast hBge
  omega

/-- Deterministic unmasked-`MtA` secret-share recovery attacker: given `b` and unmasked `α = a * b`,
recovers `a = α * b⁻¹`. -/
@[expose] def mtaUnmaskedRecover (b α : ZMod q) : ZMod q :=
  α * b⁻¹

/-- Exact algebraic secret recovery when `mask = 0` and `b ≠ 0`. -/
theorem mtaUnmaskedRecover_eq [Fact q.Prime] (a : ZMod q) {b : ZMod q} (hb : b ≠ 0) :
    mtaUnmaskedRecover b (mtaIdeal a b 0).alpha = a := by
  simp only [mtaUnmaskedRecover, mtaIdeal_alpha, add_zero, mul_inv_cancel_right₀ hb]

/-- Key-share recovery game for unmasked ideal `MtA` (`mask = 0`): samples uniform secret `a` in
`ZMod q`, exposes `(b, (mtaIdeal a b 0).alpha)` to adversary `A`, and outputs `true` iff `A`
recovers `a`. -/
@[expose] noncomputable def mtaUnmaskedRecoveryGame [Fact q.Prime] (b : ZMod q)
    (A : ZMod q → ZMod q → PMF (ZMod q)) : Game :=
  (PMF.uniformOfFintype (ZMod q)).bind fun a =>
    (A b (mtaIdeal a b 0).alpha).map fun a' => decide (a' = a)

/-- **Unmasked ideal `MtA` leakage witness (`Game.advantage = 1`)**: when `mask = 0` and `b ≠ 0`,
`mtaUnmaskedRecover` recovers the counterparty's uniform secret share `a` with exact advantage `1`.
-/
theorem advantage_mtaUnmaskedRecovery_eq_one [Fact q.Prime] {b : ZMod q} (hb : b ≠ 0) :
    Game.advantage
      (mtaUnmaskedRecoveryGame b (fun b α => PMF.pure (mtaUnmaskedRecover b α)))
      (PMF.pure false) = 1 := by
  have hgame :
      mtaUnmaskedRecoveryGame b (fun b α => PMF.pure (mtaUnmaskedRecover b α)) =
        PMF.pure true := by
    simp only [mtaUnmaskedRecoveryGame, PMF.pure_map, mtaUnmaskedRecover_eq _ hb, decide_true,
      PMF.bind_const]
  simp only [hgame, Game.advantage_pure_false, Game.succProbability, PMF.pure_apply_self,
    ENNReal.toNNReal_one]

/-- Key-share recovery game for unmasked Paillier `MtA` (`maskNat = 0`): samples uniform secret
`a` in `ZMod q` and Paillier randomness `r_a, r_b`, computes unmasked responder ciphertext
`c_b = mtaPaillierEval N (Enc_N(a)) b.val 0 r_b`, and outputs `true` iff `A` recovers `a`. -/
@[expose] noncomputable def mtaPaillierUnmaskedRecoveryGame [Fact q.Prime] (N : ℕ) [NeZero N]
    (b : ZMod q) (A : ZMod q → (ZMod (N ^ 2))ˣ → PMF (ZMod q)) : Game :=
  (PMF.uniformOfFintype (ZMod q)).bind fun a =>
    (ProbComp.eval (paillierEncrypt N (a.val : ZMod N))).bind fun c_a =>
      (PMF.uniformOfFintype (ZMod N)ˣ).bind fun r_b =>
        (A b (mtaPaillierEval N c_a b.val 0 r_b)).map fun a' => decide (a' = a)

/-- **Unmasked Paillier `MtA` leakage witness (`Game.advantage = 1`)**: when `maskNat = 0`,
`q ^ 2 ≤ N`, `N.Coprime N.totient`, and `b ≠ 0`, decrypting `c_b` and multiplying by `b⁻¹`
recovers the uniform secret share `a` with exact advantage `1`. -/
theorem advantage_mtaPaillierUnmaskedRecovery_eq_one [Fact q.Prime] {N : ℕ} [NeZero N]
    (hcop : N.Coprime N.totient) (hN : q ^ 2 ≤ N) {b : ZMod q} (hb : b ≠ 0) :
    Game.advantage
      (mtaPaillierUnmaskedRecoveryGame N b fun b c_b =>
        PMF.pure (mtaUnmaskedRecover b (mtaPaillierDecrypt N q N.totient c_b)))
      (PMF.pure false) = 1 := by
  have hgame :
      mtaPaillierUnmaskedRecoveryGame N b
          (fun b c_b => PMF.pure (mtaUnmaskedRecover b (mtaPaillierDecrypt N q N.totient c_b))) =
        PMF.pure true := by
    unfold mtaPaillierUnmaskedRecoveryGame
    refine (bind_congr_on_support _ _ (fun _ => PMF.pure true) fun a _ => ?_).trans
      (PMF.bind_const _ _)
    refine (bind_congr_on_support _ _ (fun _ => PMF.pure true) fun c_a hc_a => ?_).trans
      (PMF.bind_const _ _)
    refine (bind_congr_on_support _ _ (fun _ => PMF.pure true) fun r_b _ => ?_).trans
      (PMF.bind_const _ _)
    have hnowrap : a.val * b.val + 0 < N := by
      have hmul : a.val * b.val < q ^ 2 := by
        rw [sq]
        exact Nat.mul_lt_mul'' (ZMod.val_lt a) (ZMod.val_lt b)
      omega
    have hcorr := mtaPaillier_correct hcop hc_a b 0 hnowrap r_b
    simp only [mtaPaillierShares_alpha, mtaPaillierShares_beta, Nat.cast_zero, neg_zero,
      add_zero] at hcorr
    simp only [PMF.pure_map, mtaUnmaskedRecover, hcorr, mul_inv_cancel_right₀ hb, decide_true]
  simp only [hgame, Game.advantage_pure_false, Game.succProbability, PMF.pure_apply_self,
    ENNReal.toNNReal_one]

end MtAPrivacy

end Cslib.Crypto.Protocols.Threshold.ThresholdECDSA
