/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.DiscreteLog.Interpolation
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.StatefulSubstitution
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiffieHellman.MultiDDH
import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.CloseTo
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Languages.Probabilistic.UniformNat.Residue
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Asymptotic Word-Level ROM Threshold DDH-PRF Security under DDH

This module formalizes an **original** asymptotic, word-level, static-corruption random-oracle
security step for the Shamir-shared Diffie–Hellman threshold PRF `F_k(x) = k • H(x)` over any
`PrimeOrderGroupFamily` under the standard Decisional Diffie–Hellman assumption
`PrimeOrderGroupFamily.DDH` (after [NaorPinkasReingold1999] and [BonehShoup2023], Sections 10.11
and 22.5.2; remaining gaps toward full verifiable/distributed threshold PRF security—distributed
key generation `#5684`, Fiat–Shamir Chaum–Pedersen DLEQ proofs on partial replies `#5770`, adaptive
corruption, and primary-source theorem-level registration of [NaorPinkasReingold1999]—remain
tracked separately).

## Model and scheme

For a prime-order group family `F : PrimeOrderGroupFamily`, setup distribution `setup`, polynomial-
time party-node schedule `parties : F.Desc → List ℕ`, threshold schedule `threshold : F.Desc → ℕ`,
and polynomial-time static corruption schedule `corrupt : F.Desc → List ℕ` (with `|corrupt d| =
threshold d` distinct nonzero nodes modulo `F.order d`):

* **Key dealing:** draw `d ← setup n`, a uniform secret `k : ZMod (F.order d)`, and uniform Shamir
  tail coefficients `r : Fin (threshold d) → ZMod (F.order d)` defining the degree-`≤ threshold d`
  polynomial evaluated at party nodes via `shareAt`. The adversary receives the corrupt shares
  `(corrupt d).map (fun l => (shareAt F d k r l).val)` and public verification keys
  `(parties d).map (fun i => F.encode d (shareAt F d k r i • F.generator d))`.
* **Correctness (`thresholdPRF_combine_honest`):** combining honest partial evaluations
  `shareAt F d k r i • h` across any list `S` of more than `threshold d` nodes distinct modulo
  `F.order d` via `PrimeOrderGroupFamily.lagrangeCombine d 0` recovers `k • h`.
* **Real vs. ideal ROM games (`thresholdPRFWordRealGame`, `thresholdPRFWordIdealGame`):** an
  adaptive `FunctionOracleComp ThresholdPRFOp Bool` adversary queries `.hash` on arbitrary bit words
  `x : List Bool` and `.partialEval` on `encProd encNat encBits (i, x)` (malformed payloads or
  `i ∉ parties d` return `[]` without modifying the lazy cache). In the real game, `.hash x`
  lazily draws uniform `H(x) ∈ F.Carrier d` and `.partialEval (i, x)` returns
  `shareAt F d k r i • H(x)`. In the ideal game, `.hash x` and `.partialEval (i, x)` share a lazy
  cache of independent uniform pairs `(H(x), Φ(x))`, answering `.partialEval (i, x)` with
  `F.lagrangeCombine d i ((0, Φ(x)) :: (corrupt d).map (fun l => (l, shareAt F d k r l • H(x))))`
  (reconstructing `Φ(x)` on authorized coalitions while matching corrupt shares on `corrupt d`).

## Reduction and proof structure

`thresholdPRFToDDHWord F parties corrupt A : F.DDHDistinguisher` is an explicit uniform strict-PPT
DDH distinguisher (`isPPT_thresholdPRFToDDHWord`, depending only on `A.IsOraclePPT`, `hparties`,
and `hcorrupt`):

1. On `(n, d, u, v, w)`, it samples `t = (corrupt d).length` corrupt shares via
   `OracleComp.replicate t (F.sampleExp (n + t) d)` (total statistical distance `≤ 1 / 2 ^ n`
   independent of `t` and `d`), computes all public verification keys via `F.lagrangeCombine`, and
   runs `A` against a lazy memoized handler storing rerandomization exponent pairs `(s, t)` drawn
   from `F.sampleExp (n + (F.encDesc d).length) d` and evaluating `F.ddhFixedURerandomize d u v w`.
2. Replacing approximate exponent draws by exact uniform draws incurs at most
   `1 / 2 ^ n + 2 * Q / 2 ^ (n + (F.encDesc d).length)` per world
   (`ProbOracleComp.closeTo_runWith_map_of_isQueryBounded`). Because `Q` is bounded by a fixed
   polynomial in `n + (F.encDesc d).length`, the exponential denominator `2 ^ (F.encDesc d).length`
   absorbs the polynomial dependence on `d`, requiring no length-bound hypothesis on `setup`.
3. Under exact rerandomization (`ddhFixedURerandomizeLaw_real` / `_random`) and Shamir marginal
   uniformity, the real DDH world equals `thresholdPRFWordRealGame` identically, and the random DDH
   world is within `(F.order d)⁻¹` of `thresholdPRFWordIdealGame`.
   `PrimeOrderGroupFamily.DDH.negligible_expected_inv_order` then discharges the expected
   inverse-order term directly from `F.DDH setup` (`DDH.indistinguishable_thresholdPRFWord`).

## Scope and honest caveats

* Static corruption of `corrupt d` with `(corrupt d).length = threshold d` fixed as a
  polynomial-time function of `d`; adaptive corruptions and dynamic adversary-chosen coalitions
  are out of scope.
* Trusted Shamir key dealing and partial replies without Chaum–Pedersen Fiat–Shamir DLEQ proofs
  (distributed key generation and verifiable partial evaluation are tracked in `#5684` and `#5770`).
* Original asymptotic word-level ROM formulation over `PrimeOrderGroupFamily`; not a registered
  formalization of a specific numbered theorem of [NaorPinkasReingold1999].

## Main definitions

* `Cslib.Crypto.Protocols.ThresholdPRF.ThresholdPRFOp`,
  `Cslib.Crypto.Protocols.ThresholdPRF.ThresholdPRFWordInput`,
  `Cslib.Crypto.Protocols.ThresholdPRF.encThresholdPRFWordInput`,
  `Cslib.Crypto.Protocols.ThresholdPRF.ThresholdPRFWordAdversary`,
  `Cslib.Crypto.Protocols.ThresholdPRF.ThresholdPRFWordAdversary.IsOraclePPT`: word-level
  oracle channels, adversary input encoding, and uniform strict oracle-PPT adversary class.
* `Cslib.Crypto.Protocols.ThresholdPRF.decodePartialQuery`: total payload decoder for
  `.partialEval` queries validating canonical `encProd encNat encBits (i, x)` encoding and
  `i ∈ parties`.
* `Cslib.Crypto.Protocols.ThresholdPRF.shareAt`: Shamir sharing polynomial evaluation at a party
  node over `ZMod (F.order d)`.
* `Cslib.Crypto.Protocols.ThresholdPRF.thresholdPRFWordRealGame`,
  `Cslib.Crypto.Protocols.ThresholdPRF.thresholdPRFWordIdealGame`: word-level static-corruption
  ROM real and ideal threshold DDH-PRF games.
* `Cslib.Crypto.Protocols.ThresholdPRF.thresholdPRFToDDHWord`: explicit uniform strict-PPT DDH
  distinguisher built from a word-level threshold-PRF adversary.

## Main results

* `Cslib.Crypto.Protocols.ThresholdPRF.thresholdPRF_combine_honest`: Lagrange combination of
  honest partial evaluations over any authorized coalition recovers `k • h`.
* `Cslib.Crypto.Protocols.ThresholdPRF.isPPT_thresholdPRFToDDHWord`: uniform strict-PPT
  certificate for `thresholdPRFToDDHWord`.
* `Cslib.Crypto.Protocols.ThresholdPRF.advantage_thresholdPRFWordRealGame_idealGame_le`:
  concrete per-parameter advantage reduction bound to `PrimeOrderGroupFamily.DDH`.
* `Cslib.Crypto.Protocols.ThresholdPRF.DDH.indistinguishable_thresholdPRFWord`: asymptotic
  word-level ROM threshold DDH-PRF pseudorandomness under `PrimeOrderGroupFamily.DDH`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 10.5 (Attack Game 10.6 / Definition 10.8, pp. 410–411),
  Section 10.11 (Exercise 10.8, p. 425), Section 22.1.1 (Lemma 22.1 / Corollary 22.2,
  pp. 928–929), and Section 22.5.2 (pp. 977–978).
* Historical context: M. Naor, B. Pinkas, O. Reingold, *Distributed Pseudo-Random Functions and
  KDCs*, EUROCRYPT 1999 (cited for bibliographic attribution; no numbered theorem claim or
  `CslibFrontierResults/` registration).
-/

public section

namespace Cslib.Crypto.Protocols.ThresholdPRF

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.SecretSharing Cslib.Probability
open Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Oracle channels, adversary wire interface, and payload decoding -/

/-- Oracle operations of a word-level ROM threshold DDH-PRF adversary: random-oracle hash queries
(`.hash`) and per-party partial-evaluation queries (`.partialEval`). -/
inductive ThresholdPRFOp where
  /-- Evaluate the random oracle `H(x)` on an arbitrary bit word `x`. -/
  | hash
  /-- Evaluate party `i`'s partial PRF share on input `x` (payload encodes `(i, x)`). -/
  | partialEval
  deriving DecidableEq

private instance : FinEnum ThresholdPRFOp :=
  FinEnum.ofList [.hash, .partialEval] fun x => by cases x <;> simp

instance : Finite ThresholdPRFOp :=
  Finite.of_injective (fun | .hash => false | .partialEval => true)
    (by rintro (_ | _) (_ | _) <;> simp)

/-- Setup input handed to a word-level static-corruption threshold DDH-PRF adversary: the unary
security parameter, group parameters, corrupt parties' Shamir secret shares, and all parties'
encoded public verification keys. -/
structure ThresholdPRFWordInput (F : PrimeOrderGroupFamily) where
  /-- The security parameter, given to machines in unary. -/
  secParam : ℕ
  /-- Public parameters selecting the prime-order group and generator. -/
  groupParameters : F.Desc
  /-- Canonical secret shares `0 ≤ σ_l < F.order d` for the statically corrupted parties. -/
  corruptShares : List ℕ
  /-- Encoded public verification keys `vk_i = share_i • g` for all parties in `parties d`. -/
  verificationKeys : List (List Bool)

/-- Multi-tape encoding of `ThresholdPRFWordInput F` in field order
`(secParam, groupParameters, corruptShares, verificationKeys)`, with `secParam` in unary
(`encUnary`), `groupParameters` via `F.encDesc`, `corruptShares` via `encList encNat`, and
`verificationKeys` via `encList encBits`; each field except the last is framed. -/
enc_structure encThresholdPRFWordInput (F : PrimeOrderGroupFamily) :
    ThresholdPRFWordInput F where
  secParam : encUnary,
  groupParameters : F.encDesc,
  corruptShares : (encList encNat),
  verificationKeys : (encList encBits)

/-- A word-level ROM threshold DDH-PRF adversary with adaptive `.hash` and `.partialEval` oracle
access. -/
abbrev ThresholdPRFWordAdversary (F : PrimeOrderGroupFamily) : Type :=
  ThresholdPRFWordInput F → FunctionOracleComp ThresholdPRFOp Bool

/-- Uniform strict oracle-PPT membership for `ThresholdPRFWordAdversary`. -/
def ThresholdPRFWordAdversary.IsOraclePPT {F : PrimeOrderGroupFamily}
    (A : ThresholdPRFWordAdversary F) : Prop :=
  IsOraclePPTOn (encThresholdPRFWordInput F) encBool A

private def partialQueryDecoder : PartialDecoder (encProd encNat encBits) :=
  PartialDecoder.ofDecoder (Decoder.pair Decoder.nat Decoder.bits)

/-- Decode a `.partialEval` query payload `payload` against admitted party list `parties`: returns
`some (i, x)` iff `payload = encProd encNat encBits (i, x)` and `i ∈ parties`, and `none`
otherwise. -/
def decodePartialQuery (parties : List ℕ) (payload : List Bool) :
    Option (ℕ × List Bool) :=
  (partialQueryDecoder.decode payload).filter fun ix => parties.contains ix.1

@[simp] theorem decodePartialQuery_encProd (parties : List ℕ) (i : ℕ) (x : List Bool) :
    decodePartialQuery parties (encProd encNat encBits (i, x)) =
      if parties.contains i then some (i, x) else none := by
  simp only [decodePartialQuery, PartialDecoder.decode_enc, Option.filter_some]

private theorem decodePartialQuery_eq_some_iff (parties : List ℕ) (payload : List Bool)
    (i : ℕ) (x : List Bool) :
    decodePartialQuery parties payload = some (i, x) ↔
      encProd encNat encBits (i, x) = payload ∧ i ∈ parties := by
  simp only [decodePartialQuery, Option.filter_eq_some_iff, partialQueryDecoder.decode_eq_some_iff,
    List.contains_iff_mem]

/-! ### Shamir sharing polynomial, correctness, and marginal share uniformity -/

section ShamirCore

variable (F : PrimeOrderGroupFamily)

/-- Evaluate the Shamir degree-`≤ t` sharing polynomial for secret `k` and tail coefficients
`r : Fin t → ZMod (F.order d)` at natural-number party node `node`. -/
noncomputable def shareAt (d : F.Desc) {t : ℕ} (k : ZMod (F.order d))
    (r : Fin t → ZMod (F.order d)) (node : ℕ) : ZMod (F.order d) :=
  letI : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  (Shamir.Polynomial.sharingPolynomial k (Shamir.Polynomial.tailPolynomial t r)).eval
    (node : ZMod (F.order d))

/-- **Correctness of threshold DDH-PRF combination**: combining honest partial evaluations
`shareAt F d k r i • h` over any coalition `S` of more than `t` nodes distinct modulo `F.order d`
via `PrimeOrderGroupFamily.lagrangeCombine d 0` recovers `k • h`. -/
theorem thresholdPRF_combine_honest (d : F.Desc) {t : ℕ} (k : ZMod (F.order d))
    (r : Fin t → ZMod (F.order d)) (h : F.Carrier d) {S : List ℕ}
    (hS : t < S.length) (hnodup : (S.map (Nat.cast : ℕ → ZMod (F.order d))).Nodup) :
    F.lagrangeCombine d 0 (S.map fun i => (i, shareAt F d k r i • h)) = k • h := by
  let _ : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have hdeg : (Shamir.Polynomial.sharingPolynomial k
      (Shamir.Polynomial.tailPolynomial t r)).degree < S.length :=
    (Shamir.Polynomial.degree_sharingPolynomial_tailPolynomial_lt_succ k t r).trans_le
      (by exact_mod_cast hS)
  simpa only [shareAt, Nat.cast_zero, Shamir.Polynomial.sharingPolynomial_eval,
    zero_mul, add_zero] using F.lagrangeCombine_eval_smul d hnodup hdeg 0 h

private noncomputable def evalCorrupt (d : F.Desc) (nodes : List ℕ) (k : ZMod (F.order d))
    (r : Fin nodes.length → ZMod (F.order d)) : Fin nodes.length → ZMod (F.order d) :=
  fun j => shareAt F d k r (nodes[j.val]'j.isLt)

private theorem nodup_cons_zero_map {q : ℕ} {nodes : List ℕ}
    (hnz : ∀ x ∈ nodes, (x : ZMod q) ≠ 0) (hnodup : (nodes.map (Nat.cast : ℕ → ZMod q)).Nodup) :
    ((0 :: nodes).map (Nat.cast : ℕ → ZMod q)).Nodup := by
  rw [List.map_cons, Nat.cast_zero, List.nodup_cons]
  refine ⟨fun hmem => ?_, hnodup⟩
  obtain ⟨x, hx, hx0⟩ := List.mem_map.mp hmem
  exact hnz x hx hx0

private theorem bijective_evalCorrupt (d : F.Desc) {nodes : List ℕ}
    (hnz : ∀ x ∈ nodes, (x : ZMod (F.order d)) ≠ 0)
    (hnodup : (nodes.map (Nat.cast : ℕ → ZMod (F.order d))).Nodup) (k : ZMod (F.order d)) :
    Function.Bijective (evalCorrupt F d nodes k) := by
  let _ : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun r₁ r₂ heq => ?_, rfl⟩
  let p :=
    Shamir.Polynomial.sharingPolynomial k (Shamir.Polynomial.tailPolynomial nodes.length r₁) -
    Shamir.Polynomial.sharingPolynomial k (Shamir.Polynomial.tailPolynomial nodes.length r₂)
  have hdeg : p.degree < ((0 :: nodes).length : WithBot ℕ) := by
    have hlen : ((0 :: nodes).length : WithBot ℕ) = (nodes.length : WithBot ℕ) + 1 := by
      rw [List.length_cons]
      exact_mod_cast rfl
    rw [hlen]
    exact (Polynomial.degree_sub_le _ _).trans_lt (max_lt
      (Shamir.Polynomial.degree_sharingPolynomial_tailPolynomial_lt_succ k nodes.length r₁)
      (Shamir.Polynomial.degree_sharingPolynomial_tailPolynomial_lt_succ k nodes.length r₂))
  have hnod : ((0 :: nodes).map (Nat.cast : ℕ → ZMod (F.order d))).Nodup := by
    simpa using nodup_cons_zero_map hnz hnodup
  have hinj : Function.Injective (fun idx : Fin (0 :: nodes).length =>
      ((0 :: nodes)[idx] : ZMod (F.order d))) := fun a b hab => Fin.ext <|
    (hnod.getElem_inj_iff (i := a.val) (hi := by simpa using a.isLt)
      (j := b.val) (hj := by simpa using b.isLt)).mp
      (by simpa only [List.getElem_map, Fin.getElem_fin] using hab)
  have hp0 : p = 0 := by
    by_cases h0 : p = 0
    · exact h0
    · refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hinj (fun idx => ?_)
        (by simpa [Fintype.card_fin] using (Polynomial.natDegree_lt_iff_degree_lt h0).mpr hdeg)
      cases idx using Fin.cases with
      | zero => simp [p, Shamir.Polynomial.sharingPolynomial_eval]
      | succ j =>
        have h := congrFun heq j
        simp only [evalCorrupt, shareAt] at h
        simp [p, h]
  funext j
  have hc := congrArg (fun f => f.coeff (j.val + 1)) (sub_eq_zero.mp hp0)
  simpa only [Shamir.Polynomial.sharingPolynomial, Polynomial.coeff_add, Polynomial.coeff_C_succ,
    zero_add, Polynomial.coeff_X_mul, Shamir.Polynomial.tailPolynomial_coeff] using hc

private theorem uniformOfFintype_map_evalCorrupt (d : F.Desc) {nodes : List ℕ}
    (hnz : ∀ x ∈ nodes, (x : ZMod (F.order d)) ≠ 0)
    (hnodup : (nodes.map (Nat.cast : ℕ → ZMod (F.order d))).Nodup) (k : ZMod (F.order d)) :
    (PMF.uniformOfFintype (Fin nodes.length → ZMod (F.order d))).map (evalCorrupt F d nodes k) =
      PMF.uniformOfFintype (Fin nodes.length → ZMod (F.order d)) :=
  PMF.uniformOfFintype_map_equiv (Equiv.ofBijective _ (bijective_evalCorrupt F d hnz hnodup k))

private theorem lagrangeCombine_shareAt_eq (d : F.Desc) {nodes : List ℕ}
    (hnz : ∀ x ∈ nodes, (x : ZMod (F.order d)) ≠ 0)
    (hnodup : (nodes.map (Nat.cast : ℕ → ZMod (F.order d))).Nodup)
    (k : ZMod (F.order d)) (r : Fin nodes.length → ZMod (F.order d))
    (i : ℕ) (h : F.Carrier d) :
    F.lagrangeCombine d i ((0, k • h) :: nodes.map fun l => (l, shareAt F d k r l • h)) =
      shareAt F d k r i • h := by
  let _ : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have hdeg : (Shamir.Polynomial.sharingPolynomial k
      (Shamir.Polynomial.tailPolynomial nodes.length r)).degree <
      ((0 :: nodes).length : WithBot ℕ) := by
    have hc : ((0 :: nodes).length : WithBot ℕ) = (nodes.length : WithBot ℕ) + 1 := by
      rw [List.length_cons]
      exact_mod_cast rfl
    rw [hc]
    exact Shamir.Polynomial.degree_sharingPolynomial_tailPolynomial_lt_succ k nodes.length r
  have hlist : (0, k • h) :: (nodes.map fun l => (l, shareAt F d k r l • h)) =
      (0 :: nodes).map fun j : ℕ =>
        (j, (Shamir.Polynomial.sharingPolynomial k
          (Shamir.Polynomial.tailPolynomial nodes.length r)).eval (j : ZMod (F.order d)) • h) := by
    simp [shareAt, Shamir.Polynomial.sharingPolynomial_eval]
  rw [hlist]
  exact F.lagrangeCombine_eval_smul d (nodup_cons_zero_map hnz hnodup) hdeg i h

private theorem zip_ofFn_evalCorrupt (d : F.Desc) (nodes : List ℕ) (k : ZMod (F.order d))
    (r : Fin nodes.length → ZMod (F.order d)) (h : F.Carrier d) :
    (nodes.zip (List.ofFn fun j => (evalCorrupt F d nodes k r j).val)).map
        (fun lc => (lc.1, (lc.2 : ZMod (F.order d)) • h)) =
      nodes.map fun l => (l, shareAt F d k r l • h) := by
  refine List.ext_getElem (by simp) fun idx h₁ h₂ => ?_
  have hidx : idx < nodes.length := by simpa using h₂
  simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, evalCorrupt,
    ZMod.natCast_zmod_val]

end ShamirCore

/-! ### Word-level static-corruption ROM games -/

section Games

variable (F : PrimeOrderGroupFamily)

private noncomputable def realFunctionOracle (d : F.Desc) (parties : List ℕ) {t : ℕ}
    (k : ZMod (F.order d)) (r : Fin t → ZMod (F.order d)) :
    ThresholdPRFOp × List Bool → StateT (List (List Bool × F.Carrier d)) PMF (List Bool)
  | (.hash, x), cache => do
    let (h, cache') ← memoize
      (fun _ => (PMF.uniformOfFintype (ZMod (F.order d))).map (· • F.generator d)) x cache
    return (F.encode d h, cache')
  | (.partialEval, payload), cache =>
    match decodePartialQuery parties payload with
    | none => PMF.pure ([], cache)
    | some (i, x) => do
      let (h, cache') ← memoize
        (fun _ => (PMF.uniformOfFintype (ZMod (F.order d))).map (· • F.generator d)) x cache
      return (F.encode d (shareAt F d k r i • h), cache')

private noncomputable def pairSimFunctionOracle (d : F.Desc) (parties corrupt : List ℕ)
    (σ : List ℕ) (pairLaw : PMF (F.Carrier d × F.Carrier d)) :
    ThresholdPRFOp × List Bool →
      StateT (List (List Bool × (F.Carrier d × F.Carrier d))) PMF (List Bool)
  | (.hash, x), cache => do
    let (hy, cache') ← memoize (fun _ => pairLaw) x cache
    return (F.encode d hy.1, cache')
  | (.partialEval, payload), cache =>
    match decodePartialQuery parties payload with
    | none => PMF.pure ([], cache)
    | some (i, x) => do
      let (hy, cache') ← memoize (fun _ => pairLaw) x cache
      let reply := F.lagrangeCombine d i
        ((0, hy.2) :: (corrupt.zip σ).map fun lc => (lc.1, (lc.2 : ZMod (F.order d)) • hy.1))
      return (F.encode d reply, cache')

private noncomputable def realWordGameAt (parties : F.Desc → List ℕ) (threshold : F.Desc → ℕ)
    (corrupt : F.Desc → List ℕ) (A : ThresholdPRFWordAdversary F) (n : ℕ) (d : F.Desc) : Game :=
  (PMF.uniformOfFintype (ZMod (F.order d))).bind fun k =>
    (PMF.uniformOfFintype (Fin (threshold d) → ZMod (F.order d))).bind fun r =>
      let inp : ThresholdPRFWordInput F :=
        { secParam := n
          groupParameters := d
          corruptShares := (corrupt d).map fun l => (shareAt F d k r l).val
          verificationKeys :=
            (parties d).map fun i => F.encode d (shareAt F d k r i • F.generator d) }
      (ProbOracleComp.runWith (realFunctionOracle F d (parties d) k r) (A inp) []).map Prod.fst

private noncomputable def idealWordGameAt (parties : F.Desc → List ℕ) (threshold : F.Desc → ℕ)
    (corrupt : F.Desc → List ℕ) (A : ThresholdPRFWordAdversary F) (n : ℕ) (d : F.Desc) : Game :=
  (PMF.uniformOfFintype (ZMod (F.order d))).bind fun k =>
    (PMF.uniformOfFintype (Fin (threshold d) → ZMod (F.order d))).bind fun r =>
      let σ := (corrupt d).map fun l => (shareAt F d k r l).val
      let inp : ThresholdPRFWordInput F :=
        { secParam := n
          groupParameters := d
          corruptShares := σ
          verificationKeys :=
            (parties d).map fun i => F.encode d (shareAt F d k r i • F.generator d) }
      (ProbOracleComp.runWith
        (pairSimFunctionOracle F d (parties d) (corrupt d) σ (F.ddhFixedURandomLaw d))
        (A inp) []).map Prod.fst

/-- Real word-level static-corruption ROM threshold DDH-PRF game over `PrimeOrderGroupFamily`:
draws `d ← setup n`, uniform secret `k`, and Shamir randomness `r : Fin (threshold d) → ZMod q`,
hands `A` the corrupt shares and public verification keys, and answers `.hash` and `.partialEval`
queries against one shared lazy random oracle `H`. -/
noncomputable def thresholdPRFWordRealGame (setup : ℕ → PMF F.Desc)
    (parties : F.Desc → List ℕ) (threshold : F.Desc → ℕ) (corrupt : F.Desc → List ℕ)
    (A : ThresholdPRFWordAdversary F) (n : ℕ) : Game :=
  (setup n).bind (realWordGameAt F parties threshold corrupt A n)

/-- Ideal word-level static-corruption ROM threshold DDH-PRF game over `PrimeOrderGroupFamily`:
draws the same Shamir `(k, r)`, corrupt shares, and verification keys as `thresholdPRFWordRealGame`,
and lazily draws independent uniform pairs `(H(x), Φ(x))`, answering `.partialEval (i, x)` by
exponent Lagrange interpolation through `(0, Φ(x))` and the corrupt partial shares
`shareAt F d k r l • H(x)`. -/
noncomputable def thresholdPRFWordIdealGame (setup : ℕ → PMF F.Desc)
    (parties : F.Desc → List ℕ) (threshold : F.Desc → ℕ) (corrupt : F.Desc → List ℕ)
    (A : ThresholdPRFWordAdversary F) (n : ℕ) : Game :=
  (setup n).bind (idealWordGameAt F parties threshold corrupt A n)

end Games

/-! ### Explicit uniform strict-PPT DDH reduction -/

section Reduction

variable (F : PrimeOrderGroupFamily)

private structure RerandPair where
  s : ℕ
  t : ℕ
  deriving DecidableEq

private enc_structure encRerandPair : RerandPair where
  s : encNat, t : encNat

private structure SimCaller (F : PrimeOrderGroupFamily) where
  ddh : F.DDHInput
  corruptShares : List ℕ

private enc_structure encSimCaller (F : PrimeOrderGroupFamily) : SimCaller F where
  ddh : F.encDDHInput, corruptShares : (encList encNat)

private structure HandlerCtx (F : PrimeOrderGroupFamily) where
  caller : SimCaller F
  op : ThresholdPRFOp
  payload : List Bool
  cache : List (List Bool × RerandPair)

private enc_structure encHandlerCtx (F : PrimeOrderGroupFamily) : HandlerCtx F where
  caller : (encSimCaller F),
  op : (encFinEnum ThresholdPRFOp),
  payload : encBits,
  cache : (encMemoCache encBits encRerandPair)

attribute [local fun_prop] PrimeOrderGroupFamily.encDDHInput_secParam_polyTime
  PrimeOrderGroupFamily.encDDHInput_groupParameters_polyTime
  PrimeOrderGroupFamily.encDDHInput_leftPublic_polyTime
  PrimeOrderGroupFamily.encDDHInput_rightPublic_polyTime
  PrimeOrderGroupFamily.encDDHInput_candidateShared_polyTime
  encRerandPair_s_polyTime encRerandPair_t_polyTime encRerandPair_mk_polyTime
  encSimCaller_ddh_polyTime encSimCaller_corruptShares_polyTime encSimCaller_mk_polyTime
  encHandlerCtx_caller_polyTime encHandlerCtx_op_polyTime
  encHandlerCtx_payload_polyTime encHandlerCtx_cache_polyTime encHandlerCtx_mk_polyTime

private noncomputable def sampleRerandPair (n : ℕ) (d : F.Desc) : ProbComp RerandPair := do
  let s ← F.sampleExp (n + (F.encDesc d).length) d
  let t ← F.sampleExp (n + (F.encDesc d).length) d
  return ⟨s, t⟩

private def buildVerificationKeys (parties corrupt : F.Desc → List ℕ)
    (d : F.Desc) (u : F.Carrier d) (σ : List ℕ) : List (List Bool) :=
  (parties d).map fun i =>
    F.encode d (F.lagrangeCombine d i
      ((0, u) :: ((corrupt d).zip σ).map fun lc =>
        (lc.1, (lc.2 : ZMod (F.order d)) • F.generator d)))

private def evalPartialReply (corrupt : F.Desc → List ℕ) (d : F.Desc)
    (h y : F.Carrier d) (σ : List ℕ) (i : ℕ) : List Bool :=
  F.encode d (F.lagrangeCombine d i
    ((0, y) :: ((corrupt d).zip σ).map fun lc => (lc.1, (lc.2 : ZMod (F.order d)) • h)))

private noncomputable def rerandWordHandler (parties corrupt : F.Desc → List ℕ)
    (caller : SimCaller F) (req : ThresholdPRFOp × List Bool)
    (cache : List (List Bool × RerandPair)) :
    ProbComp (List Bool × List (List Bool × RerandPair)) :=
  let d := caller.ddh.groupParameters
  let u := caller.ddh.leftPublic
  let v := caller.ddh.rightPublic
  let w := caller.ddh.candidateShared
  match req with
  | (.hash, x) => do
    let (st, cache') ← memoize (fun _ => sampleRerandPair F caller.ddh.secParam d) x cache
    let hy := F.ddhFixedURerandomize d u v w st.s st.t
    return (F.encode d hy.1, cache')
  | (.partialEval, payload) =>
    match decodePartialQuery (parties d) payload with
    | none => return ([], cache)
    | some (i, x) => do
      let (st, cache') ← memoize (fun _ => sampleRerandPair F caller.ddh.secParam d) x cache
      let hy := F.ddhFixedURerandomize d u v w st.s st.t
      return (evalPartialReply F corrupt d hy.1 hy.2 caller.corruptShares i, cache')

private def prepareAdvInput (parties corrupt : F.Desc → List ℕ)
    (caller : SimCaller F) : ThresholdPRFWordInput F where
  secParam := caller.ddh.secParam
  groupParameters := caller.ddh.groupParameters
  corruptShares := caller.corruptShares
  verificationKeys := buildVerificationKeys F parties corrupt caller.ddh.groupParameters
    caller.ddh.leftPublic caller.corruptShares

/-- Explicit uniform strict-PPT DDH distinguisher built from a word-level ROM threshold DDH-PRF
adversary: samples `|corrupt d|` corrupt shares via `F.sampleExp`, computes all public verification
keys by `PrimeOrderGroupFamily.lagrangeCombine`, and simulates `.hash` and `.partialEval` queries
by lazily memoizing fixed-`u` DDH rerandomizations `F.ddhFixedURerandomize`. -/
noncomputable def thresholdPRFToDDHWord (parties corrupt : F.Desc → List ℕ)
    (A : ThresholdPRFWordAdversary F) : F.DDHDistinguisher := fun n d u v w => do
  let σ ← OracleComp.replicate (corrupt d).length (F.sampleExp (n + (corrupt d).length) d)
  let caller : SimCaller F := ⟨⟨⟨n, d, u, v⟩, w⟩, σ⟩
  let res ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (rerandWordHandler F parties corrupt caller))
    (A (prepareAdvInput F parties corrupt caller))).run []
  return res.1

/-! ### Uniform strict-PPT certificates -/

private theorem computableInPolyTime_evalPartialReply {α : Type} {enc : α ↪ List Bool}
    {corrupt : F.Desc → List ℕ}
    (hcorrupt : ComputableInPolyTime corrupt F.encDesc (encList encNat))
    {d : α → F.Desc} {h y : (a : α) → F.Carrier (d a)} {σ : α → List ℕ} {i : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hh : ComputableInPolyTime (fun a => F.encode (d a) (h a)) enc encBits)
    (hy : ComputableInPolyTime (fun a => F.encode (d a) (y a)) enc encBits)
    (hσ : ComputableInPolyTime σ enc (encList encNat))
    (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun a => evalPartialReply F corrupt (d a) (h a) (y a) (σ a) (i a))
      enc encBits := by
  have hpairs : ComputableInPolyTime
      (fun a => ((0, y a) :: ((corrupt (d a)).zip (σ a)).map fun lc =>
        (lc.1, (lc.2 : ZMod (F.order (d a))) • h a)).map fun s => (s.1, F.encode (d a) s.2))
      enc (encList (encProd encNat encBits)) := by
    have hzip : ComputableInPolyTime (fun a => (corrupt (d a)).zip (σ a))
        enc (encList (encProd encNat encNat)) :=
      (ComputableInPolyTime.zip encNat encNat).comp ((hcorrupt.comp hd).prod hσ)
    have hmap : ComputableInPolyTime
        (fun a => ((corrupt (d a)).zip (σ a)).map fun lc =>
          (lc.1, F.smul (d a, lc.2, F.encode (d a) (h a))))
        enc (encList (encProd encNat encBits)) :=
      ComputableInPolyTime.mapWith
        (f := fun p : (F.Desc × List Bool) × (ℕ × ℕ) =>
          let (desc, hWord) := p.1
          let (node, coeff) := p.2
          (node, F.smul (desc, coeff, hWord)))
        (by realize_ppt) (hd.prod hh) hzip
    have hwords : ComputableInPolyTime
        (fun a => (0, F.encode (d a) (y a)) ::
          ((corrupt (d a)).zip (σ a)).map fun lc =>
            (lc.1, F.smul (d a, lc.2, F.encode (d a) (h a))))
        enc (encList (encProd encNat encBits)) :=
      ComputableInPolyTime.cons' ((ComputableInPolyTime.const 0).prod hy) hmap
    exact hwords.of_enc_eq fun a => by
      simp [List.map_map, Function.comp_def, F.smul_encode]
  exact PrimeOrderGroupFamily.computableInPolyTime_encode_lagrangeCombine hd hi hpairs

private theorem computableInPolyTime_buildVerificationKeys
    {parties corrupt : F.Desc → List ℕ}
    (hparties : ComputableInPolyTime parties F.encDesc (encList encNat))
    (hcorrupt : ComputableInPolyTime corrupt F.encDesc (encList encNat)) :
    ComputableInPolyTime
      (fun caller : SimCaller F =>
        buildVerificationKeys F parties corrupt caller.ddh.groupParameters
          caller.ddh.leftPublic caller.corruptShares)
      (encSimCaller F) (encList encBits) := by
  have hstep : ComputableInPolyTime
      (fun p : SimCaller F × ℕ =>
        evalPartialReply F corrupt p.1.ddh.groupParameters
          (F.generator p.1.ddh.groupParameters) p.1.ddh.leftPublic p.1.corruptShares p.2)
      (encProd (encSimCaller F) encNat) encBits :=
    computableInPolyTime_evalPartialReply F hcorrupt (by polytime)
      (PrimeOrderGroupFamily.computableInPolyTime_encode_generator (by polytime))
      (by polytime) (by polytime) (by polytime)
  exact ComputableInPolyTime.mapWith hstep .id' (hparties.comp (by polytime))

private theorem computableInPolyTime_prepareAdvInput
    {parties corrupt : F.Desc → List ℕ}
    (hparties : ComputableInPolyTime parties F.encDesc (encList encNat))
    (hcorrupt : ComputableInPolyTime corrupt F.encDesc (encList encNat)) :
    ComputableInPolyTime (prepareAdvInput F parties corrupt)
      (encSimCaller F) (encThresholdPRFWordInput F) :=
  encThresholdPRFWordInput_mk_polyTime F
    (F.encDDHInput_secParam_polyTime (encSimCaller_ddh_polyTime F .id'))
    (F.encDDHInput_groupParameters_polyTime (encSimCaller_ddh_polyTime F .id'))
    (encSimCaller_corruptShares_polyTime F .id')
    (computableInPolyTime_buildVerificationKeys F hparties hcorrupt)

private theorem isPPTOn_sampleRerandPair {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {d : α → F.Desc}
    (hn : ComputableInPolyTime n enc encUnary)
    (hd : ComputableInPolyTime d enc F.encDesc) :
    IsPPTOn enc encRerandPair (fun a => sampleRerandPair F (n a) (d a)) := by
  have hlen : ComputableInPolyTime (fun a => (F.encDesc (d a)).length) enc encUnary :=
    (ComputableInPolyTime.encoding_length F.encDesc).comp hd
  have _ := F.isPPTOn_sampleExp (hn.unary_add' hlen) hd
  realize_ppt [sampleRerandPair]

private theorem computableInPolyTime_ctxRerand {α : Type} {enc : α ↪ List Bool}
    {ctx : α → HandlerCtx F} (hctx : ComputableInPolyTime ctx enc (encHandlerCtx F)) :
    ComputableInPolyTime
      (fun z : α × (RerandPair × List (List Bool × RerandPair)) =>
        let c := (ctx z.1).caller.ddh
        let (st, _) := z.2
        let hy := F.ddhFixedURerandomize c.groupParameters c.leftPublic c.rightPublic
          c.candidateShared st.s st.t
        (F.encode c.groupParameters hy.1, F.encode c.groupParameters hy.2))
      (encProd enc (encProd encRerandPair (encMemoCache encBits encRerandPair)))
      (encProd encBits encBits) := by
  have hddh : ComputableInPolyTime
      (fun z : α × (RerandPair × List (List Bool × RerandPair)) => (ctx z.1).caller.ddh)
      (encProd enc (encProd encRerandPair (encMemoCache encBits encRerandPair))) F.encDDHInput := by
    have _ := hctx
    polytime
  have hst : ComputableInPolyTime
      (fun z : α × (RerandPair × List (List Bool × RerandPair)) => z.2.1)
      (encProd enc (encProd encRerandPair (encMemoCache encBits encRerandPair))) encRerandPair := by
    polytime
  exact PrimeOrderGroupFamily.computableInPolyTime_encode_ddhFixedURerandomize
    (F.encDDHInput_groupParameters_polyTime hddh)
    (F.encDDHInput_leftPublic_polyTime hddh)
    (F.encDDHInput_rightPublic_polyTime hddh)
    (F.encDDHInput_candidateShared_polyTime hddh)
    (encRerandPair_s_polyTime hst) (encRerandPair_t_polyTime hst)

private theorem isPPTOn_memoizeRerandPost {α : Type} {enc : α ↪ List Bool}
    (ctx : α → HandlerCtx F) (hctx : ComputableInPolyTime ctx enc (encHandlerCtx F))
    (key : α → List Bool) (hkey : ComputableInPolyTime key enc encBits)
    (reply : α → RerandPair → List Bool)
    (hreply : ComputableInPolyTime
      (fun z : α × (RerandPair × List (List Bool × RerandPair)) => reply z.1 z.2.1)
      (encProd enc (encProd encRerandPair (encMemoCache encBits encRerandPair))) encBits) :
    IsPPTOn enc (encProd encBits (encMemoCache encBits encRerandPair))
      (fun a => do
        let c := ctx a
        let (st, cache') ← memoize
          (fun _ => sampleRerandPair F c.caller.ddh.secParam c.caller.ddh.groupParameters)
          (key a) c.cache
        return (reply a st, cache')) := by
  have _ := hctx
  have hmemo := IsPPTOn.memoize
    (compute := fun a _ =>
      sampleRerandPair F (ctx a).caller.ddh.secParam (ctx a).caller.ddh.groupParameters)
    (query := key) (cache := fun a => (ctx a).cache)
    (isPPTOn_sampleRerandPair F (by polytime) (by polytime)) hkey (by polytime)
  exact (hmemo.map_with (f := fun a res => (reply a res.1, res.2))
    (hreply.prod (by polytime))).congr fun a => by
    simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map]
    rfl

private theorem isPPTOn_rerandHashBranch :
    IsPPTOn (encHandlerCtx F) (encProd encBits (encMemoCache encBits encRerandPair))
      (fun ctx => do
        let d := ctx.caller.ddh.groupParameters
        let (st, cache') ← memoize (fun _ => sampleRerandPair F ctx.caller.ddh.secParam d)
          ctx.payload ctx.cache
        let hy := F.ddhFixedURerandomize d ctx.caller.ddh.leftPublic ctx.caller.ddh.rightPublic
          ctx.caller.ddh.candidateShared st.s st.t
        return (F.encode d hy.1, cache')) :=
  isPPTOn_memoizeRerandPost F id .id' (fun ctx => ctx.payload) (by polytime)
    (fun ctx st =>
      let c := ctx.caller.ddh
      let hy := F.ddhFixedURerandomize c.groupParameters c.leftPublic c.rightPublic
        c.candidateShared st.s st.t
      F.encode c.groupParameters hy.1)
    ((ComputableInPolyTime.fst _ _).comp (computableInPolyTime_ctxRerand F .id'))

private theorem isPPTOn_rerandPartialBranch {parties corrupt : F.Desc → List ℕ}
    (hparties : ComputableInPolyTime parties F.encDesc (encList encNat))
    (hcorrupt : ComputableInPolyTime corrupt F.encDesc (encList encNat)) :
    IsPPTOn (encHandlerCtx F) (encProd encBits (encMemoCache encBits encRerandPair))
      (fun ctx =>
        let d := ctx.caller.ddh.groupParameters
        match decodePartialQuery (parties d) ctx.payload with
        | none => return ([], ctx.cache)
        | some (i, x) => do
          let (st, cache') ← memoize (fun _ => sampleRerandPair F ctx.caller.ddh.secParam d)
            x ctx.cache
          let hy := F.ddhFixedURerandomize d ctx.caller.ddh.leftPublic ctx.caller.ddh.rightPublic
            ctx.caller.ddh.candidateShared st.s st.t
          return (evalPartialReply F corrupt d hy.1 hy.2 ctx.caller.corruptShares i, cache')) := by
  let encP := encProd (encHandlerCtx F) (encProd encNat encBits)
  let encS := encProd encP (encProd encRerandPair (encMemoCache encBits encRerandPair))
  have hdec : ComputableInPolyTime
      (fun ctx : HandlerCtx F => decodePartialQuery (parties ctx.caller.ddh.groupParameters)
        ctx.payload) (encHandlerCtx F) (encSilentOption (encProd encNat encBits)) := by
    have _ := hparties.comp (by polytime : ComputableInPolyTime
      (fun p : HandlerCtx F × (ℕ × List Bool) => p.1.caller.ddh.groupParameters) encP F.encDesc)
    have hraw := partialQueryDecoder.computable.comp (by polytime : ComputableInPolyTime
      (fun ctx : HandlerCtx F => ctx.payload) (encHandlerCtx F) encBits)
    exact (hraw.optionElimWithInput (body := fun ctx ix =>
        if (parties ctx.caller.ddh.groupParameters).contains ix.1 then some ix else none)
      (.const none) (by realize_ppt)).of_enc_eq fun ctx => by
      simp only [decodePartialQuery]
      cases h : partialQueryDecoder.decode ctx.payload <;> simp [h, Option.filter, Option.elim]
  have hrerand := computableInPolyTime_ctxRerand F
    (ComputableInPolyTime.fst (encHandlerCtx F) (encProd encNat encBits))
  have hreply := computableInPolyTime_evalPartialReply F (enc := encS) hcorrupt
    (d := fun z => z.1.1.caller.ddh.groupParameters) (by polytime)
    ((ComputableInPolyTime.fst _ _).comp hrerand) ((ComputableInPolyTime.snd _ _).comp hrerand)
    (σ := fun z => z.1.1.caller.corruptShares) (by polytime)
    (i := fun z => z.1.2.1) (by polytime)
  let reply (ctx : HandlerCtx F) (ix : ℕ × List Bool) (st : RerandPair) : List Bool :=
    let c := ctx.caller.ddh
    let hy := F.ddhFixedURerandomize c.groupParameters c.leftPublic c.rightPublic
      c.candidateShared st.s st.t
    evalPartialReply F corrupt c.groupParameters hy.1 hy.2 ctx.caller.corruptShares ix.1
  let onSome (ctx : HandlerCtx F) (ix : ℕ × List Bool) :
      ProbComp (List Bool × List (List Bool × RerandPair)) := do
    let (st, cache') ← memoize
      (fun _ => sampleRerandPair F ctx.caller.ddh.secParam ctx.caller.ddh.groupParameters)
      ix.2 ctx.cache
    return (reply ctx ix st, cache')
  have hsome : IsPPTOn encP (encProd encBits (encMemoCache encBits encRerandPair))
      (fun p => onSome p.1 p.2) :=
    isPPTOn_memoizeRerandPost F (enc := encP) Prod.fst (by polytime) (fun p => p.2.2)
      (by polytime) (fun p st => reply p.1 p.2 st) hreply
  have hnone : IsPPTOn (encHandlerCtx F) (encProd encBits (encMemoCache encBits encRerandPair))
      (fun ctx => pure ([], ctx.cache)) := (by polytime : ComputableInPolyTime
        (fun ctx : HandlerCtx F => (([] : List Bool), ctx.cache)) _ _).isPPTOn
  exact (IsPPTOn.optionElim hdec hnone (onSome := onSome) hsome).congr fun ctx => by
    dsimp only [onSome, reply]
    cases decodePartialQuery (parties ctx.caller.ddh.groupParameters) ctx.payload <;> rfl

private theorem isPPTOn_rerandWordHandler {parties corrupt : F.Desc → List ℕ}
    (hparties : ComputableInPolyTime parties F.encDesc (encList encNat))
    (hcorrupt : ComputableInPolyTime corrupt F.encDesc (encList encNat)) :
    IsPPTOn
      (encHandlerCall (encSimCaller F) (encFinEnum ThresholdPRFOp)
        (encMemoCache encBits encRerandPair))
      (encProd encBits (encMemoCache encBits encRerandPair))
      (fun inp =>
        let (caller, req, cache) := inp
        rerandWordHandler F parties corrupt caller req cache) := by
  have hctx : IsPPTOn (encHandlerCtx F) (encProd encBits (encMemoCache encBits encRerandPair))
      (fun ctx => rerandWordHandler F parties corrupt ctx.caller (ctx.op, ctx.payload) ctx.cache) :=
    (IsPPTOn.cond (by realize_ppt : ComputableInPolyTime
        (fun ctx : HandlerCtx F => decide (ctx.op = .hash)) (encHandlerCtx F) encBool)
      (isPPTOn_rerandHashBranch F) (isPPTOn_rerandPartialBranch F hparties hcorrupt)).congr
        fun ctx => by cases h : ctx.op <;> simp [rerandWordHandler]
  have hmk : ComputableInPolyTime
      (fun inp : SimCaller F × (ThresholdPRFOp × List Bool) × List (List Bool × RerandPair) =>
        HandlerCtx.mk inp.1 inp.2.1.1 inp.2.1.2 inp.2.2)
      (encHandlerCall (encSimCaller F) (encFinEnum ThresholdPRFOp)
        (encMemoCache encBits encRerandPair)) (encHandlerCtx F) := by polytime
  exact (hctx.preprocess hmk).congr fun ⟨_, ⟨_, _⟩, _⟩ => rfl

private theorem length_encRerandPair_of_mem_support {n : ℕ} {d : F.Desc} {st : RerandPair}
    (hst : st ∈ (ProbComp.eval (sampleRerandPair F n d)).support) :
    (encRerandPair st).length ≤ 3 * (encNat (F.order d)).length + 1 := by
  supp_cases hst [sampleRerandPair] with ⟨s, hs, t, ht, rfl⟩
  have hs' := length_encNat_mono (F.lt_order_of_mem_support_sampleExp hs).le
  have ht' := length_encNat_mono (F.lt_order_of_mem_support_sampleExp ht).le
  enc_len [encRerandPair_apply, hs', ht']

private theorem rerandWordHandler_step_bound (parties corrupt : F.Desc → List ℕ)
    (caller : SimCaller F) (req : ThresholdPRFOp × List Bool)
    (cache : List (List Bool × RerandPair))
    (res : List Bool × List (List Bool × RerandPair))
    (hres : res ∈ (ProbComp.eval (rerandWordHandler F parties corrupt caller req cache)).support) :
    res.2 = cache ∨ ∃ e : List Bool × RerandPair, res.2 = e :: cache ∧
      (encProd encBits encRerandPair e).length ≤
        2 * req.2.length + 3 * (encNat (F.order caller.ddh.groupParameters)).length + 2 := by
  have hmemo_step {x : List Bool} (hx : x.length ≤ req.2.length)
      {st : RerandPair} {cache' : List (List Bool × RerandPair)}
      (hmemo : (st, cache') ∈ (memoize (fun _ =>
        ProbComp.eval (sampleRerandPair F caller.ddh.secParam caller.ddh.groupParameters))
        x cache).support) :
      cache' = cache ∨ ∃ e : List Bool × RerandPair, cache' = e :: cache ∧
        (encProd encBits encRerandPair e).length ≤
          2 * req.2.length + 3 * (encNat (F.order caller.ddh.groupParameters)).length + 2 := by
    rcases (RandomOracle.mem_support_memoize_iff _ _ _ _).mp hmemo with ⟨_, heq⟩ | ⟨_, hst, heq⟩
    · exact Or.inl heq
    · have hstLen := length_encRerandPair_of_mem_support F (st := st) hst
      exact Or.inr ⟨(x, st), heq, by enc_len [hstLen, hx]⟩
  rcases req with ⟨op, payload⟩
  cases op with
  | hash =>
    supp_cases hres [rerandWordHandler, ProbComp.eval_memoize] with ⟨⟨st, cache'⟩, hmemo, rfl⟩
    exact hmemo_step le_rfl hmemo
  | partialEval =>
    simp only [rerandWordHandler] at hres
    cases hdec : decodePartialQuery (parties caller.ddh.groupParameters) payload with
    | none =>
      simp only [hdec, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
      exact Or.inl (congrArg Prod.snd hres)
    | some ix =>
      rcases ix with ⟨i, x⟩
      have hxlen : x.length ≤ payload.length := by
        rw [← ((decodePartialQuery_eq_some_iff _ _ _ _).mp hdec).1]
        enc_len
      supp_cases hres [hdec, ProbComp.eval_memoize] with ⟨⟨st, cache'⟩, hmemo, rfl⟩
      exact hmemo_step hxlen hmemo

/-- **Uniform strict-PPT certificate for `thresholdPRFToDDHWord`**: whenever `parties` and `corrupt`
are polynomial-time functions of `F.Desc` and `A` is uniform strict oracle-PPT, the DDH
distinguisher `thresholdPRFToDDHWord F parties corrupt A` is uniform strict PPT. -/
theorem isPPT_thresholdPRFToDDHWord {parties corrupt : F.Desc → List ℕ}
    (hparties : ComputableInPolyTime parties F.encDesc (encList encNat))
    (hcorrupt : ComputableInPolyTime corrupt F.encDesc (encList encNat))
    {A : ThresholdPRFWordAdversary F} (hA : A.IsOraclePPT) :
    (thresholdPRFToDDHWord F parties corrupt A).IsPPT := by
  have _ : PolyBounded (fun p : SimCaller F × List Bool =>
      (encProd (encSimCaller F) encBits p).length)
      (fun p => (encNat (F.order p.1.ddh.groupParameters)).length) :=
    (F.computableInPolyTime_order.comp (by polytime)).polyBounded_length
  have hrun := hA.run_interpret_preprocess_of_cons_le
    (operationEncoding := encFinEnum ThresholdPRFOp)
    (entryEncoding := encProd encBits encRerandPair)
    (entryBound := fun caller w =>
      2 * w.length + 3 * (encNat (F.order caller.ddh.groupParameters)).length + 2)
    (computableInPolyTime_prepareAdvInput F hparties hcorrupt)
    (isPPTOn_rerandWordHandler F hparties hcorrupt)
    (.const []) (by growth_poly) (rerandWordHandler_step_bound F parties corrupt)
  have hcorLen : ComputableInPolyTime (fun x : F.DDHInput => (corrupt x.groupParameters).length)
      F.encDDHInput encUnary :=
    (ComputableInPolyTime.length_list encNat).comp (hcorrupt.comp (by polytime))
  have hsample := (F.isPPTOn_sampleExp
    ((F.encDDHInput_secParam_polyTime .id').unary_add' hcorLen)
    (F.encDDHInput_groupParameters_polyTime .id')).replicate hcorLen
  have hbind := hsample.bind_with
    (second := fun x σ => Prod.fst <$> (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (rerandWordHandler F parties corrupt ⟨x, σ⟩))
      (A (prepareAdvInput F parties corrupt ⟨x, σ⟩))).run [])
    ((hrun.preprocess (by polytime : ComputableInPolyTime
      (fun p : F.DDHInput × List ℕ => SimCaller.mk p.1 p.2)
      (encProd F.encDDHInput (encList encNat)) (encSimCaller F))).map
      (ComputableInPolyTime.fst _ _))
  exact hbind.congr fun ⟨⟨_, _, _, _⟩, _⟩ => by simp [thresholdPRFToDDHWord, ProbComp.eval_map]

end Reduction

/-! ### Exact game equivalences and statistical sampling bounds -/

section SecurityProof

variable (F : PrimeOrderGroupFamily)

private theorem lookup_map_snd {K V W : Type} [BEq K] (f : V → W) (x : K) :
    ∀ l : List (K × V), (l.map fun e => (e.1, f e.2)).lookup x = (l.lookup x).map f
  | [] => rfl
  | (k, v) :: rest => by
    simp only [List.map_cons, List.lookup_cons]
    cases x == k <;> simp [lookup_map_snd f x rest]

private theorem memoize_map_value {K V W : Type} [BEq K] (f : V → W) (μ : PMF V)
    (x : K) (cache : List (K × V)) :
    (memoize (fun _ => μ) x cache).map (fun z => (f z.1, z.2.map fun e => (e.1, f e.2))) =
      memoize (fun _ => μ.map f) x (cache.map fun e => (e.1, f e.2)) := by
  simp only [Cslib.memoize, lookup_map_snd]
  cases cache.lookup x with
  | some v => simp [PMF.pure_map]
  | none =>
    simp only [Option.map_none, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind,
      PMF.pure_map, PMF.bind_map, Function.comp_def, List.map_cons]

private noncomputable def exactRerandGameAt (parties corrupt : F.Desc → List ℕ)
    (A : ThresholdPRFWordAdversary F) (n : ℕ) (d : F.Desc) (u v w : F.Carrier d) : Game :=
  (PMF.uniformOfFintype (Fin (corrupt d).length → ZMod (F.order d))).bind fun σ =>
    let σList := List.ofFn fun j => (σ j).val
    let caller : SimCaller F := ⟨⟨⟨n, d, u, v⟩, w⟩, σList⟩
    (ProbOracleComp.runWith
      (pairSimFunctionOracle F d (parties d) (corrupt d) σList (F.ddhFixedURerandomizeLaw d u v w))
      (A (prepareAdvInput F parties corrupt caller)) []).map Prod.fst

private theorem evalCorrupt_input_eq (parties corrupt : F.Desc → List ℕ) (n : ℕ) (d : F.Desc)
    (hnz : ∀ x ∈ corrupt d, (x : ZMod (F.order d)) ≠ 0)
    (hnodup : ((corrupt d).map (Nat.cast : ℕ → ZMod (F.order d))).Nodup)
    (α : ZMod (F.order d)) (v w : F.Carrier d)
    (r : Fin (corrupt d).length → ZMod (F.order d)) :
    prepareAdvInput F parties corrupt
        ⟨⟨⟨n, d, α • F.generator d, v⟩, w⟩,
          List.ofFn fun j => (evalCorrupt F d (corrupt d) α r j).val⟩ =
      { secParam := n
        groupParameters := d
        corruptShares := (corrupt d).map fun l => (shareAt F d α r l).val
        verificationKeys :=
          (parties d).map fun i => F.encode d (shareAt F d α r i • F.generator d) } := by
  have hσ : (List.ofFn fun j => (evalCorrupt F d (corrupt d) α r j).val) =
      (corrupt d).map fun l => (shareAt F d α r l).val :=
    List.ext_getElem (by simp) fun idx h₁ h₂ => by simp [evalCorrupt]
  have hvk : buildVerificationKeys F parties corrupt d (α • F.generator d)
      (List.ofFn fun j => (evalCorrupt F d (corrupt d) α r j).val) =
      (parties d).map fun i => F.encode d (shareAt F d α r i • F.generator d) := by
    simp only [buildVerificationKeys, zip_ofFn_evalCorrupt,
      lagrangeCombine_shareAt_eq F d hnz hnodup]
  simp only [prepareAdvInput]
  rw [hvk, hσ]

private theorem realFunctionOracle_map_eq_pairSimFunctionOracle (d : F.Desc)
    (parties corrupt : List ℕ) (hnz : ∀ x ∈ corrupt, (x : ZMod (F.order d)) ≠ 0)
    (hnodup : (corrupt.map (Nat.cast : ℕ → ZMod (F.order d))).Nodup)
    (α : ZMod (F.order d)) (r : Fin corrupt.length → ZMod (F.order d))
    (req : ThresholdPRFOp × List Bool) (cache : List (List Bool × F.Carrier d)) :
    (realFunctionOracle F d parties α r req cache).map
        (fun z => (z.1, z.2.map fun e => (e.1, (e.2, α • e.2)))) =
      pairSimFunctionOracle F d parties corrupt
        (List.ofFn fun j => (evalCorrupt F d corrupt α r j).val) (F.ddhFixedURealLaw d α)
        req (cache.map fun e => (e.1, (e.2, α • e.2))) := by
  have hlaw : ((PMF.uniformOfFintype (ZMod (F.order d))).map (· • F.generator d)).map
      (fun h : F.Carrier d => (h, α • h)) = F.ddhFixedURealLaw d α := by
    rw [← F.ddhFixedURerandomizeLaw_real d α 0]
    simp only [PrimeOrderGroupFamily.ddhFixedURerandomizeLaw,
      PrimeOrderGroupFamily.ddhFixedURerandomize, mul_zero, zero_smul, smul_zero, add_zero,
      PMF.map, PMF.bind_const, pmf_norm]
    refine congrArg (PMF.bind _) (funext fun δ => ?_)
    rw [smul_smul, smul_smul, mul_comm]
  have hm (x : List Bool) := hlaw ▸ memoize_map_value (fun h : F.Carrier d => (h, α • h))
    ((PMF.uniformOfFintype (ZMod (F.order d))).map (· • F.generator d)) x cache
  rcases req with ⟨op, payload⟩
  cases op with
  | hash =>
    simpa only [realFunctionOracle, pairSimFunctionOracle, PMF.map, pmf_norm] using
      congrArg (PMF.map fun (hy, c) => (F.encode d hy.1, c)) (hm payload)
  | partialEval =>
    simp only [realFunctionOracle, pairSimFunctionOracle]
    cases decodePartialQuery parties payload with
    | none => simp
    | some ix =>
      rcases ix with ⟨i, x⟩
      have hpost := congrArg (PMF.map fun (hy, c) =>
        (F.encode d (F.lagrangeCombine d i
          ((0, hy.2) :: corrupt.map fun l => (l, shareAt F d α r l • hy.1))), c)) (hm x)
      simpa only [zip_ofFn_evalCorrupt, lagrangeCombine_shareAt_eq F d hnz hnodup α r i,
        PMF.map, pmf_norm] using hpost

private theorem exactRerandGameAt_real_eq_of_len (parties corrupt : F.Desc → List ℕ)
    (A : ThresholdPRFWordAdversary F) (n : ℕ) (d : F.Desc) {t : ℕ}
    (hlen : (corrupt d).length = t)
    (hnz : ∀ x ∈ corrupt d, (x : ZMod (F.order d)) ≠ 0)
    (hnodup : ((corrupt d).map (Nat.cast : ℕ → ZMod (F.order d))).Nodup) :
    (F.ddhRealTupleLaw d).bind (fun (u, v, w) => exactRerandGameAt F parties corrupt A n d u v w) =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun k =>
        (PMF.uniformOfFintype (Fin t → ZMod (F.order d))).bind fun r =>
          let inp : ThresholdPRFWordInput F :=
            { secParam := n
              groupParameters := d
              corruptShares := (corrupt d).map fun l => (shareAt F d k r l).val
              verificationKeys :=
                (parties d).map fun i => F.encode d (shareAt F d k r i • F.generator d) }
          (ProbOracleComp.runWith
            (realFunctionOracle F d (parties d) k r) (A inp) []).map Prod.fst := by
  subst hlen
  simp only [PrimeOrderGroupFamily.ddhRealTupleLaw, exactRerandGameAt, prepareAdvInput, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun α => ?_)
  simp_rw [F.ddhFixedURerandomizeLaw_real d α]
  rw [PMF.bind_const]
  conv_lhs => rw [← uniformOfFintype_map_evalCorrupt F d hnz hnodup α]
  rw [PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  have hinp := evalCorrupt_input_eq F parties corrupt n d hnz hnodup α 0 0 r
  simp only [prepareAdvInput] at hinp
  dsimp only [Function.comp_apply]
  rw [hinp]
  simpa only [PMF.map_comp, Function.comp_def, List.map_nil] using (congrArg (PMF.map Prod.fst)
    (ProbOracleComp.runWith_map_state (realFunctionOracle F d (parties d) α r)
      (pairSimFunctionOracle F d (parties d) (corrupt d)
        (List.ofFn fun j => (evalCorrupt F d (corrupt d) α r j).val) (F.ddhFixedURealLaw d α))
      (List.map fun e : List Bool × F.Carrier d => (e.1, (e.2, α • e.2)))
      (realFunctionOracle_map_eq_pairSimFunctionOracle F d (parties d) (corrupt d) hnz hnodup α r)
      (A _) [])).symm

private theorem exactRerandGameAt_random_eq_of_ne (parties corrupt : F.Desc → List ℕ)
    (A : ThresholdPRFWordAdversary F) (n : ℕ) (d : F.Desc) {t : ℕ}
    (hlen : (corrupt d).length = t)
    (hnz : ∀ x ∈ corrupt d, (x : ZMod (F.order d)) ≠ 0)
    (hnodup : ((corrupt d).map (Nat.cast : ℕ → ZMod (F.order d))).Nodup)
    (α β : ZMod (F.order d)) {γ : ZMod (F.order d)} (hγ : γ ≠ α * β) :
    exactRerandGameAt F parties corrupt A n d
        (α • F.generator d) (β • F.generator d) (γ • F.generator d) =
      (PMF.uniformOfFintype (Fin t → ZMod (F.order d))).bind fun r =>
        let σ := (corrupt d).map fun l => (shareAt F d α r l).val
        let inp : ThresholdPRFWordInput F :=
          { secParam := n
            groupParameters := d
            corruptShares := σ
            verificationKeys :=
              (parties d).map fun i => F.encode d (shareAt F d α r i • F.generator d) }
        (ProbOracleComp.runWith
          (pairSimFunctionOracle F d (parties d) (corrupt d) σ (F.ddhFixedURandomLaw d))
          (A inp) []).map Prod.fst := by
  subst hlen
  unfold exactRerandGameAt
  rw [F.ddhFixedURerandomizeLaw_random d hγ]
  conv_lhs => rw [← uniformOfFintype_map_evalCorrupt F d hnz hnodup α]
  rw [PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  have hσ : (List.ofFn fun j => (evalCorrupt F d (corrupt d) α r j).val) =
      (corrupt d).map fun l => (shareAt F d α r l).val :=
    List.ext_getElem (by simp) fun idx h₁ h₂ => by simp [evalCorrupt]
  dsimp only [Function.comp_apply]
  rw [evalCorrupt_input_eq F parties corrupt n d hnz hnodup α _ _ r, hσ]

private theorem advantage_exactRerandGameAt_random_ideal_le (parties : F.Desc → List ℕ)
    (threshold : F.Desc → ℕ) (corrupt : F.Desc → List ℕ) (A : ThresholdPRFWordAdversary F)
    (n : ℕ) (d : F.Desc)
    (hlen : (corrupt d).length = threshold d)
    (hnz : ∀ x ∈ corrupt d, (x : ZMod (F.order d)) ≠ 0)
    (hnodup : ((corrupt d).map (Nat.cast : ℕ → ZMod (F.order d))).Nodup) :
    Game.advantage
      ((F.ddhRandomTupleLaw d).bind fun (u, v, w) =>
        exactRerandGameAt F parties corrupt A n d u v w)
      (idealWordGameAt F parties threshold corrupt A n d) ≤ (F.order d : ℝ≥0)⁻¹ := by
  simp only [PrimeOrderGroupFamily.ddhRandomTupleLaw, idealWordGameAt, pmf_norm]
  peel_binds α
  rw [← PMF.bind_const (PMF.uniformOfFintype (ZMod (F.order d)))
    ((PMF.uniformOfFintype (Fin (threshold d) → ZMod (F.order d))).bind _)]
  peel_binds β
  simpa only [ZMod.card] using Game.advantage_bind_uniformOfFintype_of_ne_le (α * β)
    (fun γ => exactRerandGameAt F parties corrupt A n d
      (α • F.generator d) (β • F.generator d) (γ • F.generator d))
    _ (fun γ hγ => exactRerandGameAt_random_eq_of_ne F parties corrupt A n d
      hlen hnz hnodup α β hγ)

private theorem closeTo_sampleRerandPair_ddhFixedURerandomizeLaw (n : ℕ) (d : F.Desc)
    (u v w : F.Carrier d) :
    CloseTo
      ((ProbComp.eval (sampleRerandPair F n d)).map fun st =>
        F.ddhFixedURerandomize d u v w st.s st.t)
      (F.ddhFixedURerandomizeLaw d u v w)
      ((2 : ℝ≥0∞) / 2 ^ (n + (F.encDesc d).length)) := by
  set m := n + (F.encDesc d).length
  have h1 : CloseTo ((ProbComp.eval (F.sampleExp m d)).map (Nat.cast : ℕ → ZMod (F.order d)))
      (PMF.uniformOfFintype (ZMod (F.order d))) (1 / 2 ^ m : ℝ≥0) :=
    (F.closeTo_uniform_sampleExp m d).symm
  have htr := h1.bind (fun σ _ => h1.map (F.ddhFixedURerandomize d u v w σ))
  have heps : ((1 / 2 ^ m : ℝ≥0) : ℝ≥0∞) + (1 / 2 ^ m : ℝ≥0) = (2 : ℝ≥0∞) / 2 ^ m := by
    rw [← ENNReal.coe_add, ← add_div, one_add_one_eq_two]
    push_cast [ENNReal.coe_div (pow_ne_zero _ two_ne_zero)]
    rfl
  rw [heps] at htr
  simpa only [sampleRerandPair, PrimeOrderGroupFamily.ddhFixedURerandomizeLaw, PMF.map,
    pmf_norm] using htr

private theorem closeTo_rerandWordHandler_step (parties corrupt : F.Desc → List ℕ)
    (caller : SimCaller F) (req : ThresholdPRFOp × List Bool)
    (cache : List (List Bool × RerandPair)) :
    let d := caller.ddh.groupParameters
    let u := caller.ddh.leftPublic
    let v := caller.ddh.rightPublic
    let w := caller.ddh.candidateShared
    let mapCache := List.map fun e : List Bool × RerandPair =>
      (e.1, F.ddhFixedURerandomize d u v w e.2.s e.2.t)
    CloseTo
      ((ProbComp.eval (rerandWordHandler F parties corrupt caller req cache)).map fun z =>
        (z.1, mapCache z.2))
      (pairSimFunctionOracle F d (parties d) (corrupt d) caller.corruptShares
        (F.ddhFixedURerandomizeLaw d u v w) req (mapCache cache))
      ((2 : ℝ≥0∞) / 2 ^ (caller.ddh.secParam + (F.encDesc d).length)) := by
  intro d u v w mapCache
  have hcloseMemo (x : List Bool) :
      CloseTo
        ((ProbComp.eval (memoize (fun _ => sampleRerandPair F caller.ddh.secParam d) x cache)).map
          fun z => (F.ddhFixedURerandomize d u v w z.1.s z.1.t, mapCache z.2))
        (memoize (fun _ => F.ddhFixedURerandomizeLaw d u v w) x (mapCache cache))
        ((2 : ℝ≥0∞) / 2 ^ (caller.ddh.secParam + (F.encDesc d).length)) := by
    rw [ProbComp.eval_memoize, Cslib.memoize, Cslib.memoize]
    dsimp only [mapCache]
    rw [lookup_map_snd (f := fun st : RerandPair => F.ddhFixedURerandomize d u v w st.s st.t)]
    cases cache.lookup x with
    | some st => simpa only [Option.map_some, pmf_norm] using (CloseTo.refl _).mono zero_le
    | none =>
      simpa only [Option.map_none, mapCache, List.map_cons, PMF.map, pmf_norm] using
        (closeTo_sampleRerandPair_ddhFixedURerandomizeLaw F caller.ddh.secParam d u v w).map
          fun hy => (hy, (x, hy) :: mapCache cache)
  rcases req with ⟨op, payload⟩
  cases op with
  | hash =>
    simpa only [rerandWordHandler, pairSimFunctionOracle, PMF.map, pmf_norm] using
      (hcloseMemo payload).map fun (hy, c) => (F.encode d hy.1, c)
  | partialEval =>
    simp only [rerandWordHandler, pairSimFunctionOracle]
    cases decodePartialQuery (parties d) payload with
    | none => simpa only [pmf_norm] using (CloseTo.refl _).mono zero_le
    | some ix =>
      rcases ix with ⟨i, x⟩
      simpa only [evalPartialReply, PMF.map, pmf_norm] using (hcloseMemo x).map fun (hy, c) =>
        (F.encode d (F.lagrangeCombine d i ((0, hy.2) :: ((corrupt d).zip caller.corruptShares).map
          fun lc : ℕ × ℕ => (lc.1, (lc.2 : ZMod (F.order d)) • hy.1))), c)

private theorem closeTo_replicate_sampleExp (n t : ℕ) (d : F.Desc) :
    CloseTo
      (ProbComp.eval (OracleComp.replicate t (F.sampleExp (n + t) d)))
      ((PMF.uniformOfFintype (Fin t → ZMod (F.order d))).map fun σ =>
        List.ofFn fun j => (σ j).val)
      ((1 : ℝ≥0∞) / 2 ^ n) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  have h := (ProbComp.closeTo_replicate_sampleModIndex t
    (n + t + (encNat (F.order d)).length) (F.order d)).symm
  rw [ProbComp.sampleModIndex_eq_sampleModNat _ (F.prime_order d).pos] at h
  refine h.mono ?_
  have hq : (F.order d : ℝ≥0∞) ≤ 2 ^ (encNat (F.order d)).length := by
    simpa only [encNat_apply, Nat.size_eq_bits_len] using
      (by exact_mod_cast (Nat.lt_size_self (F.order d)).le :
        (F.order d : ℝ≥0∞) ≤ 2 ^ (F.order d).size)
  have ht : (t : ℝ≥0∞) ≤ 2 ^ t := by exact_mod_cast Nat.lt_two_pow_self.le
  rw [pow_add, pow_add, mul_assoc]
  refine (ENNReal.div_le_div_right (mul_le_mul' ht hq) _).trans_eq ?_
  conv_lhs => arg 1; rw [← one_mul ((2 : ℝ≥0∞) ^ t * 2 ^ (encNat (F.order d)).length)]
  exact ENNReal.mul_div_mul_right (1 : ℝ≥0∞) ((2 : ℝ≥0∞) ^ n)
    (mul_ne_zero (pow_ne_zero t two_ne_zero)
      (pow_ne_zero (encNat (F.order d)).length two_ne_zero))
    (by finiteness)

private theorem advantage_thresholdPRFToDDHWord_exactRerandGameAt_le
    (parties corrupt : F.Desc → List ℕ) (A : ThresholdPRFWordAdversary F)
    (n : ℕ) (d : F.Desc) (u v w : F.Carrier d) (Q : ℕ)
    (hQ : ∀ σ : List ℕ, σ.length = (corrupt d).length → (∀ c ∈ σ, c < F.order d) →
      ProbOracleComp.IsQueryBounded
        (A (prepareAdvInput F parties corrupt ⟨⟨⟨n, d, u, v⟩, w⟩, σ⟩)) Q) :
    Game.advantage
      (ProbComp.eval (thresholdPRFToDDHWord F parties corrupt A n d u v w))
      (exactRerandGameAt F parties corrupt A n d u v w) ≤
      1 / 2 ^ n + (2 * Q : ℝ≥0) / 2 ^ (n + (F.encDesc d).length) := by
  let exactCont (σ : List ℕ) : Game :=
    let caller : SimCaller F := ⟨⟨⟨n, d, u, v⟩, w⟩, σ⟩
    (ProbOracleComp.runWith
      (pairSimFunctionOracle F d (parties d) (corrupt d) σ (F.ddhFixedURerandomizeLaw d u v w))
      (A (prepareAdvInput F parties corrupt caller)) []).map Prod.fst
  let mid : Game :=
    (ProbComp.eval (OracleComp.replicate (corrupt d).length
      (F.sampleExp (n + (corrupt d).length) d))).bind exactCont
  have h1 : Game.advantage
      (ProbComp.eval (thresholdPRFToDDHWord F parties corrupt A n d u v w)) mid ≤
      (2 * Q : ℝ≥0) / 2 ^ (n + (F.encDesc d).length) := by
    simp only [thresholdPRFToDDHWord, mid, ProbOracleComp.eval_run_interpret_eq_runWith, pmf_norm]
    peel_binds σ
    have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
    rw [PrimeOrderGroupFamily.sampleExp,
      ← ProbComp.sampleModIndex_eq_sampleModNat _ (F.prime_order d).pos] at σ_mem
    obtain ⟨v', rfl⟩ := ProbComp.exists_vector_of_mem_support_replicate_sampleModIndex σ_mem
    let caller : SimCaller F := ⟨⟨⟨n, d, u, v⟩, w⟩, List.ofFn fun j => (v' j).val⟩
    have hrun := (ProbOracleComp.closeTo_runWith_map_of_isQueryBounded
      (fun req cache => ProbComp.eval (rerandWordHandler F parties corrupt caller req cache))
      (pairSimFunctionOracle F d (parties d) (corrupt d) (List.ofFn fun j => (v' j).val)
        (F.ddhFixedURerandomizeLaw d u v w))
      (List.map fun e : List Bool × RerandPair =>
        (e.1, F.ddhFixedURerandomize d u v w e.2.s e.2.t))
      ((2 : ℝ≥0∞) / 2 ^ (n + (F.encDesc d).length))
      (closeTo_rerandWordHandler_step F parties corrupt caller)
      (hQ _ List.length_ofFn fun c hc => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc
        exact ZMod.val_lt (v' j)) []).map Prod.fst
    simp only [PMF.map_comp, Function.comp_def, List.map_nil] at hrun
    rw [← ENNReal.coe_le_coe]
    refine (Game.closeTo_iff_coe_advantage_le.mp hrun).trans_eq ?_
    rw [ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
    push_cast
    ring
  have h2 : Game.advantage mid (exactRerandGameAt F parties corrupt A n d u v w) ≤ 1 / 2 ^ n := by
    have hcl := Game.closeTo_iff_coe_advantage_le.mp
      ((closeTo_replicate_sampleExp F n (corrupt d).length d).bind_left exactCont)
    rw [PMF.bind_map] at hcl
    rw [← ENNReal.coe_le_coe]
    refine hcl.trans_eq ?_
    rw [ENNReal.coe_div (pow_ne_zero _ two_ne_zero)]
    push_cast
    rfl
  game_trans mid using [h1, h2]

/-- Concrete per-parameter advantage reduction bound for `thresholdPRFWordRealGame` vs.
`thresholdPRFWordIdealGame` against `thresholdPRFToDDHWord`, given a per-group query budget `Q d`
whose per-query rerandomization error `(2 * Q d) / 2 ^ (n + |d|)` is bounded by `ε`. -/
theorem advantage_thresholdPRFWordRealGame_idealGame_le (setup : ℕ → PMF F.Desc)
    (parties : F.Desc → List ℕ) (threshold : F.Desc → ℕ) (corrupt : F.Desc → List ℕ)
    (A : ThresholdPRFWordAdversary F) (n : ℕ) (Q : F.Desc → ℕ) (ε : ℝ≥0)
    (hvalid : ∀ d ∈ (setup n).support,
      (corrupt d).length = threshold d ∧
      (∀ x ∈ corrupt d, (x : ZMod (F.order d)) ≠ 0) ∧
      ((corrupt d).map (Nat.cast : ℕ → ZMod (F.order d))).Nodup)
    (hQ : ∀ d ∈ (setup n).support, ∀ inp : ThresholdPRFWordInput F,
      inp.secParam = n → inp.groupParameters = d →
      inp.corruptShares.length = (corrupt d).length →
      (∀ c ∈ inp.corruptShares, c < F.order d) →
      inp.verificationKeys.length = (parties d).length →
      (∀ vk ∈ inp.verificationKeys, vk ∈ Set.range (F.encode d)) →
      ProbOracleComp.IsQueryBounded (A inp) (Q d))
    (hε : ∀ d ∈ (setup n).support, (2 * (Q d : ℝ≥0)) / 2 ^ (n + (F.encDesc d).length) ≤ ε) :
    Game.advantage
        (thresholdPRFWordRealGame F setup parties threshold corrupt A n)
        (thresholdPRFWordIdealGame F setup parties threshold corrupt A n) ≤
      Game.advantage
        (F.ddhRealGame setup (thresholdPRFToDDHWord F parties corrupt A) n)
        (F.ddhRandomGame setup (thresholdPRFToDDHWord F parties corrupt A) n) +
      (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
      2 / 2 ^ n + 2 * ε := by
  let D := thresholdPRFToDDHWord F parties corrupt A
  let exactReal : Game := (setup n).bind fun d =>
    (F.ddhRealTupleLaw d).bind fun (u, v, w) => exactRerandGameAt F parties corrupt A n d u v w
  let exactRand : Game := (setup n).bind fun d =>
    (F.ddhRandomTupleLaw d).bind fun (u, v, w) => exactRerandGameAt F parties corrupt A n d u v w
  have hreal_eq : thresholdPRFWordRealGame F setup parties threshold corrupt A n = exactReal :=
    PMF.bind_congr_on_support (setup n) _ _ fun d hd => by
      obtain ⟨hlen, hnz, hnodup⟩ := hvalid d hd
      exact (exactRerandGameAt_real_eq_of_len F parties corrupt A n d hlen hnz hnodup).symm
  have hsample (tupleLaw : (d : F.Desc) → PMF (F.Carrier d × F.Carrier d × F.Carrier d)) :
      Game.advantage
        ((setup n).bind fun d => (tupleLaw d).bind fun (u, v, w) => ProbComp.eval (D n d u v w))
        ((setup n).bind fun d => (tupleLaw d).bind fun (u, v, w) =>
          exactRerandGameAt F parties corrupt A n d u v w) ≤ 1 / 2 ^ n + ε := by
    peel_binds d t
    rcases t with ⟨u, v, w⟩
    refine (advantage_thresholdPRFToDDHWord_exactRerandGameAt_le F parties corrupt A n d u v w
      (Q d) (fun σ hσlen hσlt => hQ d d_mem _ rfl rfl hσlen hσlt
        (by simp [prepareAdvInput, buildVerificationKeys]) (fun vk hvk => by
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hvk
          exact ⟨_, rfl⟩))).trans (add_le_add_right (hε d d_mem) _)
  have hhop1 : Game.advantage exactReal (F.ddhRealGame setup D n) ≤ 1 / 2 ^ n + ε := by
    rw [Game.advantage_comm]
    simp only [PrimeOrderGroupFamily.ddhRealGame, Game.withSetup, ← F.ddhRealTupleLaw_bind_eq,
      pmf_norm]
    exact hsample F.ddhRealTupleLaw
  have hhop3 : Game.advantage (F.ddhRandomGame setup D n) exactRand ≤ 1 / 2 ^ n + ε := by
    simp only [PrimeOrderGroupFamily.ddhRandomGame, Game.withSetup, ← F.ddhRandomTupleLaw_bind_eq,
      pmf_norm]
    exact hsample F.ddhRandomTupleLaw
  have hhop4 : Game.advantage exactRand
      (thresholdPRFWordIdealGame F setup parties threshold corrupt A n) ≤
      (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
    dsimp only [exactRand, thresholdPRFWordIdealGame]
    simpa only [one_mul] using F.advantage_bind_le_mul_expected_inv_order (setup n) 1 _ _
      fun d hd => by
        obtain ⟨hlen, hnz, hnodup⟩ := hvalid d hd
        simpa only [one_div] using
          advantage_exactRerandGameAt_random_ideal_le F parties threshold corrupt A n d
            hlen hnz hnodup
  game_trans using [hreal_eq, hhop1, le_rfl, hhop3, hhop4]

private theorem exists_pow_le_mul_two_pow (deg : ℕ) : ∃ K : ℕ, ∀ L : ℕ, L ^ deg ≤ K * 2 ^ L := by
  have ht : Filter.Tendsto (fun L : ℕ => (L : ℝ) ^ deg / (2 : ℝ) ^ L) Filter.atTop (nhds 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt deg (by norm_num : (1 : ℝ) < 2)
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds one_pos))
  refine ⟨max 1 (L₀ ^ deg), fun L => ?_⟩
  by_cases hL : L₀ ≤ L
  · have hnat : L ^ deg ≤ 2 ^ L := by
      exact_mod_cast (div_le_one (by positivity)).mp (hL₀ L hL).le
    exact hnat.trans (Nat.le_mul_of_pos_left _ (lt_of_lt_of_le one_pos (le_max_left _ _)))
  · exact ((Nat.pow_le_pow_left (Nat.le_of_not_ge hL) deg).trans (le_max_right 1 _)).trans
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos L))

private theorem exists_query_poly_bound {parties corrupt : F.Desc → List ℕ}
    (hparties : ComputableInPolyTime parties F.encDesc (encList encNat))
    (hcorrupt : ComputableInPolyTime corrupt F.encDesc (encList encNat))
    {A : ThresholdPRFWordAdversary F} (hA : A.IsOraclePPT) :
    ∃ C deg : ℕ, ∀ (n : ℕ) (d : F.Desc) (inp : ThresholdPRFWordInput F),
      inp.secParam = n → inp.groupParameters = d →
      inp.corruptShares.length = (corrupt d).length →
      (∀ c ∈ inp.corruptShares, c < F.order d) →
      inp.verificationKeys.length = (parties d).length →
      (∀ vk ∈ inp.verificationKeys, vk ∈ Set.range (F.encode d)) →
      ProbOracleComp.IsQueryBounded (A inp) (C * (n + (F.encDesc d).length + 1) ^ deg) := by
  obtain ⟨cA, dA, hqA⟩ := hA.query_bounds
  obtain ⟨ce, ke, helem⟩ := F.exists_length_encode_le
  obtain ⟨co, ko, hord⟩ := F.computableInPolyTime_order.polyBounded_length.exists_le
  obtain ⟨cp, kp, hpart⟩ := hparties.polyBounded_length.exists_le
  obtain ⟨cc, kc, hcor⟩ := hcorrupt.polyBounded_length.exists_le
  obtain ⟨C, deg, hC⟩ := polynomiallyBounded_iff_le.mp (show PolynomiallyBounded (fun M : ℕ =>
      cA * (4 * M + 2 * (cc * (M + 1) ^ kc * (2 * (co * (M + 1) ^ ko) + 1)) +
        (cp * (M + 1) ^ kp * (2 * (ce * (M + 1) ^ ke) + 1)) + 10) ^ dA) by fun_prop)
  refine ⟨C, deg, fun n' d' inp hsec hgrp hσlen hσlt hvklen hvkrng => ?_⟩
  rcases inp with ⟨n, d, σ, vks⟩
  obtain rfl : n = n' := hsec
  obtain rfl : d = d' := hgrp
  set M := n + (F.encDesc d).length
  have hpow (k : ℕ) : ((F.encDesc d).length + 1) ^ k ≤ (M + 1) ^ k :=
    Nat.pow_le_pow_left (by omega) k
  have hσ_enc : (encList encNat σ).length ≤
      cc * (M + 1) ^ kc * (2 * (co * (M + 1) ^ ko) + 1) :=
    length_encList_le_mul encNat
      ((hσlen.le.trans ((length_le_length_encList encNat _).trans (hcor d))).trans
        (Nat.mul_le_mul_left _ (hpow kc)))
      fun c hc => ((length_encNat_mono (hσlt c hc).le).trans (hord d)).trans
        (Nat.mul_le_mul_left _ (hpow ko))
  have hvk_enc : (encList encBits vks).length ≤
      cp * (M + 1) ^ kp * (2 * (ce * (M + 1) ^ ke) + 1) :=
    length_encList_le_mul encBits
      ((hvklen.le.trans ((length_le_length_encList encNat _).trans (hpart d))).trans
        (Nat.mul_le_mul_left _ (hpow kp)))
      fun b hb => by
        obtain ⟨z, rfl⟩ := hvkrng b hb
        simpa only [encBits_apply] using (helem d z).trans (Nat.mul_le_mul_left _ (hpow ke))
  have hinp_len : (encThresholdPRFWordInput F ⟨n, d, σ, vks⟩).length + 1 ≤
      4 * M + 2 * (cc * (M + 1) ^ kc * (2 * (co * (M + 1) ^ ko) + 1)) +
        (cp * (M + 1) ^ kp * (2 * (ce * (M + 1) ^ ke) + 1)) + 10 := by
    enc_len [encThresholdPRFWordInput_apply, hσ_enc, hvk_enc]
  exact (hqA _).1.mono ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hinp_len _)).trans (hC M))

/-- **Asymptotic word-level ROM threshold DDH-PRF pseudorandomness step under `DDH`** (original
asymptotic formulation over `PrimeOrderGroupFamily` after [NaorPinkasReingold1999] and
[BonehShoup2023], Sections 10.11 & 22.5.2; DKG and Chaum–Pedersen DLEQ proofs on partial replies
remain tracked in `#5684` and `#5770`): for any prime-order group family satisfying `F.DDH setup`
and polynomial-time `parties` and `corrupt` schedules whose corrupted nodes are distinct, nonzero
modulo `F.order d`, and number `threshold d` on `setup n`, `thresholdPRFWordRealGame` and
`thresholdPRFWordIdealGame` are indistinguishable against all uniform strict oracle-PPT
adversaries. -/
theorem DDH.indistinguishable_thresholdPRFWord {setup : ℕ → PMF F.Desc} (hDDH : F.DDH setup)
    {parties corrupt : F.Desc → List ℕ} {threshold : F.Desc → ℕ}
    (hparties : ComputableInPolyTime parties F.encDesc (encList encNat))
    (hcorrupt : ComputableInPolyTime corrupt F.encDesc (encList encNat))
    (hvalid : ∀ n, ∀ d ∈ (setup n).support,
      (corrupt d).length = threshold d ∧
      (∀ x ∈ corrupt d, (x : ZMod (F.order d)) ≠ 0) ∧
      ((corrupt d).map (Nat.cast : ℕ → ZMod (F.order d))).Nodup) :
    Game.Indistinguishable
      (thresholdPRFWordRealGame F setup parties threshold corrupt)
      (thresholdPRFWordIdealGame F setup parties threshold corrupt)
      ThresholdPRFWordAdversary.IsOraclePPT := by
  intro A hA
  obtain ⟨C, deg, hQ⟩ := exists_query_poly_bound F hparties hcorrupt hA
  obtain ⟨K, hK⟩ := exists_pow_le_mul_two_pow deg
  have hD := hDDH _ (isPPT_thresholdPRFToDDHWord F hparties hcorrupt hA)
  have hinv := hDDH.negligible_expected_inv_order
  let ε (n : ℕ) : ℝ≥0 := ((4 * C * K * (n + 1) ^ deg : ℕ) : ℝ≥0) / 2 ^ n
  have hε_bound (n : ℕ) (d : F.Desc) :
      (2 * ((C * (n + (F.encDesc d).length + 1) ^ deg : ℕ) : ℝ≥0)) /
        2 ^ (n + (F.encDesc d).length) ≤ ε n := by
    set L := (F.encDesc d).length
    have hnum : 2 * (C * (n + L + 1) ^ deg) * 2 ^ n ≤
        4 * C * K * (n + 1) ^ deg * (2 ^ n * 2 ^ L) := by
      have hprod : (n + L + 1) ^ deg ≤ (n + 1) ^ deg * (L + 1) ^ deg := by
        rw [← Nat.mul_pow]
        exact Nat.pow_le_pow_left (by nlinarith) deg
      have hL : (L + 1) ^ deg ≤ 2 * K * 2 ^ L := by
        simpa [pow_succ', mul_left_comm, mul_assoc, mul_comm] using hK (L + 1)
      calc 2 * (C * (n + L + 1) ^ deg) * 2 ^ n
          ≤ 2 * (C * ((n + 1) ^ deg * (2 * K * 2 ^ L))) * 2 ^ n := by
            have hstep : (n + L + 1) ^ deg ≤ (n + 1) ^ deg * (2 * K * 2 ^ L) :=
              hprod.trans (by gcongr)
            gcongr
        _ = 4 * C * K * (n + 1) ^ deg * (2 ^ n * 2 ^ L) := by ring
    rw [pow_add, div_le_iff₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact_mod_cast hnum
  have hε_neg : Negligible ε := by
    simpa only [ε, div_eq_mul_inv, one_div, one_mul] using
      negligible_one_div_two_pow.polynomiallyBounded_mul
        (show PolynomiallyBounded (fun n => 4 * C * K * (n + 1) ^ deg) by fun_prop)
  negligible using fun n =>
    advantage_thresholdPRFWordRealGame_idealGame_le F setup parties threshold corrupt A n
      (fun d => C * (n + (F.encDesc d).length + 1) ^ deg) (ε n) (hvalid n)
      (fun d _ => hQ n d) (fun d _ => hε_bound n d)

end SecurityProof

/-! ### Checked boundary and non-vacuity witnesses -/

/-- Boundary check on `decodePartialQuery`: accepts canonical `encProd encNat encBits (i, x)` for
`i ∈ parties`, rejects `i ∉ parties`, and rejects malformed payloads (`[]` and non-canonical
trailing-zero encodings). -/
private example :
    decodePartialQuery [1, 2, 3] (encProd encNat encBits (2, [true, false])) =
      some (2, [true, false]) ∧
    decodePartialQuery [1, 2, 3] (encProd encNat encBits (4, [true, false])) = none ∧
    decodePartialQuery [1, 2, 3] [] = none ∧
    decodePartialQuery [1, 2, 3] (delimit [false, false] ++ [true]) = none := by
  decide

/-- Non-vacuity witness for the admitted class `ThresholdPRFWordAdversary.IsOraclePPT`: a concrete
input-reading adversary that forwards its setup word to `.hash`, issues a `.partialEval` query
with party node `1`, truncating replies to `F.elemLenBound inp.groupParameters`, and compares the
two replies. -/
private example (F : PrimeOrderGroupFamily) :
    let A : ThresholdPRFWordAdversary F := fun inp => do
      let cap := F.elemLenBound inp.groupParameters
      let tag := encNat (inp.corruptShares.headD 0)
      let h ← List.take cap <$> ProbOracleComp.query (.hash, tag)
      let p ← List.take cap <$> ProbOracleComp.query (.partialEval, encProd encNat encBits (1, tag))
      return decide (h == p && !inp.verificationKeys.isEmpty)
    A.IsOraclePPT := by
  intro A
  unfold ThresholdPRFWordAdversary.IsOraclePPT A
  have htag : ComputableInPolyTime
      (fun inp : ThresholdPRFWordInput F => encNat (inp.corruptShares.headD 0))
      (encThresholdPRFWordInput F) encBits :=
    ComputableInPolyTime.encoding_comp (by realize_ppt)
  have hcap : ComputableInPolyTime
      (fun inp : ThresholdPRFWordInput F => F.elemLenBound inp.groupParameters)
      (encThresholdPRFWordInput F) encUnary :=
    PrimeOrderGroupFamily.computableInPolyTime_elemLenBound (F := F) (by fun_prop)
  have hreq2 : ComputableInPolyTime
      (fun inp : ThresholdPRFWordInput F =>
        encProd encNat encBits (1, encNat (inp.corruptShares.headD 0)))
      (encThresholdPRFWordInput F) encBits :=
    ComputableInPolyTime.encoding_comp ((ComputableInPolyTime.const 1).prod htag)
  have hq1 := IsOraclePPTOn.query_take ThresholdPRFOp.hash htag hcap
  have hq2 := IsOraclePPTOn.query_take ThresholdPRFOp.partialEval
    (hreq2.comp (ComputableInPolyTime.fst (encThresholdPRFWordInput F) encBits))
    (hcap.comp (ComputableInPolyTime.fst (encThresholdPRFWordInput F) encBits))
  let second (inp : ThresholdPRFWordInput F) (h : List Bool) :
      FunctionOracleComp ThresholdPRFOp Bool :=
    (fun r => decide (h == r && !inp.verificationKeys.isEmpty)) <$>
      (List.take (F.elemLenBound inp.groupParameters) <$>
        ProbOracleComp.query (ThresholdPRFOp.partialEval,
          encProd encNat encBits (1, encNat (inp.corruptShares.headD 0))))
  have hstep2 : IsOraclePPTOn (encProd (encThresholdPRFWordInput F) encBits) encBool
      (fun pair => second pair.1 pair.2) :=
    (hq2.map_with (f := fun p r => decide (p.2 == r && !p.1.verificationKeys.isEmpty))
      (by realize_ppt)).congr fun ⟨_, _⟩ _ _ _ => rfl
  exact (hq1.bind_with (second := second) hstep2).congr fun inp _ _ _ => by
    simp [second, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map]

end Cslib.Crypto.Protocols.ThresholdPRF
