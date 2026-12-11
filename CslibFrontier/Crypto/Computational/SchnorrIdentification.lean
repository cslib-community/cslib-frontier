/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiscreteLog.Extract
public import CslibFrontier.Probability.BitString
public import CslibFrontier.Languages.Probabilistic.BitString
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.SchnorrIdentification
import CslibFrontier.Crypto.Computational.DiffieHellman
import CslibFrontier.Foundations.Data.BitString.Counter
import CslibFrontier.Foundations.Data.Nat.Bits
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits

/-!
# Schnorr identification and its rewinding discrete-logarithm reduction

Schnorr's identification scheme ([BonehShoup2023], Section 19.1) over a `PrimeOrderGroupFamily`:
the key is a description `d`, drawn from a setup law, a uniform secret `α` and the public key
`u = α • g`. An impersonator sees the description and the encoded public key and sends a
commitment word `t`; the verifier draws a uniform challenge word `c` of `k n` bits; the
impersonator answers with a word `z`. Challenges and responses are read as binary numbers modulo
the group order `q`, and the verifier accepts when `t` encodes `z • g - c • u`; on genuine group
elements this is Schnorr's check `z • g = t + c • u`.

Rewinding an impersonator gives a discrete-logarithm adversary, `SchnorrImpersonator.rewind`. It
runs the impersonator to its commitment, answers two independent uniform challenges from the same
state, and computes `(c - c')⁻¹ (z - z')` modulo `q` with `extractNat`, inverting by Fermat's little
theorem. For each security parameter, if `2 ^ k ≤ q` for every description the setup can produce,

  `ε ≤ 1 / 2 ^ k + √ε'`,

where `ε` is the impersonator's success probability and `ε'` the discrete-logarithm success
probability of the rewinding adversary (`succProbability_schnorrDirectGame_le_ideal`, the
bound (19.2) of [BonehShoup2023], Theorem 19.1). `schnorrDirectGame` draws the secret key with
`PMF.uniformOfFintype`, which a strict PPT machine cannot do, so this bound is an ideal-sampling
step. The rewinding adversary is uniform strict PPT whenever the impersonator is and `k` is
computable in polynomial time (`isPPTOn_rewind`).

Theorem 19.1 itself, for the native key generator `schnorrSigKeyGen`, is
`negligible_schnorrDirectProbGame` in `CslibFrontier.Crypto.Computational.SchnorrEavesdrop`. It
applies the discrete-logarithm assumption to the rewinding adversary through `isPPTOn_rewind`.

The impersonator may use fresh randomness in its second stage; its state is a word. Challenges
are bit strings because strict PPT machines sample them exactly; they cannot sample `ZMod q`
exactly, which matters for the honest prover and for simulation but not for this reduction.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.SchnorrImpersonator`: a two-stage word adversary.
* `Cslib.Crypto.PrimeOrderGroupFamily.SchnorrImpersonator.toImpersonator`: fixed-group
  `SigmaProtocol.Impersonator` view of a word impersonator.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrRecoverCommitBits`,
  `Cslib.Crypto.PrimeOrderGroupFamily.encodeSchnorrVerify`,
  `Cslib.Crypto.PrimeOrderGroupFamily.schnorrVerifyGame`: shared bit-encoded Schnorr
  commitment recovery, verification predicate, and challenge/response verifier continuation.
* `Cslib.Crypto.PrimeOrderGroupFamily.challengeEmbedding`: `m`-bit challenges as scalars modulo
  the group order, injective when `2 ^ m ≤ q`.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrWordSigma`,
  `Cslib.Crypto.PrimeOrderGroupFamily.schnorrWordExtract`: fixed-group word-commitment Schnorr
  Sigma protocol and its scalar extractor via `extractNat`.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrDirectGame`: draw `d ← setup n` and run fixed-group
  `SigmaProtocol.directAttack` on `schnorrWordSigma` with ideal key generator `schnorrKeyGen`.
* `Cslib.Crypto.PrimeOrderGroupFamily.SchnorrImpersonator.rewind`: the rewinding
  discrete-logarithm adversary.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrRecoverCommitBits_encode`,
  `Cslib.Crypto.PrimeOrderGroupFamily.encodeSchnorrVerify_encode`,
  `Cslib.Crypto.PrimeOrderGroupFamily.encodeSchnorrVerify_eq_true_iff`: canonical-key
  characterizations of `schnorrRecoverCommitBits` and `encodeSchnorrVerify`.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrWordSigma_accepts_iff`,
  `Cslib.Crypto.PrimeOrderGroupFamily.schnorrWordSigma_specialSoundness`: canonical acceptance
  characterization and special soundness of `schnorrWordSigma` via `schnorrWordExtract`.
* `Cslib.Crypto.PrimeOrderGroupFamily.directAttack_schnorrWordSigma_eq`: fixed-group equivalence
  between `directAttack` on `schnorrWordSigma` and `schnorrVerifyGame`.
* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_rewind`: the rewinding adversary is uniform strict
  PPT.

## Ideal-sampling step

* `Cslib.Crypto.PrimeOrderGroupFamily.succProbability_schnorrDirectGame_le_ideal`:
  `ε ≤ 1 / 2 ^ k + √ε'` at each security parameter, in the ideal-key game.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 19.1.
* [C.-P. Schnorr, *Efficient Signature Generation by Smart Cards*][Schnorr1991]
-/

@[expose] public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols

variable {F : PrimeOrderGroupFamily}

variable (F) in
/-- A uniform impersonator against Schnorr identification. Its first stage sees the security
parameter, the group description and the encoded public key, and returns a commitment word and a
state word; its second stage sees the security parameter, the state and the challenge word. -/
structure SchnorrImpersonator where
  /-- Commit, keeping a state word. -/
  commit : ℕ → F.Desc × List Bool → ProbComp (List Bool × List Bool)
  /-- Respond to a challenge word from the state word. -/
  respond : ℕ → List Bool × List Bool → ProbComp (List Bool)

/-- Both stages of an impersonator are uniform strict PPT in their whole inputs. -/
def SchnorrImpersonator.IsPPT (A : F.SchnorrImpersonator) : Prop :=
  IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) (encProd encBits encBits)
      (fun input => A.commit input.1 input.2) ∧
    IsPPTOn (encProd encUnary (encProd encBits encBits)) encBits
      (fun input => A.respond input.1 input.2)

/-- The fixed-group `SigmaProtocol.Impersonator` view of `A` at security parameter `n`, group
description `d`, and `m`-bit challenges: it receives `F.Carrier d` encoded as a word and
challenges as bit lists. -/
noncomputable def SchnorrImpersonator.toImpersonator (A : F.SchnorrImpersonator) (n : ℕ)
    (d : F.Desc) (m : ℕ) :
    SigmaProtocol.Impersonator (F.Carrier d) (List Bool) (BitString m) (List Bool) where
  State := List Bool
  commit u := ProbComp.eval (A.commit n (d, F.encode d u))
  respond s c := ProbComp.eval (A.respond n (s, List.ofFn c))

variable (F) in
/-- Bit-level Schnorr commitment recovery ([BonehShoup2023], Sections 19.1 and 19.2.1): given
`(d, pk, c, z)`, compute the encoded group element `z • g - c • pk`. -/
def schnorrRecoverCommitBits (input : F.Desc × List Bool × List Bool × List Bool) : List Bool :=
  let (d, pk, roOut, z) := input
  F.add (d, F.smul (d, ofBits z, F.encode d (F.generator d)),
    F.smul (d, F.order d - ofBits roOut % F.order d, pk))

/-- On an encoded public key `pk = F.encode d u`, `schnorrRecoverCommitBits` computes the encoding
of `z • g - roOut • u`. -/
@[simp] theorem schnorrRecoverCommitBits_encode (d : F.Desc) (u : F.Carrier d)
    (roOut z : List Bool) :
    F.schnorrRecoverCommitBits (d, F.encode d u, roOut, z) =
      F.encode d ((ofBits z : ZMod (F.order d)) • F.generator d -
        (ofBits roOut : ZMod (F.order d)) • u) := by
  simp only [schnorrRecoverCommitBits, F.smul_encode, F.add_encode, ZMod.natCast_sub_mod_eq_neg,
    neg_smul, ← sub_eq_add_neg]

variable (F) in
/-- Polynomial-time Schnorr verification on an encoded public key `pk`, commitment word `t`,
challenge word `c`, and response word `z`: compares `t` with the canonical commitment recovery
`schnorrRecoverCommitBits (d, pk, c, z)`. -/
def encodeSchnorrVerify (d : F.Desc) (pk t c z : List Bool) : Bool :=
  t == F.schnorrRecoverCommitBits (d, pk, c, z)

/-- On a canonical encoded public key `F.encode d u`, `encodeSchnorrVerify` agrees with the
algebraic Schnorr verification check `t = encode (z • g - c • u)`. -/
@[simp]
theorem encodeSchnorrVerify_encode (d : F.Desc) (u : F.Carrier d) (t c z : List Bool) :
    F.encodeSchnorrVerify d (F.encode d u) t c z =
      decide (t = F.encode d ((ofBits z : ZMod (F.order d)) • F.generator d -
        (ofBits c : ZMod (F.order d)) • u)) := by
  simp only [encodeSchnorrVerify, schnorrRecoverCommitBits_encode, beq_eq_decide]

/-- Under a canonical public key `F.encode d u`, `encodeSchnorrVerify` accepts if and only if `t`
equals the canonical encoding of `z • g - c • u`. -/
theorem encodeSchnorrVerify_eq_true_iff (d : F.Desc) (u : F.Carrier d) (t c z : List Bool) :
    F.encodeSchnorrVerify d (F.encode d u) t c z = true ↔
      t = F.encode d ((ofBits z : ZMod (F.order d)) • F.generator d -
        (ofBits c : ZMod (F.order d)) • u) := by
  simp only [encodeSchnorrVerify, schnorrRecoverCommitBits_encode, beq_iff_eq]

variable (F) in
/-- Shared Schnorr verifier continuation given group description `d`, encoded public key `pk`,
challenge length `m`, commitment stage `commit`, and response stage `respond`: run `commit`, sample
a uniform `m`-bit challenge `c`, run `respond`, and accept via `encodeSchnorrVerify`. -/
noncomputable def schnorrVerifyGame (d : F.Desc) (pk : List Bool) (m : ℕ)
    (commit : ProbComp (List Bool × List Bool))
    (respond : List Bool × List Bool → ProbComp (List Bool)) : Game := do
  let ts ← ProbComp.eval commit
  let c ← BitString.uniformList m
  let z ← ProbComp.eval (respond (ts.2, c))
  return F.encodeSchnorrVerify d pk ts.1 c z

/-! ### Bit challenges and the fixed-group word-commitment Schnorr Sigma protocol -/

variable (F) in
/-- When `2 ^ m ≤ F.order d`, `m`-bit challenges `BitString m` embed injectively into
`ZMod (F.order d)` via their binary values. -/
def challengeEmbedding (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d) :
    BitString m ↪ ZMod (F.order d) where
  toFun c := (ofBits (List.ofFn c) : ZMod (F.order d))
  inj' c c' h := by
    have hlt (c : BitString m) : ofBits (List.ofFn c) < F.order d :=
      (ofBits_lt_two_pow _).trans_le (by simpa using hm)
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hlt c), Nat.mod_eq_of_lt (hlt c')] at h
    exact List.ofFn_injective (ofBits_injective_of_length_eq (by simp) h)

variable (F) in
/-- Schnorr's Sigma protocol at a fixed group `d` with `m`-bit challenges and arbitrary word
commitments and responses, verified by `encodeSchnorrVerify` at a canonical public key. -/
noncomputable def schnorrWordSigma (d : F.Desc) (m : ℕ) :
    SigmaProtocol (ZMod (F.order d)) (F.Carrier d) (List Bool) (BitString m) (List Bool) where
  State := ZMod (F.order d)
  commit _ _ :=
    (PMF.uniformOfFintype (ZMod (F.order d))).map fun r => (F.encode d (r • F.generator d), r)
  respond x _ r c := ((r + (ofBits (List.ofFn c) : ZMod (F.order d)) * x).val).bits
  verify y t c z := F.encodeSchnorrVerify d (F.encode d y) t (List.ofFn c) z

/-- Acceptance of `schnorrWordSigma` recovers a canonical commitment for every response word. -/
theorem schnorrWordSigma_accepts_iff (d : F.Desc) {m : ℕ} (u : F.Carrier d) (t z : List Bool)
    (c : BitString m) :
    (F.schnorrWordSigma d m).Accepts u t c z ↔
      t = F.encode d ((ofBits z : ZMod (F.order d)) • F.generator d -
        (ofBits (List.ofFn c) : ZMod (F.order d)) • u) :=
  F.encodeSchnorrVerify_eq_true_iff d u t (List.ofFn c) z

variable (F) in
/-- Scalar extractor for `schnorrWordSigma`, computing `(c - c')⁻¹ (z - z')` modulo `F.order d`
via `extractNat`. It neither decodes the commitment nor assumes canonical responses. -/
def schnorrWordExtract (d : F.Desc) {m : ℕ} (_u : F.Carrier d) (_t : List Bool)
    (c : BitString m) (z : List Bool) (c' : BitString m) (z' : List Bool) :
    ZMod (F.order d) :=
  extractNat (F.order d) (ofBits (List.ofFn c)) (ofBits z) (ofBits (List.ofFn c')) (ofBits z')

/-- Special soundness of `schnorrWordSigma` for all word commitments and responses at group-valued
statements whenever `2 ^ m ≤ F.order d`. -/
theorem schnorrWordSigma_specialSoundness (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d) :
    (F.schnorrWordSigma d m).SpecialSoundness (fun x u => x • F.generator d = u)
      (F.schnorrWordExtract d) := by
  intro u t c z c' z' hc hz hz'
  rw [F.schnorrWordSigma_accepts_iff] at hz hz'
  have hcne : (ofBits (List.ofFn c) : ZMod (F.order d)) ≠ ofBits (List.ofFn c') :=
    (F.challengeEmbedding d hm).injective.ne hc
  simp only [schnorrWordExtract, extractNat_cast hcne, mul_smul]
  rw [sub_smul, sub_eq_sub_iff_sub_eq_sub.mp (F.encode_injective d (hz.symm.trans hz')),
    ← sub_smul, inv_smul_smul₀ (sub_ne_zero.mpr hcne)]

/-- At a fixed group `d`, `directAttack` on `schnorrWordSigma` with `schnorrKeyGen` draws a
uniform secret `α` and runs `schnorrVerifyGame` on `encode (α • g)`. -/
theorem directAttack_schnorrWordSigma_eq (d : F.Desc) (n m : ℕ) (A : F.SchnorrImpersonator) :
    (F.schnorrWordSigma d m).directAttack (SigmaProtocol.schnorrKeyGen (F.generator d))
        (A.toImpersonator n d m) =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        F.schnorrVerifyGame d (F.encode d (α • F.generator d)) m
          (A.commit n (d, F.encode d (α • F.generator d))) (A.respond n) := by
  simp only [SigmaProtocol.directAttack, schnorrWordSigma, SigmaProtocol.schnorrKeyGen,
    SchnorrImpersonator.toImpersonator, schnorrVerifyGame, BitString.uniformList, pmf_norm]

variable (F) in
/-- The direct impersonation attack on Schnorr identification ([BonehShoup2023], Attack
Game 18.1), with challenges of `k n` bits and an ideal key: draw `d ← setup n` and run the generic
fixed-group `SigmaProtocol.directAttack` on `schnorrWordSigma d (k n)` with key generator
`schnorrKeyGen (F.generator d)`. The secret key is drawn with `PMF.uniformOfFintype`, which a
strict PPT machine cannot do; the game with the native key generator `schnorrSigKeyGen` is
`schnorrDirectProbGame`. -/
noncomputable def schnorrDirectGame (setup : ℕ → PMF F.Desc) (k : ℕ → ℕ)
    (A : F.SchnorrImpersonator) (n : ℕ) : Game := do
  let d ← setup n
  (F.schnorrWordSigma d (k n)).directAttack (SigmaProtocol.schnorrKeyGen (F.generator d))
    (A.toImpersonator n d (k n))

/-- The rewinding discrete-logarithm adversary (proof of [BonehShoup2023], Theorem 19.1): run the
impersonator to its commitment, answer two independent uniform `k n`-bit challenges from the same
state, and output the extracted witness in binary. -/
noncomputable def SchnorrImpersonator.rewind (k : ℕ → ℕ) (A : F.SchnorrImpersonator) (n : ℕ)
    (input : F.Desc × List Bool) : ProbComp (List Bool) := do
  let ts ← A.commit n input
  let c ← BitString.sampleList (k n)
  let c' ← BitString.sampleList (k n)
  let z ← A.respond n (ts.2, c)
  let z' ← A.respond n (ts.2, c')
  return (extractNat (F.order input.1) (ofBits c) (ofBits z) (ofBits c') (ofBits z')).bits

/-! ### The exact bound -/

/-- At a fixed group `d`, the generic one-way game for the rewound fixed-group impersonator equals
the discrete-logarithm experiment for the word rewinding adversary `A.rewind k`. -/
private theorem oneWayGame_eq (d : F.Desc) (k : ℕ → ℕ) (A : F.SchnorrImpersonator) (n : ℕ) :
    SigmaProtocol.oneWayGame (SigmaProtocol.schnorrKeyGen (F.generator d))
        (fun α u => α • F.generator d = u)
        ((A.toImpersonator n d (k n)).rewind (F.schnorrWordExtract d)) =
      ProbComp.eval (dlExperiment (F.order d) (F.generator d)
        (F.discreteLogAdversary (A.rewind k) n d)) := by
  simp only [SigmaProtocol.oneWayGame, SigmaProtocol.schnorrKeyGen, dlExperiment,
    discreteLogAdversary, SigmaProtocol.Impersonator.rewind, SchnorrImpersonator.rewind,
    SchnorrImpersonator.toImpersonator, schnorrWordExtract, BitString.eval_sampleList,
    BitString.uniformList, ProbComp.eval_uniform, ofBits_bits,
    (F.smul_generator_injective d).eq_iff, pmf_norm]

/-- Ideal-sampling step toward [BonehShoup2023], Theorem 19.1, not the cited result: in the
ideal-key game `schnorrDirectGame`, at each security parameter where every possible group has at
least `2 ^ k n` elements, an impersonator's success probability is at most `1 / 2 ^ k n + √ε'`,
where `ε'` is the discrete-logarithm success probability of the rewinding adversary (the
bound (19.2)). The native-key bound is `succProbability_schnorrDirectProbGame_le`, and
Theorem 19.1 is `negligible_schnorrDirectProbGame`. -/
theorem succProbability_schnorrDirectGame_le_ideal (setup : ℕ → PMF F.Desc) (k : ℕ → ℕ)
    (A : F.SchnorrImpersonator) (n : ℕ) (hkq : ∀ d ∈ (setup n).support, 2 ^ k n ≤ F.order d) :
    (Game.succProbability (F.schnorrDirectGame setup k A n) : ℝ) ≤
      1 / 2 ^ k n + √(Game.succProbability (F.discreteLogGame setup (A.rewind k) n)) := by
  let g (d : F.Desc) : Game :=
    (F.schnorrWordSigma d (k n)).directAttack (SigmaProtocol.schnorrKeyGen (F.generator d))
      (A.toImpersonator n d (k n))
  let dl (d : F.Desc) : Game :=
    ProbComp.eval (dlExperiment (F.order d) (F.generator d)
      (F.discreteLogAdversary (A.rewind k) n d))
  have hpoint (d : F.Desc) (hd : d ∈ (setup n).support) :
      ((g d true).toReal : ℝ) ≤ 1 / 2 ^ k n + 1 * √(dl d true).toReal := by
    have h := SigmaProtocol.succProbability_directAttack_le
      ((F.schnorrWordSigma_specialSoundness d (hkq d hd)).specialSoundOn
        (SigmaProtocol.schnorrKeyGen (F.generator d)))
      (A.toImpersonator n d (k n))
    rw [oneWayGame_eq] at h
    simpa only [g, dl, Game.coe_succProbability, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, one_mul] using h
  have hsum {f : F.Desc → ℝ} (h0 : ∀ d, 0 ≤ f d) (h1 : ∀ d, f d ≤ 1) :
      Summable fun d => ((setup n) d).toReal * f d :=
    (Probability.PMF.summable_toReal (setup n)).of_nonneg_of_le
      (fun d => mul_nonneg ENNReal.toReal_nonneg (h0 d))
      (fun d => mul_le_of_le_one_right ENNReal.toReal_nonneg (h1 d))
  have hdl1 (d : F.Desc) : (dl d true).toReal ≤ 1 := by
    simpa only [Game.coe_succProbability, NNReal.coe_one] using
      NNReal.coe_le_coe.mpr (Game.succProbability_le_one (dl d))
  have hg1 (d : F.Desc) : (g d true).toReal ≤ 1 := by
    simpa only [Game.coe_succProbability, NNReal.coe_one] using
      NNReal.coe_le_coe.mpr (Game.succProbability_le_one (g d))
  have hjensen :
      ∑' d, ((setup n) d).toReal * √(dl d true).toReal ≤
        √(∑' d, ((setup n) d).toReal * (dl d true).toReal) := by
    have h := Probability.PMF.sq_tsum_le_tsum_sq (setup n) (g := fun d => √(dl d true).toReal)
      (fun _ => Real.sqrt_nonneg _) (fun d => Real.sqrt_le_one.mpr (hdl1 d))
    simp only [Real.sq_sqrt ENNReal.toReal_nonneg] at h
    exact Real.le_sqrt_of_sq_le h
  rw [Game.coe_succProbability, Game.coe_succProbability, F.discreteLogGame_eq]
  change (((setup n).bind g) true).toReal ≤ 1 / 2 ^ k n + √(((setup n).bind dl) true).toReal
  rw [Probability.PMF.bind_apply_toReal_tsum, Probability.PMF.bind_apply_toReal_tsum]
  calc ∑' d, ((setup n) d).toReal * (g d true).toReal
      ≤ 1 / 2 ^ k n + 1 * ∑' d, ((setup n) d).toReal * √(dl d true).toReal :=
        Probability.PMF.tsum_toReal_mul_le_affine_of_support (setup n)
          (hsum (fun _ => ENNReal.toReal_nonneg) hg1)
          (hsum (fun _ => Real.sqrt_nonneg _) fun d => Real.sqrt_le_one.mpr (hdl1 d)) hpoint
    _ ≤ 1 / 2 ^ k n + √(∑' d, ((setup n) d).toReal * (dl d true).toReal) := by
        rw [one_mul]
        gcongr

/-! ### Efficiency of the rewinding adversary -/

/-- **The rewinding adversary is uniform strict PPT** when the impersonator is and the challenge
length is computable in polynomial time. -/
theorem isPPTOn_rewind {k : ℕ → ℕ} (hk : ComputableInPolyTime k encUnary encUnary)
    {A : F.SchnorrImpersonator} (hA : A.IsPPT) :
    IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) encBits
      (fun input => A.rewind k input.1 input.2) := by
  have ⟨_, _⟩ := hA
  realize_ppt [SchnorrImpersonator.rewind]

end Cslib.Crypto.PrimeOrderGroupFamily
