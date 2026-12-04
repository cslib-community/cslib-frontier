/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BonehBoyenIBE.Scheme
public import CslibFrontier.Crypto.Computational.Pairing.Assumptions
import CslibFrontier.Computability.Interactive.Security.Oracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
import CslibFrontier.Computability.Probabilistic.Oracle.Substitution
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Computability.Probabilistic.QueryBounds
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.HiddenBit
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Game.Statistical
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.Nat.Bits
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.UniformNat.Support
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# Selective-ID Security of Word-Level `BB1` IBE under Decision BDH

This module proves that the word-level Boneh–Boyen (`BB1`) IBE scheme `bb1WordIBE` is selectively
secure (`IBESelectiveOn`) in the standard model under `PairingGroupFamily.DecisionBDH`. This is
the depth-`1` case of [BonehBoyen2011], Theorem 4.1 (Section 4.2), for the construction of
Section 4.1 there; the source states its Decision BDH assumption in Section 3.1.

## Relation to the source

The source's pairing is asymmetric, `e : G × Ĝ → Gt`. It publishes `v = e(g, ĝ)^{αβ}` and both
copies of `g₁` and `h`, and keeps `ĝ^{αβ}` as the master key. `bb1WordIBE` is that scheme with the
two source groups exchanged (`G₀` for `Ĝ`, `G₁` for `G`) and with `g₁₀` and `h₀` repeated in the
master secret key. The source defines the advantage of an IBE adversary as `|Pr[b = b'] - 1/2|`,
which is half of the two-world advantage of `privateIBEGameOn`: the factor `2` in
`advantage_bb1WordIBE_le_dbdh` is this change of convention, not a loss in the reduction.

The statement proved here differs from the source in the following ways.

1. **Depth `1` only:** the source proves Theorem 4.1 for an `ℓ`-level hierarchical scheme; this
   module treats one level.
2. **Identity `0` is allowed:** the source takes identities in `Z_p^*`; here an identity is any
   residue modulo `q = G₀.order d`, given as the canonical binary word of a natural number below
   `q` (`bb1IsValidId`).
3. **Deterministic group parameters:** the theorem fixes `PMF.pure (description n)` per security
   parameter rather than sampling group descriptions.
4. **Approximately uniform exponents:** the scheme and the reduction draw exponents with
   `sampleExp`, which is within `1 / 2 ^ n` of uniform. This adds the term `Q n / 2 ^ n` to the
   bound, the only term that is not in the source's.

Relative to the textbook presentation ([BonehShoup2023], Section 15.6.3.4, Construction 2 and
Theorem 15.7, pp. 651–652), which wraps the scheme in a key-derivation function and a symmetric
cipher (`E_BB`), encryption here masks a `GT` plaintext directly, as `m + s • e₁₂`. Theorem 15.7
and the registration of this result in the results inventory are open (#5739).

## Reduction overview

Given a uniform strict PPT selective adversary `A : SelectiveIBEAdversaryOf (List Bool)` and a
Decision BDH challenge `(d, u₀, u₁, v₀, w₁, z)` representing `(α • g₀, α • g₁, β • g₀, γ • g₁, z)`:

1. Sample a random challenge bit `bit ← {false, true}`, run `t ← A.target n`, and sample a masking
   exponent `δSim ← P.G₀.sampleExp n d`. If `!bb1IsValidId P d t.1`, set `guess := false`.
2. Program the public parameters as `g₁₀ = u₀`, `g₁₁ = u₁`, `h₀ = (-id*) • u₀ + δSim • g₀`,
   `h₁ = (-id*) • u₁ + δSim • g₁`, and `e₁₂ = e(v₀, u₁) = (α * β) • gT`.
3. Answer every valid extraction query `id ≠ id*` using `BinaryGcd.modInv` modulo `q`: setting
   `Δ = (id - id*)⁻¹` and `rTilde ← P.G₀.sampleExp n d`, return
   `((-δSim * Δ) • v₀ + rTilde • (id • g₁₀ + h₀), (-Δ) • v₀ + rTilde • g₀)`, which matches the
   honest extraction distribution at `r = -β * Δ + rTilde`. Queries equal to `id*` or malformed
   identities return `[]`, while logging whether `id*` was queried; since any game querying `id*`
   returns `false` regardless of subsequent replies, the final Boolean law is unchanged.
4. Form the challenge ciphertext `(m_bit + z, w₁, δSim • w₁)` and return `guess == bit`.

When `z = (α * β * γ) • gT`, `guess` matches the real selective-ID `BB1` security game
(`eval_privateIBEGameOn_toAdaptive`) up to `sampleExp` statistical error. When `z = δ_rand • gT` is
uniform in `GT`, `m_bit + z` is a one-time pad independent of `bit`, so the distinguisher outputs
`true` with probability `1 / 2`.

## Proof structure

The simulator, the experiment and the two adversary phases they share (the query phase, then the
challenge phase) are each defined once, with the exponent sampler as a parameter. With
`uniformExp` exponents the experiment is equal to the real Decision BDH experiment run on the
simulator, by the reparametrization `δ = δSim - id* * α` and `r = rTilde - β * Δ`. The instances
with `sampleExp` exponents, which are the scheme's experiment and `bb1ToDBDH`, are within
`(4 + Q₁ + Q₂) / 2 ^ n` and `(1 + Q₁ + Q₂) / 2 ^ n` of the `uniformExp` ones, for `Q₁` and `Q₂`
key queries in the two phases.

## Main definitions

* `Cslib.Crypto.FullDecodablePairingGroupFamily.bb1ToDBDH`: explicit uniform strict-PPT
  Decision BDH distinguisher reduced from a selective `BB1` adversary.

## Main results

* `Cslib.Crypto.FullDecodablePairingGroupFamily.isPPT_bb1ToDBDH`: uniform strict-PPT certificate
  for `bb1ToDBDH`.
* `Cslib.Crypto.FullDecodablePairingGroupFamily.advantage_bb1WordIBE_le_dbdh`: the two-world
  advantage is at most twice the `DecisionBDH` advantage of `bb1ToDBDH` plus `Q n / 2 ^ n`.
* `Cslib.Crypto.FullDecodablePairingGroupFamily.bb1WordIBE_ibeSelectiveOn`: asymptotic selective
  security (`IBESelectiveOn`) of `bb1WordIBE` under `P.DecisionBDH`.

## References

* [D. Boneh, X. Boyen, *Efficient Selective Identity-Based Encryption Without Random
  Oracles*][BonehBoyen2011], Section 4.1 (construction), Theorem 4.1 (Section 4.2) and
  Section 3.1 (Decision BDH).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 15.6.3.4 (Construction 2 and Theorem 15.7, pp. 651–652; related hybrid construction).
-/

public section

namespace Cslib.Crypto

open Probability Encryption Turing.MultiTapeTM
open scoped ENNReal NNReal

namespace FullDecodablePairingGroupFamily

/-! ### Simulator words, adversary phases, and the `DecisionBDH` distinguisher -/

private structure BB1SimCtx (P : PairingGroupFamily) where
  secParam : ℕ
  groupParameters : P.G₀.Desc
  idStarWord : List Bool
  leftZeroWord : List Bool
  rightZeroWord : List Bool
  deltaSim : ℕ

private enc_structure encBB1SimCtx (P : PairingGroupFamily) : BB1SimCtx P where
  secParam : encUnary,
  groupParameters : P.G₀.encDesc,
  idStarWord : encBits,
  leftZeroWord : encBits,
  rightZeroWord : encBits,
  deltaSim : encNat

/-- Simulated master public key constructed from DBDH elements `(u₀, u₁, v₀)`, target identity word
`idStarW`, and masking scalar `δSim`. -/
private def bb1SimMPK (P : PairingGroupFamily) (d : P.G₀.Desc)
    (u₀W u₁W v₀W idStarW : List Bool) (δSim : ℕ) : List Bool :=
  let q := P.G₀.order d
  let negIdStar := q - ofBits idStarW % q
  let g₀W := P.G₀.encode d (P.G₀.generator d)
  let g₁W := P.G₁.encode d (P.G₁.generator d)
  let h₀W := P.G₀.add (d, P.G₀.smul (d, negIdStar, u₀W), P.G₀.smul (d, δSim, g₀W))
  let h₁W := P.G₁.add (d, P.G₁.smul (d, negIdStar, u₁W), P.G₁.smul (d, δSim, g₁W))
  let e₁₂W := P.pairEncoded (d, v₀W, u₁W)
  bb1EncMPK (u₀W, u₁W, h₀W, h₁W, e₁₂W)

/-- The simulated identity key of `idW ≠ idStarW` with exponent `r`, computed without the master
secret: `((-δSim * Δ) • v₀ + r • (id • u₀ + h₀), (-Δ) • v₀ + r • g₀)` for `Δ = (id - id*)⁻¹` and
`h₀ = (-id*) • u₀ + δSim • g₀`. -/
private def bb1SimKeyWords (P : PairingGroupFamily) (d : P.G₀.Desc)
    (idStarW u₀W v₀W : List Bool) (δSim : ℕ) (idW : List Bool) (r : ℕ) : List Bool :=
  let q := P.G₀.order d
  let idNat := ofBits idW
  let negIdStar := q - ofBits idStarW % q
  let diffInv := BinaryGcd.modInv ((negIdStar + idNat) % q) q
  let negDeltaInv := q - (δSim % q * diffInv) % q
  let negInv := q - diffInv % q
  let g₀W := P.G₀.encode d (P.G₀.generator d)
  let h₀W := P.G₀.add (d, P.G₀.smul (d, negIdStar, u₀W), P.G₀.smul (d, δSim, g₀W))
  let idG₁₀PlusH₀ := P.G₀.add (d, P.G₀.smul (d, idNat, u₀W), h₀W)
  let d₀W := P.G₀.add (d, P.G₀.smul (d, negDeltaInv, v₀W), P.G₀.smul (d, r, idG₁₀PlusH₀))
  let d₁W := P.G₀.add (d, P.G₀.smul (d, negInv, v₀W), P.G₀.smul (d, r, g₀W))
  bb1EncSK (d₀W, d₁W)

/-- Simulated key extraction with the exponent drawn by `samp`: a query for `idStarW` or for a
non-canonical identity word is answered by `[]`. -/
private noncomputable def bb1SimKeyWith (P : PairingGroupFamily) (samp : ProbComp ℕ)
    (d : P.G₀.Desc) (idStarW u₀W v₀W : List Bool) (δSim : ℕ) (idW : List Bool) :
    ProbComp (List Bool) :=
  if bb1IsValidId P d idW && !(idW == idStarW) then do
    let r ← samp
    return bb1SimKeyWords P d idStarW u₀W v₀W δSim idW r
  else
    return []

/-- The simulated key oracle with exponents drawn by `samp`. Its state records whether `idStarW`
was queried. -/
private noncomputable def bb1SimKeyHandlerWith (P : PairingGroupFamily) (samp : ProbComp ℕ)
    (d : P.G₀.Desc) (idStarW u₀W v₀W : List Bool) (δSim : ℕ) :
    Unit × List Bool → StateT Bool ProbComp (List Bool) :=
  fun request queriedStar => do
    let skW ← bb1SimKeyWith P samp d idStarW u₀W v₀W δSim request.2
    return (skW, queriedStar || (request.2 == idStarW))

/-- Simulated key extraction of `bb1ToDBDH` in the context `ctx`, with `sampleExp` exponents. -/
private noncomputable def bb1SimKeyProb (P : PairingGroupFamily) (ctx : BB1SimCtx P)
    (idW : List Bool) : ProbComp (List Bool) :=
  bb1SimKeyWith P (P.G₀.sampleExp ctx.secParam ctx.groupParameters) ctx.groupParameters
    ctx.idStarWord ctx.leftZeroWord ctx.rightZeroWord ctx.deltaSim idW

/-- The simulated key oracle of `bb1ToDBDH` in the context `ctx`, with `sampleExp` exponents. -/
private noncomputable def bb1SimKeyHandler (P : PairingGroupFamily) (ctx : BB1SimCtx P) :
    Unit × List Bool → StateT Bool ProbComp (List Bool) :=
  bb1SimKeyHandlerWith P (P.G₀.sampleExp ctx.secParam ctx.groupParameters) ctx.groupParameters
    ctx.idStarWord ctx.leftZeroWord ctx.rightZeroWord ctx.deltaSim

/-- The simulated challenge ciphertext `(m + z, w₁, δSim • w₁)` for the plaintext word `mW`, from
the words of `z` and `w₁`. -/
private def bb1SimCT (P : PairingGroupFamily) (d : P.G₀.Desc) (zW w₁W : List Bool) (δSim : ℕ)
    (mW : List Bool) : List Bool :=
  bb1EncCT (P.GT.add (d, mW, zW), w₁W, P.G₁.smul (d, δSim, w₁W))

/-- The challenge phase of the selective-ID experiment against the key oracle `oracle`, from the
output `((m₀, m₁), state)` of `A.choose` and the oracle state `s` it left. If both plaintexts are
`GT` words, the one selected by `bit` is encrypted by `enc`, `A.guess` runs on the ciphertext, and
its guess is returned unless the final oracle state is `lost`; otherwise the result is `false`. -/
private noncomputable def bb1Challenge (P : FullDecodablePairingGroupFamily)
    (A : SelectiveIBEAdversaryOf (List Bool)) (n : ℕ) (d : P.G₀.Desc) {σ : Type}
    (oracle : Unit × List Bool → StateT σ ProbComp (List Bool)) (lost : σ → Bool)
    (enc : List Bool → ProbComp (List Bool)) (bit : Bool) :
    ((List Bool × List Bool) × List Bool) × σ → ProbComp Bool
  | (((m₀, m₁), state), s) =>
    if P.isElemT (d, m₀) && P.isElemT (d, m₁) then do
      let ctW ← enc (if bit then m₁ else m₀)
      let out₂ ← (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m)) oracle)
        (A.guess n state ctW)).run s
      return out₂.1 && !lost out₂.2
    else
      return false

/-- The query phase and the challenge phase of the selective-ID experiment: `A.choose` runs on
the saved state `st` and the master public key word `mpkW` against `oracle` started in `s₀`, and
`bb1Challenge` continues from its output. The real experiment and the simulator are both instances
of this definition; they differ in the oracle, in `lost` and in `enc`. -/
private noncomputable def bb1Phases (P : FullDecodablePairingGroupFamily)
    (A : SelectiveIBEAdversaryOf (List Bool)) (n : ℕ) (d : P.G₀.Desc) {σ : Type}
    (oracle : Unit × List Bool → StateT σ ProbComp (List Bool)) (s₀ : σ) (lost : σ → Bool)
    (enc : List Bool → ProbComp (List Bool)) (st mpkW : List Bool) (bit : Bool) :
    ProbComp Bool := do
  let out₁ ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m)) oracle)
    (A.choose n st mpkW)).run s₀
  P.bb1Challenge A n d oracle lost enc bit out₁

/-- The simulator once the target `t` and the masking exponent `δSim` are fixed, with key
exponents drawn by `samp`: it returns `false` on a non-canonical target identity and otherwise
runs `bb1Phases` on the simulated master public key, key oracle and challenge ciphertext. -/
private noncomputable def bb1SimRun (P : FullDecodablePairingGroupFamily) (samp : ProbComp ℕ)
    (A : SelectiveIBEAdversaryOf (List Bool)) (n : ℕ) (d : P.G₀.Desc)
    (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d) (w₁ : P.G₁.Carrier d)
    (z : P.GT.Carrier d) (bit : Bool) (t : List Bool × List Bool) (δSim : ℕ) : ProbComp Bool :=
  if !bb1IsValidId P.toPairingGroupFamily d t.1 then
    return false
  else
    let u₀W := P.G₀.encode d u₀
    let u₁W := P.G₁.encode d u₁
    let v₀W := P.G₀.encode d v₀
    P.bb1Phases A n d (bb1SimKeyHandlerWith P.toPairingGroupFamily samp d t.1 u₀W v₀W δSim) false
      (fun queriedStar => queriedStar)
      (fun mW => pure (bb1SimCT P.toPairingGroupFamily d (P.GT.encode d z) (P.G₁.encode d w₁)
        δSim mW))
      t.2 (bb1SimMPK P.toPairingGroupFamily d u₀W u₁W v₀W t.1 δSim) bit

/-- Core simulator with all exponents drawn by `samp`: the adversary's challenge guess (or `false`
on an inadmissible target or a key query for it) for a candidate bit `bit` and DBDH input
`(u₀, u₁, v₀, w₁, z)`. -/
private noncomputable def bb1SimCoreWith (P : FullDecodablePairingGroupFamily)
    (samp : ProbComp ℕ) (A : SelectiveIBEAdversaryOf (List Bool)) (n : ℕ) (d : P.G₀.Desc)
    (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d) (w₁ : P.G₁.Carrier d)
    (z : P.GT.Carrier d) (bit : Bool) : ProbComp Bool := do
  let t ← A.target n
  let δSim ← samp
  P.bb1SimRun samp A n d u₀ u₁ v₀ w₁ z bit t δSim

/-- The core simulator of `bb1ToDBDH`: `bb1SimCoreWith` with `sampleExp` exponents. -/
private noncomputable def bb1SimCore (P : FullDecodablePairingGroupFamily)
    (A : SelectiveIBEAdversaryOf (List Bool)) (n : ℕ) (d : P.G₀.Desc)
    (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d) (w₁ : P.G₁.Carrier d)
    (z : P.GT.Carrier d) (bit : Bool) : ProbComp Bool :=
  P.bb1SimCoreWith (P.G₀.sampleExp n d) A n d u₀ u₁ v₀ w₁ z bit

/-- Decision BDH distinguisher reduced from a selective `BB1` adversary `A`: samples a hidden bit
`bit`, runs `bb1SimCore`, and outputs `guess == bit`. -/
noncomputable def bb1ToDBDH (P : FullDecodablePairingGroupFamily)
    (A : SelectiveIBEAdversaryOf (List Bool)) : P.DBDHDistinguisher :=
  fun n d u₀ u₁ v₀ w₁ z => do
    let bit ← ProbComp.uniform Bool
    let guess ← P.bb1SimCore A n d u₀ u₁ v₀ w₁ z bit
    return guess == bit

/-! ### Uniform strict-PPT certificates for `bb1SimCore` and `bb1ToDBDH` -/

private theorem computableInPolyTime_bb1SimMPK (P : PairingGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {d : α → P.G₀.Desc} {u₀W u₁W v₀W idStarW : α → List Bool}
    {δSim : α → ℕ}
    (hd : ComputableInPolyTime d enc P.G₀.encDesc)
    (hu₀ : ComputableInPolyTime u₀W enc encBits) (hu₁ : ComputableInPolyTime u₁W enc encBits)
    (hv₀ : ComputableInPolyTime v₀W enc encBits) (hid : ComputableInPolyTime idStarW enc encBits)
    (hδ : ComputableInPolyTime δSim enc encNat) :
    ComputableInPolyTime
      (fun a => bb1SimMPK P (d a) (u₀W a) (u₁W a) (v₀W a) (idStarW a) (δSim a)) enc encBits := by
  unfold bb1SimMPK
  have hq := P.G₀.computableInPolyTime_order.comp hd
  have hneg := hq.binary_sub' ((Decoder.nat.computableInPolyTime.comp hid).binary_mod' hq)
  have hg₀ := P.G₀.computableInPolyTime_encode_generator hd
  have hg₁ := P.G₁.computableInPolyTime_encode_generator hd
  have hh₀ := P.G₀.computableInPolyTime_add_comp hd
    (P.G₀.computableInPolyTime_smul_comp hd hneg hu₀)
    (P.G₀.computableInPolyTime_smul_comp hd hδ hg₀)
  have hh₁ := P.G₁.computableInPolyTime_add.comp (hd.prod
    ((P.G₁.computableInPolyTime_smul.comp (hd.prod (hneg.prod hu₁))).prod
      (P.G₁.computableInPolyTime_smul.comp (hd.prod (hδ.prod hg₁)))))
  have he₁₂ := P.computableInPolyTime_pairEncoded.comp (hd.prod (hv₀.prod hu₁))
  exact (hu₀.prod (hu₁.prod (hh₀.prod (hh₁.prod he₁₂)))).of_enc_eq fun _ => encBits_apply _

private theorem computableInPolyTime_bb1SimKeyWords (P : PairingGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {d : α → P.G₀.Desc} {idStarW u₀W v₀W idW : α → List Bool}
    {δSim r : α → ℕ}
    (hd : ComputableInPolyTime d enc P.G₀.encDesc)
    (hidStar : ComputableInPolyTime idStarW enc encBits)
    (hu₀ : ComputableInPolyTime u₀W enc encBits) (hv₀ : ComputableInPolyTime v₀W enc encBits)
    (hδ : ComputableInPolyTime δSim enc encNat) (hid : ComputableInPolyTime idW enc encBits)
    (hr : ComputableInPolyTime r enc encNat) :
    ComputableInPolyTime (fun a =>
      bb1SimKeyWords P (d a) (idStarW a) (u₀W a) (v₀W a) (δSim a) (idW a) (r a)) enc encBits := by
  unfold bb1SimKeyWords
  have hq := P.G₀.computableInPolyTime_order.comp hd
  have hidN := Decoder.nat.computableInPolyTime.comp hid
  have hnegIdStar :=
    hq.binary_sub' ((Decoder.nat.computableInPolyTime.comp hidStar).binary_mod' hq)
  have hdiffInv := ((hnegIdStar.binary_add' hidN).binary_mod' hq).binary_modInv' hq
  have hnegDeltaInv := hq.binary_sub' (((hδ.binary_mod' hq).binary_mul' hdiffInv).binary_mod' hq)
  have hnegInv := hq.binary_sub' (hdiffInv.binary_mod' hq)
  have hg₀ := P.G₀.computableInPolyTime_encode_generator hd
  have hh₀ := P.G₀.computableInPolyTime_add_comp hd
    (P.G₀.computableInPolyTime_smul_comp hd hnegIdStar hu₀)
    (P.G₀.computableInPolyTime_smul_comp hd hδ hg₀)
  have hidH₀ := P.G₀.computableInPolyTime_add_comp hd
    (P.G₀.computableInPolyTime_smul_comp hd hidN hu₀) hh₀
  have hd₀ := P.G₀.computableInPolyTime_add_comp hd
    (P.G₀.computableInPolyTime_smul_comp hd hnegDeltaInv hv₀)
    (P.G₀.computableInPolyTime_smul_comp hd hr hidH₀)
  have hd₁ := P.G₀.computableInPolyTime_add_comp hd
    (P.G₀.computableInPolyTime_smul_comp hd hnegInv hv₀)
    (P.G₀.computableInPolyTime_smul_comp hd hr hg₀)
  exact (hd₀.prod hd₁).of_enc_eq fun _ => encBits_apply _

private theorem computableInPolyTime_bb1SimCT (P : PairingGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {d : α → P.G₀.Desc} {zW w₁W mW : α → List Bool} {δSim : α → ℕ}
    (hd : ComputableInPolyTime d enc P.G₀.encDesc)
    (hz : ComputableInPolyTime zW enc encBits) (hw₁ : ComputableInPolyTime w₁W enc encBits)
    (hδ : ComputableInPolyTime δSim enc encNat) (hm : ComputableInPolyTime mW enc encBits) :
    ComputableInPolyTime (fun a => bb1SimCT P (d a) (zW a) (w₁W a) (δSim a) (mW a)) enc
      encBits := by
  unfold bb1SimCT
  have hc₀ := P.GT.computableInPolyTime_add.comp (hd.prod (hm.prod hz))
  have hc₂ := P.G₁.computableInPolyTime_smul.comp (hd.prod (hδ.prod hw₁))
  exact (hc₀.prod (hw₁.prod hc₂)).of_enc_eq fun _ => encBits_apply _

private theorem isPPTOn_bb1SimKeyProb (P : PairingGroupFamily) :
    IsPPTOn (encProd (encBB1SimCtx P) encBits) encBits
      (fun x : BB1SimCtx P × List Bool => bb1SimKeyProb P x.1 x.2) := by
  let E := encProd (encBB1SimCtx P) encBits
  have hcond : ComputableInPolyTime (fun x : BB1SimCtx P × List Bool =>
      bb1IsValidId P x.1.groupParameters x.2 && !(x.2 == x.1.idStarWord)) E encBool :=
    ComputableInPolyTime.bool_and'
      (computableInPolyTime_bb1IsValidId P (by fun_prop) (by fun_prop))
      (ComputableInPolyTime.bool_not.comp
        ((by fun_prop : ComputableInPolyTime (fun x : _ => x.2) E encBits).beq
          (by fun_prop : ComputableInPolyTime (fun x : _ => x.1.idStarWord) E encBits)))
  exact IsPPTOn.cond hcond
    ((P.G₀.isPPTOn_sampleExp (by fun_prop) (by fun_prop)).bind_with
      (computableInPolyTime_bb1SimKeyWords P (by fun_prop) (by fun_prop) (by fun_prop)
        (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)).isPPTOn)
    (ComputableInPolyTime.const ([] : List Bool)).isPPTOn

private theorem isPPTOn_run_bb1SimKeyHandler {Caller : Type} {encIn : Caller ↪ List Bool}
    {α β : Type} {source : α ↪ List Bool} {output : β ↪ List Bool}
    (P : PairingGroupFamily)
    {toCtx : Caller → BB1SimCtx P}
    (htoCtx : ComputableInPolyTime toCtx encIn (encBB1SimCtx P))
    {prepare : Caller → α} (hprepare : ComputableInPolyTime prepare encIn source)
    {program : α → WordOracleComp Unit β} (hprogram : IsOraclePPTOn source output program)
    {init : Caller → Bool} (hinit : ComputableInPolyTime init encIn encBool) :
    IsPPTOn encIn (encProd output encBool) (fun c =>
      (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (bb1SimKeyHandler P (toCtx c)))
        (program (prepare c))).run (init c)) := by
  have hsim := isPPTOn_bb1SimKeyProb P
  obtain ⟨cK, dK, hlenK⟩ := hsim.length_le
  obtain ⟨cC, dC, hlenC⟩ := htoCtx.polyBounded_length.exists_le
  let EC := encHandlerCall encIn (encFinEnum Unit) encBool
  have hhandler : IsPPTOn EC (encProd encBits encBool)
      (fun call : Caller × (Unit × List Bool) × Bool =>
        bb1SimKeyHandler P (toCtx call.1) call.2.1 call.2.2) :=
    (hsim.preprocess ((htoCtx.comp' (ComputableInPolyTime.fst _ _)).prod
      (ComputableInPolyTime.snd _ _).fst'.snd')).bind_with
      ((ComputableInPolyTime.snd _ _).prod (ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.fst _ _).snd'.snd'
        ((ComputableInPolyTime.fst _ _).snd'.fst'.snd'.beq
          ((by fun_prop : ComputableInPolyTime BB1SimCtx.idStarWord (encBB1SimCtx P) encBits).comp'
            (htoCtx.comp' (ComputableInPolyTime.fst _ _).fst'))))).isPPTOn
  let resources (c : Caller) (req : List Bool) : ℕ :=
    cK * (2 * (cC * ((encIn c).length + 1) ^ dC) + 4 * req.length + 7) ^ dK
  have hresources : PolyBounded (fun pair => (encProd encIn encBits pair).length)
      (fun pair : Caller × List Bool => resources pair.1 pair.2) := by
    growth_poly [(ComputableInPolyTime.encoding_length encIn).comp
        (ComputableInPolyTime.fst encIn encBits),
      ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd encIn encBits)]
  have hrun := hprogram.run_interpret_preprocess_open_of_polyBounded (External := Empty)
    (handler := fun c req st => ProbOracleComp.sample (bb1SimKeyHandler P (toCtx c) req st))
    (initial := init) (resources := resources) hprepare hhandler.isOraclePPTOn hinit
    (fun _ _ => True) (fun _ => trivial) hresources fun c req st _ result hres => ?_
  · exact (hrun.congr fun _ _ _ _ => by rw [ProbOracleComp.sample_run_interpret]).isPPTOn
  · have hsupp := (ProbOracleComp.support_sample _).subset hres
    simp only [bb1SimKeyHandler, bb1SimKeyHandlerWith, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hsupp
    obtain ⟨skW, hskW, rfl⟩ := hsupp
    have hlen_arg :
        (encProd (encBB1SimCtx P) encBits (toCtx c, req.2)).length + 1 ≤
          2 * (cC * ((encIn c).length + 1) ^ dC) + 4 * req.2.length + 7 := by
      have hc := hlenC c
      rw [length_encProd, encBits_apply]
      dsimp only
      omega
    refine ⟨trivial, (hlenK (toCtx c, req.2) skW hskW).trans
      (Nat.mul_le_mul_left cK (Nat.pow_le_pow_left hlen_arg dK)), ?_⟩
    simp only [encBool_apply, List.length_singleton]
    exact Nat.le_add_right 1 _

private theorem isPPTOn_bb1SimCore_challenge (P : FullDecodablePairingGroupFamily)
    {A : SelectiveIBEAdversaryOf (List Bool)} (hA : A.IsPPT encBits)
    (hflat2 : ComputableInPolyTime
      (fun p : ((P.DBDHInput × Bool) × (List Bool × List Bool)) × ℕ =>
        (p.1.1.1.secParam, p.1.1.1.groupParameters, P.G₀.encode _ p.1.1.1.leftZero,
          P.G₁.encode _ p.1.1.1.leftOne, P.G₀.encode _ p.1.1.1.rightZero,
          P.G₁.encode _ p.1.1.1.thirdOne, P.GT.encode _ p.1.1.1.candidateTarget))
      (encProd (encProd (encProd P.encDBDHInput encBool) (encProd encBits encBits)) encNat)
      P.encWordDBDHInput)
    (hctx1 : ComputableInPolyTime
      (fun p : ((P.DBDHInput × Bool) × (List Bool × List Bool)) × ℕ =>
        (⟨p.1.1.1.secParam, p.1.1.1.groupParameters, p.1.2.1,
          P.G₀.encode _ p.1.1.1.leftZero, P.G₀.encode _ p.1.1.1.rightZero, p.2⟩ :
            BB1SimCtx P.toPairingGroupFamily))
      (encProd (encProd (encProd P.encDBDHInput encBool) (encProd encBits encBits)) encNat)
      (encBB1SimCtx P.toPairingGroupFamily)) :
    let E2 := encProd (encProd (encProd P.encDBDHInput encBool) (encProd encBits encBits)) encNat
    let E3 := encProd E2 (encProd (encChoiceOut encBits) encBool)
    IsPPTOn E3 encBool fun q =>
      P.bb1Challenge A q.1.1.1.1.secParam q.1.1.1.1.groupParameters
        (bb1SimKeyHandler P.toPairingGroupFamily
          ⟨q.1.1.1.1.secParam, q.1.1.1.1.groupParameters, q.1.1.2.1,
            P.G₀.encode _ q.1.1.1.1.leftZero, P.G₀.encode _ q.1.1.1.1.rightZero, q.1.2⟩)
        (fun queriedStar => queriedStar)
        (fun mW => pure (bb1SimCT P.toPairingGroupFamily q.1.1.1.1.groupParameters
          (P.GT.encode _ q.1.1.1.1.candidateTarget) (P.G₁.encode _ q.1.1.1.1.thirdOne) q.1.2 mW))
        q.1.1.1.2 q.2 := by
  let E0 := encProd P.encDBDHInput encBool
  let E2 := encProd (encProd E0 (encProd encBits encBits)) encNat
  let E3 := encProd E2 (encProd (encChoiceOut encBits) encBool)
  have hf3 : ComputableInPolyTime (fun q : _ => q.1) E3 E2 := by fun_prop
  have hflat3 := hflat2.comp hf3
  have hm₀ : ComputableInPolyTime (fun q : _ => q.2.1.1.1) E3 encBits := by fun_prop
  have hm₁ : ComputableInPolyTime (fun q : _ => q.2.1.1.2) E3 encBits := by fun_prop
  have hcond2 := ComputableInPolyTime.bool_and'
    (P.computableInPolyTime_isElemT_app hflat3.snd'.fst' hm₀)
    (P.computableInPolyTime_isElemT_app hflat3.snd'.fst' hm₁)
  refine IsPPTOn.cond hcond2 ?_ (ComputableInPolyTime.const false).isPPTOn
  have hbit : ComputableInPolyTime (fun q : _ => q.1.1.1.2) E3 encBool := by fun_prop
  have hct := computableInPolyTime_bb1SimCT P.toPairingGroupFamily hflat3.snd'.fst'
    hflat3.snd'.snd'.snd'.snd'.snd'.snd' hflat3.snd'.snd'.snd'.snd'.snd'.fst'
    (by fun_prop : ComputableInPolyTime (fun q : _ => q.1.2) E3 encNat) (hbit.ite hm₁ hm₀)
  refine hct.isPPTOn.bind_with ?_
  let E4 := encProd E3 encBits
  have hf4 : ComputableInPolyTime (fun r : _ => r.1) E4 E3 := by fun_prop
  have hprep2 : ComputableInPolyTime (fun r : _ => (r.1.1.1.1.1.secParam, r.1.2.1.2, r.2))
      E4 encGuessInput :=
    (hflat3.comp hf4).fst'.prod
      ((by fun_prop : ComputableInPolyTime (fun r : _ => r.1.2.1.2) E4 encBits).prod
        (by fun_prop : ComputableInPolyTime (fun r : _ => r.2) E4 encBits))
  let E5 := encProd E4 (encProd encBool encBool)
  exact (isPPTOn_run_bb1SimKeyHandler P.toPairingGroupFamily (hctx1.comp (hf3.comp hf4)) hprep2
    hA.guess (by fun_prop)).bind_with (ComputableInPolyTime.bool_and'
      (by fun_prop : ComputableInPolyTime (fun r : _ => r.2.1) E5 encBool)
      (ComputableInPolyTime.bool_not.comp
        (by fun_prop : ComputableInPolyTime (fun r : _ => r.2.2) E5 encBool))).isPPTOn

private theorem isPPTOn_bb1SimCore (P : FullDecodablePairingGroupFamily)
    {A : SelectiveIBEAdversaryOf (List Bool)} (hA : A.IsPPT encBits) :
    IsPPTOn (encProd P.encDBDHInput encBool) encBool (fun x =>
      P.bb1SimCore A x.1.secParam x.1.groupParameters x.1.leftZero x.1.leftOne x.1.rightZero
        x.1.thirdOne x.1.candidateTarget x.2) := by
  unfold bb1SimCore bb1SimCoreWith bb1SimRun bb1Phases
  let E0 := encProd P.encDBDHInput encBool
  have hflat : ComputableInPolyTime
      (fun x : P.DBDHInput × Bool =>
        (x.1.secParam, x.1.groupParameters, P.G₀.encode _ x.1.leftZero,
          P.G₁.encode _ x.1.leftOne, P.G₀.encode _ x.1.rightZero,
          P.G₁.encode _ x.1.thirdOne, P.GT.encode _ x.1.candidateTarget))
      E0 P.encWordDBDHInput :=
    ((ComputableInPolyTime.id' (encIn := P.encDBDHInput)).of_enc_eq fun y =>
      (P.encDBDHInput_apply y).symm).comp (ComputableInPolyTime.fst _ _)
  have hsec := hflat.fst'
  have hd := hflat.snd'.fst'
  refine (hA.target.preprocess hsec).bind_with <|
    (P.G₀.isPPTOn_sampleExp (hsec.comp (by fun_prop)) (hd.comp (by fun_prop))).bind_with ?_
  let E2 := encProd (encProd E0 (encProd encBits encBits)) encNat
  have hf2 : ComputableInPolyTime
      (fun p : ((P.DBDHInput × Bool) × (List Bool × List Bool)) × ℕ => p.1.1) E2 E0 := by
    fun_prop
  have hflat2 := hflat.comp hf2
  have hcond1 := ComputableInPolyTime.bool_not.comp
    (computableInPolyTime_bb1IsValidId P.toPairingGroupFamily hflat2.snd'.fst'
      (by fun_prop : ComputableInPolyTime (fun p : _ => p.1.2.1) E2 encBits))
  refine IsPPTOn.cond hcond1 (ComputableInPolyTime.const false).isPPTOn ?_
  have hidStar2 : ComputableInPolyTime (fun p : _ => p.1.2.1) E2 encBits := by fun_prop
  have hδ2 : ComputableInPolyTime (fun p : _ => p.2) E2 encNat := by fun_prop
  have hctx1 : ComputableInPolyTime
      (fun p : ((P.DBDHInput × Bool) × (List Bool × List Bool)) × ℕ =>
        (⟨p.1.1.1.secParam, p.1.1.1.groupParameters, p.1.2.1,
          P.G₀.encode _ p.1.1.1.leftZero, P.G₀.encode _ p.1.1.1.rightZero, p.2⟩ :
            BB1SimCtx P.toPairingGroupFamily))
      E2 (encBB1SimCtx P.toPairingGroupFamily) :=
    (encBB1SimCtx_mk_polyTime P.toPairingGroupFamily hflat2.fst' hflat2.snd'.fst'
      hidStar2 hflat2.snd'.snd'.fst' hflat2.snd'.snd'.snd'.snd'.fst' hδ2).of_enc_eq fun _ => rfl
  have hmpk1 := computableInPolyTime_bb1SimMPK P.toPairingGroupFamily hflat2.snd'.fst'
    hflat2.snd'.snd'.fst' hflat2.snd'.snd'.snd'.fst' hflat2.snd'.snd'.snd'.snd'.fst'
    hidStar2 hδ2
  have hprep1 : ComputableInPolyTime (fun p : _ => (p.1.1.1.secParam, p.1.2.2,
      bb1SimMPK P.toPairingGroupFamily p.1.1.1.groupParameters
        (P.G₀.encode _ p.1.1.1.leftZero) (P.G₁.encode _ p.1.1.1.leftOne)
        (P.G₀.encode _ p.1.1.1.rightZero) p.1.2.1 p.2))
      E2 (encProd encUnary (encProd encBits encBits)) :=
    hflat2.fst'.prod ((by fun_prop : ComputableInPolyTime (fun p : _ => p.1.2.2) E2 encBits).prod
      hmpk1)
  exact (isPPTOn_run_bb1SimKeyHandler P.toPairingGroupFamily hctx1 hprep1 hA.choose
    (ComputableInPolyTime.const false)).bind_with
    (isPPTOn_bb1SimCore_challenge P hA hflat2 hctx1)

/-- `bb1ToDBDH P A` is uniform strict PPT whenever `A` is a uniform strict PPT selective
adversary. -/
theorem isPPT_bb1ToDBDH (P : FullDecodablePairingGroupFamily)
    {A : SelectiveIBEAdversaryOf (List Bool)} (hA : A.IsPPT encBits) :
    (P.bb1ToDBDH A).IsPPT := by
  unfold PairingGroupFamily.DBDHDistinguisher.IsPPT bb1ToDBDH
  exact (isPPTOn_uniform_bool P.encDBDHInput).bind_with <|
    (P.isPPTOn_bb1SimCore hA).bind_with
      ((by fun_prop : ComputableInPolyTime (fun p : _ => p.2)
          (encProd (encProd P.encDBDHInput encBool) encBool) encBool).beq
        (by fun_prop : ComputableInPolyTime (fun p : _ => p.1.2)
          (encProd (encProd P.encDBDHInput encBool) encBool) encBool)).isPPTOn

/-! ### Algebraic equivalence of the simulator and key oracle -/

private theorem modInv_diff_cast (q idNat idStarNat : ℕ) [Fact q.Prime]
    (hne : (idNat : ZMod q) ≠ (idStarNat : ZMod q)) :
    (BinaryGcd.modInv ((q - idStarNat % q + idNat) % q) q : ZMod q) =
      ((idNat : ZMod q) - (idStarNat : ZMod q))⁻¹ := by
  have hpos : 0 < q := (Fact.out : q.Prime).pos
  have : NeZero q := ⟨hpos.ne'⟩
  set diffNat := (q - idStarNat % q + idNat) % q
  have hcast : (diffNat : ZMod q) = (idNat : ZMod q) - (idStarNat : ZMod q) := by
    rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_sub_mod_eq_neg, add_comm, sub_eq_add_neg]
  have hneZ : (diffNat : ZMod q) ≠ 0 := by rw [hcast]; exact sub_ne_zero.mpr hne
  have hndvd : ¬ q ∣ diffNat := fun hdvd => hneZ ((ZMod.natCast_eq_zero_iff diffNat q).mpr hdvd)
  have hcop : Nat.Coprime diffNat q := (Fact.out : q.Prime).coprime_iff_not_dvd.mpr hndvd |>.symm
  have hmul : ((diffNat : ZMod q) * (BinaryGcd.modInv diffNat q : ZMod q)) = 1 := by
    have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (BinaryGcd.mul_modInv_modEq_one hpos hcop)
    simpa only [Nat.cast_mul, Nat.cast_one] using hmod
  exact eq_inv_of_mul_eq_one_right (by rwa [← hcast])

private theorem bb1SimKey_algebra (P : PairingGroupFamily) (d : P.G₀.Desc)
    (α β δSim : ZMod (P.G₀.order d)) {idStarW idW : List Bool}
    (hidStar : bb1IsValidId P d idStarW = true) (hid : bb1IsValidId P d idW = true)
    (hne : idW ≠ idStarW) (rTilde : ZMod (P.G₀.order d)) :
    let q := P.G₀.order d
    let idNat := ofBits idW
    let idStarNat := ofBits idStarW
    let id := (idNat : ZMod q)
    let idStar := (idStarNat : ZMod q)
    let diffInv := BinaryGcd.modInv ((q - idStarNat % q + idNat) % q) q
    let negDeltaInv := q - (δSim.val % q * diffInv) % q
    let negInv := q - diffInv % q
    let g₀ := P.G₀.generator d
    let u₀ := α • g₀
    let v₀ := β • g₀
    let h₀ := (-idStar * α + δSim) • g₀
    let r := -(β * (id - idStar)⁻¹) + rTilde
    (negDeltaInv : ZMod q) • v₀ + rTilde • (id • u₀ + h₀) =
      (α * β) • g₀ + r • (id • u₀ + h₀) ∧
    (negInv : ZMod q) • v₀ + rTilde • g₀ = r • g₀ := by
  intro q idNat idStarNat id idStar diffInv negDeltaInv negInv g₀ u₀ v₀ h₀ r
  have hneZ : id ≠ idStar := fun heq => hne (ofBits_inj_of_bb1IsValidId hid hidStar heq)
  have hinv : (diffInv : ZMod q) = (id - idStar)⁻¹ := modInv_diff_cast q idNat idStarNat hneZ
  have hnd : (negDeltaInv : ZMod q) = -δSim * (id - idStar)⁻¹ := by
    simp only [negDeltaInv]
    rw [ZMod.natCast_sub_mod_eq_neg, Nat.cast_mul, ZMod.natCast_mod, ZMod.natCast_zmod_val, hinv,
      neg_mul]
  have hni : (negInv : ZMod q) = -(id - idStar)⁻¹ := by
    simp only [negInv]
    rw [ZMod.natCast_sub_mod_eq_neg, hinv]
  have hsub : id - idStar ≠ 0 := sub_ne_zero.mpr hneZ
  constructor
  · simp only [u₀, v₀, h₀, smul_smul, ← add_smul]
    congr 1
    rw [hnd]
    dsimp only [r]
    field_simp [hsub]
    ring
  · simp only [v₀, smul_smul, ← add_smul]
    congr 1
    rw [hni]
    dsimp only [r]
    ring
/-! ### Uniform-exponent key extraction and exact abort-on-challenge invariance -/

private theorem eval_bb1KeyGenWith_eq_simKeyWith (P : FullDecodablePairingGroupFamily)
    (d : P.G₀.Desc) (α β δSim : ZMod (P.G₀.order d)) {idStarW idW : List Bool}
    (hidStar : bb1IsValidId P.toPairingGroupFamily d idStarW = true) (hne : idW ≠ idStarW) :
    let u₀W := P.G₀.encode d (α • P.G₀.generator d)
    let v₀W := P.G₀.encode d (β • P.G₀.generator d)
    let h₀ := (-((ofBits idStarW : ZMod (P.G₀.order d)) * α) + δSim) • P.G₀.generator d
    let mskW := bb1EncMSK (P.G₀.encode d ((α * β) • P.G₀.generator d), u₀W, P.G₀.encode d h₀)
    ProbComp.eval (P.bb1KeyGenWith (P.G₀.uniformExp d) d mskW idW) =
      ProbComp.eval (bb1SimKeyWith P.toPairingGroupFamily (P.G₀.uniformExp d) d idStarW u₀W v₀W
        δSim.val idW) := by
  intro u₀W v₀W h₀ mskW
  by_cases hid : bb1IsValidId P.toPairingGroupFamily d idW = true
  · have hneBool : (idW == idStarW) = false := beq_false_of_ne hne
    simp only [bb1KeyGenWith, bb1KeyGenOk, bb1KeyGenWords, bb1SimKeyWith, bb1SimKeyWords, mskW,
      u₀W, v₀W, h₀, bb1DecMSK.decode_enc, hid, beq_self_eq_true,
      DecodablePairingGroupFamily.isElem₀_encode, Bool.and_self, hneBool, Bool.not_false,
      ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, P.G₀.bind_eval_uniformExp]
    set off : ZMod (P.G₀.order d) :=
      -(β * ((ofBits idW : ZMod (P.G₀.order d)) - (ofBits idStarW : ZMod (P.G₀.order d)))⁻¹)
    rw [← PMF.uniformOfFintype_bind_equiv (Equiv.addLeft off)]
    refine congrArg _ (funext fun rTilde => congrArg PMF.pure (congrArg bb1EncSK ?_))
    have halg := bb1SimKey_algebra P.toPairingGroupFamily d α β δSim hidStar hid hne rTilde
    have hidStarCast : ((P.G₀.order d - ofBits idStarW % P.G₀.order d : ℕ) :
        ZMod (P.G₀.order d)) = -(ofBits idStarW : ZMod (P.G₀.order d)) :=
      ZMod.natCast_sub_mod_eq_neg _ _
    have hh₀W : P.G₀.add (d, P.G₀.smul (d, P.G₀.order d - ofBits idStarW % P.G₀.order d, u₀W),
        P.G₀.smul (d, δSim.val, P.G₀.encode d (P.G₀.generator d))) = P.G₀.encode d h₀ := by
      simp only [u₀W, P.G₀.smul_encode, P.G₀.add_encode, hidStarCast, ZMod.natCast_zmod_val,
        smul_smul, ← add_smul, neg_mul, h₀]
    dsimp only [u₀W, h₀] at hh₀W
    rw [hh₀W]
    simp only [Equiv.coe_addLeft, off, P.G₀.smul_encode, P.G₀.add_encode,
      ZMod.natCast_zmod_val, neg_mul] at halg ⊢
    exact Prod.ext (congrArg (P.G₀.encode d) halg.1.symm) (congrArg (P.G₀.encode d) halg.2.symm)
  · have hfalse : bb1IsValidId P.toPairingGroupFamily d idW = false :=
      Bool.eq_false_iff.mpr hid
    simp [bb1KeyGenWith, bb1KeyGenOk, bb1SimKeyWith, hfalse]

private theorem eval_run_contains_eq_pure_false {γ : Type}
    {handler : Unit × List Bool → StateT (List (List Bool)) ProbComp (List Bool)}
    (hstep : ∀ q qs res, res ∈ (ProbComp.eval (handler q qs)).support → res.2 = q.2 :: qs)
    (prog : WordOracleComp Unit γ) (idStarW : List Bool) {queried : List (List Bool)}
    (hmem : queried.contains idStarW = true)
    (post : γ → Bool → PMF Bool) (hpost : ∀ x, post x true = PMF.pure false) :
    ((ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m)) handler)
      prog).run queried)).bind fun out => post out.1 (out.2.contains idStarW)) =
      PMF.pure false := by
  induction prog using OracleComp.induction generalizing queried with
  | pure x =>
    simp only [OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_pure, PMF.pure_bind,
      hmem, hpost x]
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind]
    rcases q with m | ⟨⟨⟩, qIdW⟩
    · simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
        ProbComp.eval_bind]
      dsimp only [OracleComp.sumHandler, StateT.lift, StateT.run]
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
      exact (congrArg _ (funext fun x => ih x hmem)).trans (PMF.bind_const _ _)
    · simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
        ProbComp.eval_bind, PMF.bind_bind]
      dsimp only [OracleComp.sumHandler]
      exact (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false)
        fun res hres => by
          rw [hstep ((), qIdW) queried res hres]
          exact ih res.1 (by simp only [List.contains_cons, hmem, Bool.or_true])).trans
        (PMF.bind_const _ _)

private theorem eval_run_bool_eq_pure_false {γ : Type}
    {handler : Unit × List Bool → StateT Bool ProbComp (List Bool)}
    (hstep : ∀ q res, res ∈ (ProbComp.eval (handler q true)).support → res.2 = true)
    (prog : WordOracleComp Unit γ)
    (post : γ → Bool → PMF Bool) (hpost : ∀ x, post x true = PMF.pure false) :
    ((ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m)) handler)
      prog).run true)).bind fun out => post out.1 out.2) = PMF.pure false := by
  induction prog using OracleComp.induction with
  | pure x =>
    simp only [OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_pure, PMF.pure_bind,
      hpost x]
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind]
    rcases q with m | ⟨⟨⟩, qIdW⟩
    · simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
        ProbComp.eval_bind]
      dsimp only [OracleComp.sumHandler, StateT.lift, StateT.run]
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
      exact (congrArg _ (funext fun x => ih x)).trans (PMF.bind_const _ _)
    · simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
        ProbComp.eval_bind, PMF.bind_bind]
      dsimp only [OracleComp.sumHandler]
      exact (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false)
        fun res hres => by rw [hstep _ res hres]; exact ih res.1).trans (PMF.bind_const _ _)

private theorem signingOracleOf_snd_eq {fn : List Bool → List Bool → ProbComp (List Bool)}
    (mskW : List Bool)
    (q : Unit × List Bool) (qs : List (List Bool)) (res : List Bool × List (List Bool))
    (hres : res ∈ (ProbComp.eval (SignatureScheme.signingOracleOf fn mskW q qs)).support) :
    res.2 = q.2 :: qs := by
  simp only [SignatureScheme.signingOracleOf, SignatureScheme.signingOracleOn, ↓reduceIte,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hres
  obtain ⟨_, _, rfl⟩ := hres
  rfl

private theorem bb1SimKeyHandlerWith_snd_true (P : PairingGroupFamily) (samp : ProbComp ℕ)
    (d : P.G₀.Desc) (idStarW u₀W v₀W : List Bool) (δSim : ℕ)
    (q : Unit × List Bool) (res : List Bool × Bool)
    (hres : res ∈
      (ProbComp.eval (bb1SimKeyHandlerWith P samp d idStarW u₀W v₀W δSim q true)).support) :
    res.2 = true := by
  simp only [bb1SimKeyHandlerWith, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Bool.true_or] at hres
  obtain ⟨_, _, rfl⟩ := hres
  rfl

private theorem eval_run_keyGen_hit_eq_simKey {γ : Type}
    (P : FullDecodablePairingGroupFamily) (d : P.G₀.Desc) (idStarW u₀W v₀W : List Bool)
    (δSim : ℕ) (mskW : List Bool)
    (cont : List Bool → WordOracleComp Unit γ) (queried : List (List Bool))
    (post : γ → Bool → PMF Bool) (hpost : ∀ x, post x true = PMF.pure false) :
    ((ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (SignatureScheme.signingOracleOf (P.bb1KeyGenWith (P.G₀.uniformExp d) d) mskW))
      (OracleComp.query (Sum.inr ((), idStarW)) >>= cont)).run queried)).bind
      fun out => post out.1 (out.2.contains idStarW)) =
    ((ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (bb1SimKeyHandlerWith P.toPairingGroupFamily (P.G₀.uniformExp d) d idStarW u₀W v₀W δSim))
      (OracleComp.query (Sum.inr ((), idStarW)) >>= cont)).run false)).bind
      fun out => post out.1 out.2) := by
  simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
    ProbComp.eval_bind, PMF.bind_bind]
  dsimp only [OracleComp.sumHandler, StateT.run]
  have hl : ((ProbComp.eval (SignatureScheme.signingOracleOf
      (P.bb1KeyGenWith (P.G₀.uniformExp d) d) mskW ((), idStarW) queried)).bind fun res =>
      (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (SignatureScheme.signingOracleOf (P.bb1KeyGenWith (P.G₀.uniformExp d) d) mskW))
        (cont res.1)).run res.2)).bind
        fun out => post out.1 (out.2.contains idStarW)) = PMF.pure false :=
    (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun res hres => by
      rw [signingOracleOf_snd_eq _ _ _ _ hres]
      exact eval_run_contains_eq_pure_false (signingOracleOf_snd_eq mskW) (cont res.1) idStarW
        (by simp) post hpost).trans (PMF.bind_const _ _)
  have hr : ((ProbComp.eval (bb1SimKeyHandlerWith P.toPairingGroupFamily (P.G₀.uniformExp d) d
      idStarW u₀W v₀W δSim ((), idStarW) false)).bind fun res =>
      (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (bb1SimKeyHandlerWith P.toPairingGroupFamily (P.G₀.uniformExp d) d idStarW u₀W v₀W
            δSim))
        (cont res.1)).run res.2)).bind
        fun out => post out.1 out.2) = PMF.pure false :=
    (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun res hres => by
      simp only [bb1SimKeyHandlerWith, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, beq_self_eq_true,
        Bool.false_or] at hres
      obtain ⟨skVal, _, hresEq⟩ := hres
      rw [hresEq]
      exact eval_run_bool_eq_pure_false
        (bb1SimKeyHandlerWith_snd_true P.toPairingGroupFamily _ d idStarW u₀W v₀W δSim)
        (cont skVal) post hpost).trans (PMF.bind_const _ _)
  exact hl.trans hr.symm

private theorem eval_run_keyGen_eq_simKey {γ : Type}
    (P : FullDecodablePairingGroupFamily) (d : P.G₀.Desc) (α β δSim : ZMod (P.G₀.order d))
    {idStarW : List Bool} (hidStar : bb1IsValidId P.toPairingGroupFamily d idStarW = true)
    (prog : WordOracleComp Unit γ) (queried : List (List Bool))
    (post : γ → Bool → PMF Bool) (hpost : ∀ x, post x true = PMF.pure false) :
    let u₀W := P.G₀.encode d (α • P.G₀.generator d)
    let v₀W := P.G₀.encode d (β • P.G₀.generator d)
    let h₀ := (-((ofBits idStarW : ZMod (P.G₀.order d)) * α) + δSim) • P.G₀.generator d
    let mskW := bb1EncMSK (P.G₀.encode d ((α * β) • P.G₀.generator d), u₀W, P.G₀.encode d h₀)
    ((ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (SignatureScheme.signingOracleOf (P.bb1KeyGenWith (P.G₀.uniformExp d) d) mskW))
      prog).run queried)).bind fun out => post out.1 (out.2.contains idStarW)) =
    ((ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (bb1SimKeyHandlerWith P.toPairingGroupFamily (P.G₀.uniformExp d) d idStarW u₀W v₀W
          δSim.val))
      prog).run (queried.contains idStarW))).bind fun out => post out.1 out.2) := by
  intro u₀W v₀W h₀ mskW
  induction prog using OracleComp.induction generalizing queried with
  | pure x =>
    simp only [OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_pure, PMF.pure_bind]
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind]
    rcases hcon : queried.contains idStarW with _ | _
    · rcases q with m | ⟨⟨⟩, qIdW⟩
      · simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
          ProbComp.eval_bind]
        dsimp only [OracleComp.sumHandler, StateT.lift, StateT.run]
        simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
        refine congrArg _ (funext fun x => ?_)
        have ihx := ih x queried
        dsimp only [StateT.run] at ihx
        rwa [hcon] at ihx
      · by_cases heq : qIdW = idStarW
        · subst heq
          exact eval_run_keyGen_hit_eq_simKey P d qIdW u₀W v₀W δSim.val mskW cont queried post
            hpost
        · have hneBool : (qIdW == idStarW) = false := beq_false_of_ne heq
          have hprob := P.eval_bb1KeyGenWith_eq_simKeyWith d α β δSim hidStar heq
          simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
            ProbComp.eval_bind]
          dsimp only [OracleComp.sumHandler, SignatureScheme.signingOracleOf,
            SignatureScheme.signingOracleOn, bb1SimKeyHandlerWith, StateT.run]
          simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, hneBool, Bool.false_or,
            PMF.bind_bind, PMF.pure_bind]
          rw [hprob]
          refine congrArg _ (funext fun skW => ?_)
          have hm : idStarW ∉ queried := by simpa using hcon
          have hcon' : (qIdW :: queried).contains idStarW = false := by
            simp [Ne.symm heq, hm]
          have ihs := ih skW (qIdW :: queried)
          dsimp only [StateT.run] at ihs
          rwa [hcon'] at ihs
    · rw [eval_run_contains_eq_pure_false (signingOracleOf_snd_eq mskW) _ idStarW hcon post hpost,
        eval_run_bool_eq_pure_false
          (bb1SimKeyHandlerWith_snd_true P.toPairingGroupFamily _ d idStarW u₀W v₀W δSim.val)
          _ post hpost]

/-! ### The uniform-exponent experiment is the real DBDH experiment on the simulator -/

private noncomputable def bb1WordGameOn (P : FullDecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) (A : SelectiveIBEAdversaryOf (List Bool))
    (bit : Bool) (n : ℕ) : Game :=
  ProbComp.eval (privateIBEGameOn (P.bb1Valid description) (P.bb1WordIBE description)
    A.toAdaptive.toPrivate bit n)

/-- The selective-ID experiment of `BB1` at group parameters `d` with all exponents drawn by
`samp`. A non-canonical target identity loses at once: no challenge is admissible for it. -/
private noncomputable def bb1GameWith (P : FullDecodablePairingGroupFamily) (samp : ProbComp ℕ)
    (d : P.G₀.Desc) (A : SelectiveIBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    ProbComp Bool := do
  let t ← A.target n
  if bb1IsValidId P.toPairingGroupFamily d t.1 then do
    let keys ← P.bb1SetupWith samp d
    P.bb1Phases A n d (SignatureScheme.signingOracleOf (P.bb1KeyGenWith samp d) keys.2) []
      (fun queried => queried.contains t.1) (P.bb1EncryptWith samp d keys.1 t.1) t.2 keys.1 bit
  else
    return false

private theorem bb1WordGameOn_eq_gameWith (P : FullDecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) (A : SelectiveIBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    P.bb1WordGameOn description A bit n =
      ProbComp.eval (P.bb1GameWith (P.G₀.sampleExp n (description n)) (description n) A bit n) := by
  dsimp only [bb1WordGameOn, bb1GameWith, bb1Phases]
  rw [Encryption.eval_privateIBEGameOn_toAdaptive]
  simp only [ProbComp.eval_bind, bb1WordIBE, bb1WordScheme, bb1Valid,
    beq_self_eq_true, Bool.true_and]
  refine congrArg _ (funext fun t => ?_)
  rcases ht : bb1IsValidId P.toPairingGroupFamily (description n) t.1 with _ | _
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
      PMF.bind_const]
  · simp only [Bool.true_and, ↓reduceIte, ProbComp.eval_bind]
    refine congrArg _ (funext fun keys => congrArg _ (funext fun out₁ => ?_))
    rcases out₁ with ⟨⟨⟨m₀, m₁⟩, state⟩, queried⟩
    simp only [bb1Challenge]
    split <;> rfl

private theorem bb1SetupWords_reparam (P : FullDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (idStarW : List Bool) (α β δSim : ZMod (P.G₀.order d)) :
    let δ := -((ofBits idStarW : ZMod (P.G₀.order d)) * α) + δSim
    let u₀W := P.G₀.encode d (α • P.G₀.generator d)
    let u₁W := P.G₁.encode d (α • P.G₁.generator d)
    let v₀W := P.G₀.encode d (β • P.G₀.generator d)
    let h₀ := δ • P.G₀.generator d
    P.bb1SetupWords d α.val β.val δ.val =
      (bb1SimMPK P.toPairingGroupFamily d u₀W u₁W v₀W idStarW δSim.val,
        bb1EncMSK (P.G₀.encode d ((α * β) • P.G₀.generator d), u₀W, P.G₀.encode d h₀)) := by
  intro δ u₀W u₁W v₀W h₀
  have hidCast : ((P.G₀.order d - ofBits idStarW % P.G₀.order d : ℕ) : ZMod (P.G₀.order d)) =
      -(ofBits idStarW : ZMod (P.G₀.order d)) := ZMod.natCast_sub_mod_eq_neg _ _
  have hh₀ : P.G₀.smul (d, δ.val, P.G₀.encode d (P.G₀.generator d)) = P.G₀.encode d h₀ := by
    simp only [P.G₀.smul_encode, ZMod.natCast_zmod_val, h₀]
  have hh₀' : P.G₀.add (d, P.G₀.smul (d, P.G₀.order d - ofBits idStarW % P.G₀.order d, u₀W),
      P.G₀.smul (d, δSim.val, P.G₀.encode d (P.G₀.generator d))) = P.G₀.encode d h₀ := by
    simp only [u₀W, P.G₀.smul_encode, P.G₀.add_encode, hidCast, ZMod.natCast_zmod_val, smul_smul,
      ← add_smul, neg_mul, h₀, δ]
  have hh₁' : P.G₁.add (d, P.G₁.smul (d, P.G₀.order d - ofBits idStarW % P.G₀.order d, u₁W),
      P.G₁.smul (d, δSim.val, P.G₁.encode d (P.G₁.generator d))) =
      P.G₁.smul (d, δ.val, P.G₁.encode d (P.G₁.generator d)) := by
    simp only [u₁W, P.G₁.smul_encode, P.G₁.add_encode, hidCast, ZMod.natCast_zmod_val, smul_smul,
      ← add_smul, neg_mul, δ]
  have he₁₂ : P.pairEncoded (d, P.G₀.smul (d, β.val, P.G₀.encode d (P.G₀.generator d)),
      P.G₁.smul (d, α.val, P.G₁.encode d (P.G₁.generator d))) = P.pairEncoded (d, v₀W, u₁W) := by
    simp only [u₁W, v₀W, P.G₀.smul_encode, P.G₁.smul_encode, ZMod.natCast_zmod_val]
  have hmsk₀ : P.G₀.smul (d, β.val, P.G₀.smul (d, α.val, P.G₀.encode d (P.G₀.generator d))) =
      P.G₀.encode d ((α * β) • P.G₀.generator d) := by
    simp only [P.G₀.smul_encode, ZMod.natCast_zmod_val, smul_smul, mul_comm]
  dsimp only [bb1SetupWords, bb1SimMPK]
  rw [hh₀, hh₀', hh₁', he₁₂, hmsk₀]
  simp only [u₀W, u₁W, v₀W, P.G₀.smul_encode, P.G₁.smul_encode, ZMod.natCast_zmod_val, h₀]

private theorem eval_bb1EncryptWith_simMPK (P : FullDecodablePairingGroupFamily) (d : P.G₀.Desc)
    {idStarW mW : List Bool} (ht : bb1IsValidId P.toPairingGroupFamily d idStarW = true)
    (hm : P.isElemT (d, mW) = true) (α β δSim : ZMod (P.G₀.order d)) :
    let u₀W := P.G₀.encode d (α • P.G₀.generator d)
    let u₁W := P.G₁.encode d (α • P.G₁.generator d)
    let v₀W := P.G₀.encode d (β • P.G₀.generator d)
    ProbComp.eval (P.bb1EncryptWith (P.G₀.uniformExp d) d
        (bb1SimMPK P.toPairingGroupFamily d u₀W u₁W v₀W idStarW δSim.val) idStarW mW) =
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun γ =>
        bb1SimCT P.toPairingGroupFamily d (P.GT.encode d ((α * β * γ) • P.GT.generator d))
          (P.G₁.encode d (γ • P.G₁.generator d)) δSim.val mW := by
  intro u₀W u₁W v₀W
  have hidCast : ((P.G₀.order d - ofBits idStarW % P.G₀.order d : ℕ) : ZMod (P.G₀.order d)) =
      -(ofBits idStarW : ZMod (P.G₀.order d)) := ZMod.natCast_sub_mod_eq_neg _ _
  simp only [bb1EncryptWith, bb1EncryptOk, bb1EncryptWords, bb1SimMPK, bb1SimCT,
    bb1DecMPK.decode_enc, ht, hm, beq_self_eq_true, u₀W, u₁W, v₀W, P.G₀.smul_encode,
    P.G₀.add_encode, P.G₁.smul_encode, P.G₁.add_encode, P.pairEncoded_encode,
    DecodablePairingGroupFamily.isElem₀_encode, isElem₁_encode, isElemT_encode, Bool.and_self,
    ↓reduceIte, ProbComp.eval_bind, P.G₀.bind_eval_uniformExp, ProbComp.eval_pure, PMF.map]
  refine congrArg _ (funext fun γ => congrArg PMF.pure (congrArg bb1EncCT ?_))
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [P.GT.smul_encode, ZMod.natCast_zmod_val, map_smul, LinearMap.smul_apply,
      P.pair_generator, smul_smul]
    congr 2; ring_nf
  · simp only [ZMod.natCast_zmod_val]
  · simp only [hidCast, ZMod.natCast_zmod_val, smul_smul, ← add_smul, neg_mul]
    congr 2; ring_nf

/-- Once the target identity has been queried, the simulated challenge phase returns `false`. -/
private theorem eval_bb1Challenge_simKey_true (P : FullDecodablePairingGroupFamily)
    (A : SelectiveIBEAdversaryOf (List Bool)) (n : ℕ) (d : P.G₀.Desc) (samp : ProbComp ℕ)
    (idStarW u₀W v₀W : List Bool) (δSim : ℕ) (enc : List Bool → ProbComp (List Bool))
    (bit : Bool) (c₁ : (List Bool × List Bool) × List Bool) :
    ProbComp.eval (P.bb1Challenge A n d
      (bb1SimKeyHandlerWith P.toPairingGroupFamily samp d idStarW u₀W v₀W δSim)
      (fun queriedStar => queriedStar) enc bit (c₁, true)) = PMF.pure false := by
  rcases c₁ with ⟨⟨m₀, m₁⟩, state⟩
  simp only [bb1Challenge]
  split
  · simp only [ProbComp.eval_bind, ProbComp.eval_pure]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false)
      fun ctW _ => ?_).trans (PMF.bind_const _ _)
    exact eval_run_bool_eq_pure_false
      (bb1SimKeyHandlerWith_snd_true P.toPairingGroupFamily samp d idStarW u₀W v₀W δSim) _
      (fun x b => PMF.pure (x && !b)) (fun _ => by simp)
  · rfl

/-- With uniform exponents and the reparametrized master keys, the challenge phase of the
experiment is the challenge phase of the simulator on a uniform third DBDH exponent `γ`. -/
private theorem eval_bb1Challenge_eq_sim (P : FullDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (A : SelectiveIBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ) (t : List Bool × List Bool)
    (ht : bb1IsValidId P.toPairingGroupFamily d t.1 = true)
    (α β δSim : ZMod (P.G₀.order d))
    (out₁ : ((List Bool × List Bool) × List Bool) × List (List Bool)) :
    let u₀W := P.G₀.encode d (α • P.G₀.generator d)
    let u₁W := P.G₁.encode d (α • P.G₁.generator d)
    let v₀W := P.G₀.encode d (β • P.G₀.generator d)
    let mpkW := bb1SimMPK P.toPairingGroupFamily d u₀W u₁W v₀W t.1 δSim.val
    let δ := -((ofBits t.1 : ZMod (P.G₀.order d)) * α) + δSim
    let mskW := bb1EncMSK
      (P.G₀.encode d ((α * β) • P.G₀.generator d), u₀W, P.G₀.encode d (δ • P.G₀.generator d))
    ProbComp.eval (P.bb1Challenge A n d
      (SignatureScheme.signingOracleOf (P.bb1KeyGenWith (P.G₀.uniformExp d) d) mskW)
      (fun queried => queried.contains t.1) (P.bb1EncryptWith (P.G₀.uniformExp d) d mpkW t.1)
      bit out₁) =
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun γ =>
      ProbComp.eval (P.bb1Challenge A n d
        (bb1SimKeyHandlerWith P.toPairingGroupFamily (P.G₀.uniformExp d) d t.1 u₀W v₀W δSim.val)
        (fun queriedStar => queriedStar)
        (fun mW => pure (bb1SimCT P.toPairingGroupFamily d
          (P.GT.encode d ((α * β * γ) • P.GT.generator d)) (P.G₁.encode d (γ • P.G₁.generator d))
          δSim.val mW))
        bit (out₁.1, out₁.2.contains t.1)) := by
  intro u₀W u₁W v₀W mpkW δ mskW
  rcases out₁ with ⟨⟨⟨m₀, m₁⟩, state⟩, queried⟩
  simp only [bb1Challenge]
  split
  · rename_i hm
    simp only [Bool.and_eq_true] at hm
    have hm' : P.isElemT (d, if bit then m₁ else m₀) = true := by cases bit <;> simp [hm]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    rw [eval_bb1EncryptWith_simMPK P d ht hm' α β δSim]
    simp only [PMF.map, Function.comp_apply, PMF.bind_bind, PMF.pure_bind]
    refine congrArg _ (funext fun γ => ?_)
    exact eval_run_keyGen_eq_simKey P d α β δSim ht
      (A.guess n state _) queried (fun x b => PMF.pure (x && !b)) (fun _ => by simp)
  · simp only [ProbComp.eval_pure, PMF.bind_const]

/-- With uniform exponents and the reparametrized master keys, the two adversary phases of the
experiment are those of the simulator on a uniform third DBDH exponent `γ`. -/
private theorem eval_bb1Phases_eq_sim (P : FullDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (A : SelectiveIBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ) (t : List Bool × List Bool)
    (ht : bb1IsValidId P.toPairingGroupFamily d t.1 = true)
    (α β δSim : ZMod (P.G₀.order d)) :
    let u₀W := P.G₀.encode d (α • P.G₀.generator d)
    let u₁W := P.G₁.encode d (α • P.G₁.generator d)
    let v₀W := P.G₀.encode d (β • P.G₀.generator d)
    let mpkW := bb1SimMPK P.toPairingGroupFamily d u₀W u₁W v₀W t.1 δSim.val
    let δ := -((ofBits t.1 : ZMod (P.G₀.order d)) * α) + δSim
    let mskW := bb1EncMSK
      (P.G₀.encode d ((α * β) • P.G₀.generator d), u₀W, P.G₀.encode d (δ • P.G₀.generator d))
    ProbComp.eval (P.bb1Phases A n d
      (SignatureScheme.signingOracleOf (P.bb1KeyGenWith (P.G₀.uniformExp d) d) mskW) []
      (fun queried => queried.contains t.1) (P.bb1EncryptWith (P.G₀.uniformExp d) d mpkW t.1)
      t.2 mpkW bit) =
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun γ =>
      ProbComp.eval (P.bb1Phases A n d
        (bb1SimKeyHandlerWith P.toPairingGroupFamily (P.G₀.uniformExp d) d t.1 u₀W v₀W δSim.val)
        false (fun queriedStar => queriedStar)
        (fun mW => pure (bb1SimCT P.toPairingGroupFamily d
          (P.GT.encode d ((α * β * γ) • P.GT.generator d)) (P.G₁.encode d (γ • P.G₁.generator d))
          δSim.val mW))
        t.2 mpkW bit) := by
  intro u₀W u₁W v₀W mpkW δ mskW
  simp only [bb1Phases, ProbComp.eval_bind]
  rw [PMF.bind_comm]
  have hchoose := eval_run_keyGen_eq_simKey P d α β δSim ht (A.choose n t.2 mpkW) []
    (fun c₁ b₁ => (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun γ =>
      ProbComp.eval (P.bb1Challenge A n d
        (bb1SimKeyHandlerWith P.toPairingGroupFamily (P.G₀.uniformExp d) d t.1 u₀W v₀W δSim.val)
        (fun queriedStar => queriedStar)
        (fun mW => pure (bb1SimCT P.toPairingGroupFamily d
          (P.GT.encode d ((α * β * γ) • P.GT.generator d)) (P.G₁.encode d (γ • P.G₁.generator d))
          δSim.val mW))
        bit (c₁, b₁)))
    (fun c₁ => by simp only [eval_bb1Challenge_simKey_true, PMF.bind_const])
  refine Eq.trans (congrArg _ (funext fun out₁ => ?_))
    (by simpa only [List.contains_nil] using hchoose)
  exact eval_bb1Challenge_eq_sim P d A bit n t ht α β δSim out₁

private theorem eval_bb1GameWith_uniformExp (P : FullDecodablePairingGroupFamily)
    (d : P.G₀.Desc) (A : SelectiveIBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    ProbComp.eval (P.bb1GameWith (P.G₀.uniformExp d) d A bit n) =
      ProbComp.eval (dbdhRealExperiment (P.G₀.order d) (P.G₀.generator d) (P.G₁.generator d)
        (P.GT.generator d) fun u₀ u₁ v₀ w₁ z =>
          P.bb1SimCoreWith (P.G₀.uniformExp d) A n d u₀ u₁ v₀ w₁ z bit) := by
  rw [eval_dbdhRealExperiment]
  simp only [bb1GameWith, bb1SimCoreWith, bb1SimRun, ProbComp.eval_bind,
    P.G₀.bind_eval_uniformExp]
  simp_rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (P.G₀.order d))) (ProbComp.eval (A.target n))]
  refine congrArg _ (funext fun t => ?_)
  rcases ht : bb1IsValidId P.toPairingGroupFamily d t.1 with _ | _
  · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
      PMF.bind_const]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bb1SetupWith, ProbComp.eval_bind,
      P.G₀.bind_eval_uniformExp, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    refine congrArg _ (funext fun α => congrArg _ (funext fun β => ?_))
    rw [← PMF.uniformOfFintype_bind_equiv
      (Equiv.addLeft (-((ofBits t.1 : ZMod (P.G₀.order d)) * α)))]
    simp only [Equiv.coe_addLeft]
    refine Eq.trans (congrArg _ (funext fun δSim => ?_)) (PMF.bind_comm _ _ _)
    rw [P.bb1SetupWords_reparam d t.1 α β δSim]
    exact P.eval_bb1Phases_eq_sim d A bit n t ht α β δSim

/-! ### Statistical `CloseTo` hops from `sampleExp` to `uniformExp` exponents -/

/-- A guarded one-exponent algorithm is within `1 / 2 ^ n` under `sampleExp n d` of what it is
under `uniformExp d`, provided its accepted outputs depend only on the residue of the exponent. -/
private theorem closeTo_ite_bind_sampleExp_uniformExp {β : Type} (F : PrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (ok : Bool) (words : ℕ → β) (rejected : β)
    (hwords : ok = true → ∀ r, words r = words (r : ZMod (F.order d)).val) :
    CloseTo
      (ProbComp.eval (if ok then do let r ← F.sampleExp n d; return words r else return rejected))
      (ProbComp.eval (if ok then do let r ← F.uniformExp d; return words r else return rejected))
      (1 / 2 ^ n : ℝ≥0∞) := by
  split
  · rename_i hok
    simp only [ProbComp.eval_bind, ProbComp.eval_pure]
    exact F.closeTo_bind_sampleExp_uniformExp n d _ fun r => congrArg PMF.pure (hwords hok r)
  · exact (CloseTo.refl _).mono bot_le

private theorem bb1SetupWords_congr (P : FullDecodablePairingGroupFamily) (d : P.G₀.Desc)
    {α α' β β' δ δ' : ℕ} (hα : (α : ZMod (P.G₀.order d)) = α')
    (hβ : (β : ZMod (P.G₀.order d)) = β') (hδ : (δ : ZMod (P.G₀.order d)) = δ') :
    P.bb1SetupWords d α β δ = P.bb1SetupWords d α' β' δ' := by
  simp only [bb1SetupWords, P.G₀.smul_encode, P.G₁.smul_encode, hα, hβ, hδ]

private theorem closeTo_bb1SetupWith (P : FullDecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) :
    CloseTo (ProbComp.eval (P.bb1SetupWith (P.G₀.sampleExp n d) d))
      (ProbComp.eval (P.bb1SetupWith (P.G₀.uniformExp d) d))
      ((3 : ℕ) * (1 / 2 ^ n : ℝ≥0∞)) := by
  have hcast (r : ℕ) : (r : ZMod (P.G₀.order d)) = ((r : ZMod (P.G₀.order d)).val : ℕ) :=
    (ZMod.natCast_zmod_val _).symm
  simp only [bb1SetupWith, ProbComp.eval_bind, ProbComp.eval_pure]
  have h₃ (α β : ℕ) := P.G₀.closeTo_bind_sampleExp_uniformExp n d
    (fun δ => PMF.pure (P.bb1SetupWords d α β δ))
    fun δ => congrArg PMF.pure (P.bb1SetupWords_congr d rfl rfl (hcast δ))
  have h₂ (α : ℕ) := (P.G₀.closeTo_bind_sampleExp_uniformExp n d
    (fun β => (ProbComp.eval (P.G₀.sampleExp n d)).bind fun δ =>
      PMF.pure (P.bb1SetupWords d α β δ))
    fun β => congrArg _ (funext fun δ =>
      congrArg PMF.pure (P.bb1SetupWords_congr d rfl (hcast β) rfl))).trans
    (CloseTo.bind_right _ fun β _ => h₃ α β)
  have h₁ := (P.G₀.closeTo_bind_sampleExp_uniformExp n d
    (fun α => (ProbComp.eval (P.G₀.sampleExp n d)).bind fun β =>
      (ProbComp.eval (P.G₀.sampleExp n d)).bind fun δ => PMF.pure (P.bb1SetupWords d α β δ))
    fun α => congrArg _ (funext fun β => congrArg _ (funext fun δ =>
      congrArg PMF.pure (P.bb1SetupWords_congr d (hcast α) rfl rfl)))).trans
    (CloseTo.bind_right _ fun α _ => h₂ α)
  refine h₁.mono (le_of_eq ?_)
  push_cast
  ring

private theorem bb1KeyGenWords_val_cast (P : FullDecodablePairingGroupFamily) (d : P.G₀.Desc)
    {mskW idW : List Bool} (hok : P.bb1KeyGenOk d mskW idW = true) (r : ℕ) :
    P.bb1KeyGenWords d mskW idW r =
      P.bb1KeyGenWords d mskW idW (r : ZMod (P.G₀.order d)).val := by
  unfold bb1KeyGenOk at hok
  unfold bb1KeyGenWords
  generalize bb1DecMSK.decode mskW = decoded at hok ⊢
  rcases decoded with ⟨msk₀W, g₁₀W, h₀W⟩
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨_, hg₁₀⟩, hh₀⟩ := hok
  obtain ⟨g₁₀, rfl⟩ := P.exists_encode_of_isElem₀ hg₁₀
  obtain ⟨h₀, rfl⟩ := P.exists_encode_of_isElem₀ hh₀
  simp only [P.G₀.smul_encode, P.G₀.add_encode, ZMod.natCast_zmod_val]

private theorem closeTo_bb1KeyGenWith (P : FullDecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (mskW idW : List Bool) :
    CloseTo (ProbComp.eval (P.bb1KeyGenWith (P.G₀.sampleExp n d) d mskW idW))
      (ProbComp.eval (P.bb1KeyGenWith (P.G₀.uniformExp d) d mskW idW)) (1 / 2 ^ n : ℝ≥0∞) :=
  closeTo_ite_bind_sampleExp_uniformExp P.G₀ n d _ _ _ fun hok r =>
    P.bb1KeyGenWords_val_cast d hok r

/-- On accepted inputs, the ciphertext consists of the words of the group elements it names. -/
private theorem bb1EncryptWords_eq_of_ok (P : FullDecodablePairingGroupFamily) (d : P.G₀.Desc)
    {mpkW idW mW : List Bool} (hok : P.bb1EncryptOk d mpkW idW mW = true) :
    ∃ (m e₁₂ : P.GT.Carrier d) (g₁₁ h₁ : P.G₁.Carrier d), ∀ s : ℕ,
      P.bb1EncryptWords d mpkW idW mW s =
        bb1EncCT (P.GT.encode d (m + (s : ZMod (P.G₀.order d)) • e₁₂),
          P.G₁.encode d ((s : ZMod (P.G₀.order d)) • P.G₁.generator d),
          P.G₁.encode d ((s : ZMod (P.G₀.order d)) •
            ((ofBits idW : ZMod (P.G₀.order d)) • g₁₁ + h₁))) := by
  unfold bb1EncryptOk at hok
  unfold bb1EncryptWords
  generalize bb1DecMPK.decode mpkW = decoded at hok ⊢
  rcases decoded with ⟨g₁₀W, g₁₁W, h₀W, h₁W, e₁₂W⟩
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨_, hm⟩, _⟩, _⟩, hg₁₁⟩, _⟩, hh₁⟩, he₁₂⟩ := hok
  obtain ⟨m, rfl⟩ := P.exists_encode_of_isElemT hm
  obtain ⟨g₁₁, rfl⟩ := P.exists_encode_of_isElem₁ hg₁₁
  obtain ⟨h₁, rfl⟩ := P.exists_encode_of_isElem₁ hh₁
  obtain ⟨e₁₂, rfl⟩ := P.exists_encode_of_isElemT he₁₂
  exact ⟨m, e₁₂, g₁₁, h₁, fun s => by
    simp only [P.GT.smul_encode, P.GT.add_encode, P.G₁.smul_encode, P.G₁.add_encode]⟩

private theorem closeTo_bb1EncryptWith (P : FullDecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (mpkW idW mW : List Bool) :
    CloseTo (ProbComp.eval (P.bb1EncryptWith (P.G₀.sampleExp n d) d mpkW idW mW))
      (ProbComp.eval (P.bb1EncryptWith (P.G₀.uniformExp d) d mpkW idW mW))
      (1 / 2 ^ n : ℝ≥0∞) :=
  closeTo_ite_bind_sampleExp_uniformExp P.G₀ n d _ _ _ fun hok r => by
    obtain ⟨m, e₁₂, g₁₁, h₁, hwords⟩ := P.bb1EncryptWords_eq_of_ok d hok
    rw [hwords, hwords, ZMod.natCast_zmod_val]

private theorem bb1SimKeyWords_congr (P : PairingGroupFamily) (d : P.G₀.Desc)
    (idStarW : List Bool) (u₀ v₀ : P.G₀.Carrier d) {δSim δSim' r r' : ℕ}
    (hδ : (δSim : ZMod (P.G₀.order d)) = δSim') (hr : (r : ZMod (P.G₀.order d)) = r')
    (idW : List Bool) :
    bb1SimKeyWords P d idStarW (P.G₀.encode d u₀) (P.G₀.encode d v₀) δSim idW r =
      bb1SimKeyWords P d idStarW (P.G₀.encode d u₀) (P.G₀.encode d v₀) δSim' idW r' := by
  have hmod : δSim % P.G₀.order d = δSim' % P.G₀.order d :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mp hδ
  simp only [bb1SimKeyWords, hmod, P.G₀.smul_encode, P.G₀.add_encode, hδ, hr]

private theorem closeTo_bb1SimKeyHandlerWith (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (idStarW : List Bool) (u₀ v₀ : P.G₀.Carrier d) (δSim : ℕ) (q : Unit × List Bool)
    (st : Bool) :
    CloseTo
      (ProbComp.eval (bb1SimKeyHandlerWith P (P.G₀.sampleExp n d) d idStarW (P.G₀.encode d u₀)
        (P.G₀.encode d v₀) δSim q st))
      (ProbComp.eval (bb1SimKeyHandlerWith P (P.G₀.uniformExp d) d idStarW (P.G₀.encode d u₀)
        (P.G₀.encode d v₀) δSim q st))
      (1 / 2 ^ n : ℝ≥0∞) := by
  simp only [bb1SimKeyHandlerWith, ProbComp.eval_bind]
  exact (closeTo_ite_bind_sampleExp_uniformExp P.G₀ n d _ _ _ fun _ r =>
    bb1SimKeyWords_congr P d idStarW u₀ v₀ rfl (ZMod.natCast_zmod_val _).symm q.2).bind_left _

/-- The simulator depends only on the residue of its masking exponent. -/
private theorem bb1SimRun_val_cast (P : FullDecodablePairingGroupFamily) (samp : ProbComp ℕ)
    (A : SelectiveIBEAdversaryOf (List Bool)) (n : ℕ) (d : P.G₀.Desc)
    (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d) (w₁ : P.G₁.Carrier d)
    (z : P.GT.Carrier d) (bit : Bool) (t : List Bool × List Bool) (δSim : ℕ) :
    P.bb1SimRun samp A n d u₀ u₁ v₀ w₁ z bit t δSim =
      P.bb1SimRun samp A n d u₀ u₁ v₀ w₁ z bit t (δSim : ZMod (P.G₀.order d)).val := by
  have hcast : (δSim : ZMod (P.G₀.order d)) = ((δSim : ZMod (P.G₀.order d)).val : ℕ) :=
    (ZMod.natCast_zmod_val _).symm
  have hkey : bb1SimKeyHandlerWith P.toPairingGroupFamily samp d t.1 (P.G₀.encode d u₀)
      (P.G₀.encode d v₀) δSim =
      bb1SimKeyHandlerWith P.toPairingGroupFamily samp d t.1 (P.G₀.encode d u₀)
        (P.G₀.encode d v₀) (δSim : ZMod (P.G₀.order d)).val := by
    have hwords (idW : List Bool) (r : ℕ) := bb1SimKeyWords_congr P.toPairingGroupFamily d t.1
      u₀ v₀ hcast (rfl : (r : ZMod (P.G₀.order d)) = r) idW
    funext request queriedStar
    simp only [bb1SimKeyHandlerWith, bb1SimKeyWith, hwords]
  have hmpk : bb1SimMPK P.toPairingGroupFamily d (P.G₀.encode d u₀) (P.G₁.encode d u₁)
      (P.G₀.encode d v₀) t.1 δSim =
      bb1SimMPK P.toPairingGroupFamily d (P.G₀.encode d u₀) (P.G₁.encode d u₁)
        (P.G₀.encode d v₀) t.1 (δSim : ZMod (P.G₀.order d)).val := by
    simp only [bb1SimMPK, P.G₀.smul_encode, P.G₁.smul_encode, ZMod.natCast_zmod_val]
  have hct (mW : List Bool) :
      bb1SimCT P.toPairingGroupFamily d (P.GT.encode d z) (P.G₁.encode d w₁) δSim mW =
        bb1SimCT P.toPairingGroupFamily d (P.GT.encode d z) (P.G₁.encode d w₁)
          (δSim : ZMod (P.G₀.order d)).val mW := by
    simp only [bb1SimCT, P.G₁.smul_encode, ZMod.natCast_zmod_val]
  simp only [bb1SimRun, hkey, hmpk, hct]

/-! ### Polynomial query bounds for `A.choose` and `A.guess` -/

private def BB1MPKShape (P : FullDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (mpkW : List Bool) : Prop :=
  ∃ (x₀ h₀ : P.G₀.Carrier d) (y₁ h₁ : P.G₁.Carrier d) (z : P.GT.Carrier d),
    mpkW = bb1EncMPK
      (P.G₀.encode d x₀, P.G₁.encode d y₁, P.G₀.encode d h₀, P.G₁.encode d h₁, P.GT.encode d z)

private def BB1CTShape (P : FullDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (ctW : List Bool) : Prop :=
  ∃ (c₀ : P.GT.Carrier d) (c₁ c₂ : P.G₁.Carrier d),
    ctW = bb1EncCT (P.GT.encode d c₀, P.G₁.encode d c₁, P.G₁.encode d c₂)

private theorem bb1MPKShape_of_mem_setupWith (P : FullDecodablePairingGroupFamily)
    (samp : ProbComp ℕ) (d : P.G₀.Desc) {keys : List Bool × List Bool}
    (h : keys ∈ (ProbComp.eval (P.bb1SetupWith samp d)).support) :
    P.BB1MPKShape d keys.1 := by
  simp only [bb1SetupWith, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at h
  obtain ⟨α, _, β, _, δ, _, rfl⟩ := h
  refine ⟨(α : ZMod (P.G₀.order d)) • P.G₀.generator d,
    (δ : ZMod (P.G₀.order d)) • P.G₀.generator d, (α : ZMod (P.G₀.order d)) • P.G₁.generator d,
    (δ : ZMod (P.G₀.order d)) • P.G₁.generator d,
    P.pair d ((β : ZMod (P.G₀.order d)) • P.G₀.generator d)
      ((α : ZMod (P.G₀.order d)) • P.G₁.generator d), ?_⟩
  simp only [bb1SetupWords, P.G₀.smul_encode, P.G₁.smul_encode, P.pairEncoded_encode]

private theorem bb1MPKShape_simMPK (P : FullDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d)
    (idStarW : List Bool) (δSim : ℕ) :
    P.BB1MPKShape d
      (bb1SimMPK P.toPairingGroupFamily d (P.G₀.encode d u₀) (P.G₁.encode d u₁)
        (P.G₀.encode d v₀) idStarW δSim) := by
  refine ⟨u₀, ((P.G₀.order d - ofBits idStarW % P.G₀.order d : ℕ) : ZMod (P.G₀.order d)) • u₀ +
      (δSim : ZMod (P.G₀.order d)) • P.G₀.generator d,
    u₁, ((P.G₀.order d - ofBits idStarW % P.G₀.order d : ℕ) : ZMod (P.G₀.order d)) • u₁ +
      (δSim : ZMod (P.G₀.order d)) • P.G₁.generator d,
    P.pair d v₀ u₁, ?_⟩
  simp only [bb1SimMPK, P.G₀.smul_encode, P.G₀.add_encode, P.G₁.smul_encode, P.G₁.add_encode,
    P.pairEncoded_encode]

private theorem bb1CTShape_of_mem_encryptWith (P : FullDecodablePairingGroupFamily)
    (samp : ProbComp ℕ) (d : P.G₀.Desc) {mpkW idW mW ctW : List Bool}
    (h : ctW ∈ (ProbComp.eval (P.bb1EncryptWith samp d mpkW idW mW)).support) :
    P.BB1CTShape d ctW ∨ ctW = [] := by
  unfold bb1EncryptWith at h
  split at h
  · rename_i hok
    obtain ⟨m, e₁₂, g₁₁, h₁, hwords⟩ := P.bb1EncryptWords_eq_of_ok d hok
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at h
    obtain ⟨s, _, rfl⟩ := h
    exact Or.inl ⟨_, _, _, hwords s⟩
  · exact Or.inr (by simpa only [ProbComp.eval_pure, PMF.mem_support_pure_iff] using h)

private theorem bb1CTShape_simCT (P : FullDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (z : P.GT.Carrier d) (w₁ : P.G₁.Carrier d) (δSim : ℕ) {mW : List Bool}
    (hm : P.isElemT (d, mW) = true) :
    P.BB1CTShape d
      (bb1SimCT P.toPairingGroupFamily d (P.GT.encode d z) (P.G₁.encode d w₁) δSim mW) := by
  obtain ⟨m, rfl⟩ := P.exists_encode_of_isElemT hm
  exact ⟨m + z, w₁, (δSim : ZMod (P.G₀.order d)) • w₁, by
    simp only [bb1SimCT, P.GT.add_encode, P.G₁.smul_encode]⟩

private theorem exists_bb1EncodeLen (P : FullDecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc)
    (hdescription : PolynomiallyBounded fun n => (P.G₀.encDesc (description n)).length) :
    ∃ pG : ℕ → ℕ, PolynomiallyBounded pG ∧ ∀ n,
      (∀ x₀ : P.G₀.Carrier (description n), (P.G₀.encode (description n) x₀).length ≤ pG n) ∧
      (∀ x₁ : P.G₁.Carrier (description n), (P.G₁.encode (description n) x₁).length ≤ pG n) ∧
      (∀ xT : P.GT.Carrier (description n), (P.GT.encode (description n) xT).length ≤ pG n) := by
  obtain ⟨c₀, d₀, h₀⟩ := P.G₀.exists_length_encode_le
  obtain ⟨c₁, d₁, h₁⟩ := P.G₁.toFamily.exists_length_encode_le
  obtain ⟨cT, dT, hT⟩ := P.GT.toFamily.exists_length_encode_le
  obtain ⟨cD, dD, hD⟩ := polynomiallyBounded_iff_le.mp hdescription
  let L : ℕ → ℕ := fun n => cD * (n + 1) ^ dD
  let pG : ℕ → ℕ := fun n =>
    c₀ * (L n + 1) ^ d₀ + c₁ * (L n + 1) ^ d₁ + cT * (L n + 1) ^ dT
  have hpG : PolynomiallyBounded pG := by dsimp only [pG, L]; fun_prop
  refine ⟨pG, hpG, fun n => ?_⟩
  have hdn : (P.G₀.encDesc (description n)).length ≤ L n := hD n
  refine ⟨fun x₀ => ?_, fun x₁ => ?_, fun xT => ?_⟩
  · exact ((h₀ (description n) x₀).trans (Nat.mul_le_mul_left c₀ (Nat.pow_le_pow_left
      (Nat.add_le_add_right hdn 1) d₀))).trans (le_trans (Nat.le_add_right _ _)
      (Nat.le_add_right _ _))
  · exact ((h₁ (description n) x₁).trans (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left
      (Nat.add_le_add_right hdn 1) d₁))).trans (le_trans (Nat.le_add_left _ _)
      (Nat.le_add_right _ _))
  · exact ((hT (description n) xT).trans (Nat.mul_le_mul_left cT (Nat.pow_le_pow_left
      (Nat.add_le_add_right hdn 1) dT))).trans (Nat.le_add_left _ _)

private abbrev BB1BoundsPred (P : FullDecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) (A : SelectiveIBEAdversaryOf (List Bool))
    (n Q₁ Q₂ : ℕ) : Prop :=
  ∀ t ∈ (ProbComp.eval (A.target n)).support,
    ∀ mpkW, P.BB1MPKShape (description n) mpkW →
      (A.choose n t.2 mpkW).IsQueryBounded Q₁ ∧
      ∀ (State : Type) (oracle : Unit × List Bool → StateT State ProbComp (List Bool))
        (s s' : State) out₁,
        (out₁, s') ∈ (ProbComp.eval ((OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m)) oracle)
          (A.choose n t.2 mpkW)).run s)).support →
        ∀ ctW, (P.BB1CTShape (description n) ctW ∨ ctW = []) →
          (A.guess n out₁.2 ctW).IsQueryBounded Q₂

private theorem exists_bb1QueryBounds_at (P : FullDecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) {A : SelectiveIBEAdversaryOf (List Bool)}
    {pG : ℕ → ℕ}
    (hG : ∀ n,
      (∀ x₀ : P.G₀.Carrier (description n), (P.G₀.encode (description n) x₀).length ≤ pG n) ∧
      (∀ x₁ : P.G₁.Carrier (description n), (P.G₁.encode (description n) x₁).length ≤ pG n) ∧
      (∀ xT : P.GT.Carrier (description n), (P.GT.encode (description n) xT).length ≤ pG n))
    {cT dT c₁ d₁ cO dO c₂ d₂ : ℕ}
    (hlenT : ∀ n t, t ∈ (ProbComp.eval (A.target n)).support →
      (encProd encBits encBits t).length ≤ cT * ((encUnary n).length + 1) ^ dT)
    (hq₁ : ∀ x : ℕ × List Bool × List Bool,
      (A.choose x.1 x.2.1 x.2.2).IsQueryBounded
        (c₁ * ((encProd encUnary (encProd encBits encBits) x).length + 1) ^ d₁))
    (hlenO : ∀ x (State : Type) oracle (s s' : State) res,
      (res, s') ∈ (ProbOracleComp.runWith oracle (A.choose x.1 x.2.1 x.2.2) s).support →
      (Encryption.encChoiceOut encBits res).length ≤
        cO * ((encProd encUnary (encProd encBits encBits) x).length + 1) ^ dO)
    (hq₂ : ∀ x : ℕ × List Bool × List Bool,
      (A.guess x.1 x.2.1 x.2.2).IsQueryBounded
        (c₂ * ((Encryption.encGuessInput x).length + 1) ^ d₂))
    (n : ℕ) :
    let pMPK := 9 * pG n + 20
    let pIn₁ := 2 * n + 2 * (cT * (n + 1) ^ dT) + pMPK + 10
    let pCT := 5 * pG n + 10
    let pIn₂ := 2 * n + 2 * (cO * (pIn₁ + 1) ^ dO) + pCT + 10
    P.BB1BoundsPred description A n (c₁ * (pIn₁ + 1) ^ d₁) (c₂ * (pIn₂ + 1) ^ d₂) := by
  intro pMPK pIn₁ pCT pIn₂ t ht mpkW hmpk
  have hstLen : t.2.length ≤ cT * (n + 1) ^ dT := by
    have hlt := hlenT n t ht
    simp only [length_encProd, encBits_apply, encUnary_apply, List.length_replicate] at hlt
    omega
  have hmpkLen : mpkW.length ≤ pMPK := by
    rcases hmpk with ⟨x₀, h₀, y₁, h₁, z, rfl⟩
    simp only [length_encProd, encBits_apply]
    have hx := (hG n).1 x₀; have hh₀ := (hG n).1 h₀
    have hy := (hG n).2.1 y₁; have hh₁ := (hG n).2.1 h₁; have hz := (hG n).2.2 z
    dsimp only [pMPK]; omega
  have hIn₁Len : (encProd encUnary (encProd encBits encBits) (n, t.2, mpkW)).length ≤ pIn₁ := by
    simp only [length_encProd, encUnary_apply, List.length_replicate, encBits_apply, pIn₁]; omega
  refine ⟨(hq₁ (n, t.2, mpkW)).mono
      (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left (Nat.add_le_add_right hIn₁Len 1) d₁)),
    fun State oracle s s' out₁ hout₁ ctW hct => ?_⟩
  have hstateLen : out₁.2.length ≤ cO * (pIn₁ + 1) ^ dO := by
    rw [ProbOracleComp.eval_run_interpret, ← OracleComp.runWith_eq_run_interpret] at hout₁
    have hbound := (hlenO (n, t.2, mpkW) State _ s s' out₁ hout₁).trans
      (Nat.mul_le_mul_left cO (Nat.pow_le_pow_left (Nat.add_le_add_right hIn₁Len 1) dO))
    simp only [Encryption.encChoiceOut, length_encProd, encBits_apply] at hbound; omega
  have hctLen : ctW.length ≤ pCT := by
    rcases hct with ⟨c₀, c₁', c₂', rfl⟩ | rfl
    · simp only [length_encProd, encBits_apply]
      have hc₀ := (hG n).2.2 c₀; have hc₁ := (hG n).2.1 c₁'; have hc₂ := (hG n).2.1 c₂'
      dsimp only [pCT]; omega
    · simp [pCT]
  have hIn₂Len : (Encryption.encGuessInput (n, out₁.2, ctW)).length ≤ pIn₂ := by
    simp only [Encryption.encGuessInput, length_encProd, encUnary_apply, List.length_replicate,
      encBits_apply, pIn₂]
    omega
  exact (hq₂ (n, out₁.2, ctW)).mono
    (Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left (Nat.add_le_add_right hIn₂Len 1) d₂))

private theorem exists_bb1QueryBounds (P : FullDecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc)
    (hdescription : PolynomiallyBounded fun n => (P.G₀.encDesc (description n)).length)
    {A : SelectiveIBEAdversaryOf (List Bool)} (hA : A.IsPPT encBits) :
    ∃ Q₁ Q₂ : ℕ → ℕ, PolynomiallyBounded Q₁ ∧ PolynomiallyBounded Q₂ ∧
      ∀ n, P.BB1BoundsPred description A n (Q₁ n) (Q₂ n) := by
  obtain ⟨pG, hpG, hG⟩ := P.exists_bb1EncodeLen description hdescription
  obtain ⟨cT, dT, hlenT⟩ := hA.target.length_le
  obtain ⟨c₁, d₁, hq₁⟩ := hA.choose.query_bounds
  obtain ⟨cO, dO, hlenO⟩ := hA.choose.length_le
  obtain ⟨c₂, d₂, hq₂⟩ := hA.guess.query_bounds
  let pIn₁ : ℕ → ℕ := fun n => 2 * n + 2 * (cT * (n + 1) ^ dT) + (9 * pG n + 20) + 10
  let Q₁ : ℕ → ℕ := fun n => c₁ * (pIn₁ n + 1) ^ d₁
  let pIn₂ : ℕ → ℕ := fun n => 2 * n + 2 * (cO * (pIn₁ n + 1) ^ dO) + (5 * pG n + 10) + 10
  let Q₂ : ℕ → ℕ := fun n => c₂ * (pIn₂ n + 1) ^ d₂
  have hpIn₁ : PolynomiallyBounded pIn₁ := by dsimp only [pIn₁]; fun_prop
  have hQ₁ : PolynomiallyBounded Q₁ := by dsimp only [Q₁]; fun_prop
  have hQ₂ : PolynomiallyBounded Q₂ := by dsimp only [Q₂, pIn₂]; fun_prop
  refine ⟨Q₁, Q₂, hQ₁, hQ₂, fun n => ?_⟩
  exact P.exists_bb1QueryBounds_at description hG
    (fun m t ht => hlenT m t ht) (fun x => (hq₁ x).1) hlenO (fun x => (hq₂ x).1) n

/-! ### Statistical `CloseTo` bridges on the full games -/

/-- Two instances of `bb1Phases` whose key oracles are `ε`-close per query and whose encryptions
are `εE`-close are `Q₁ * ε + (εE + Q₂ * ε)`-close, for `Q₁` queries of `A.choose` and `Q₂` of
`A.guess`. -/
private theorem closeTo_bb1Phases (P : FullDecodablePairingGroupFamily)
    (A : SelectiveIBEAdversaryOf (List Bool)) (n : ℕ) (d : P.G₀.Desc) {σ : Type}
    {oracle₁ oracle₂ : Unit × List Bool → StateT σ ProbComp (List Bool)} (s₀ : σ)
    (lost : σ → Bool) {enc₁ enc₂ : List Bool → ProbComp (List Bool)} (st mpkW : List Bool)
    (bit : Bool) {Q₁ Q₂ : ℕ} {ε εE : ℝ≥0∞}
    (horacle : ∀ q s, CloseTo (ProbComp.eval (oracle₁ q s)) (ProbComp.eval (oracle₂ q s)) ε)
    (henc : ∀ mW, CloseTo (ProbComp.eval (enc₁ mW)) (ProbComp.eval (enc₂ mW)) εE)
    (hq₁ : (A.choose n st mpkW).IsQueryBounded Q₁)
    (hq₂ : ∀ out₁ s, (out₁, s) ∈ (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m)) oracle₂)
        (A.choose n st mpkW)).run s₀)).support →
      ∀ mW, P.isElemT (d, mW) = true → ∀ ctW ∈ (ProbComp.eval (enc₂ mW)).support,
        (A.guess n out₁.2 ctW).IsQueryBounded Q₂) :
    CloseTo (ProbComp.eval (P.bb1Phases A n d oracle₁ s₀ lost enc₁ st mpkW bit))
      (ProbComp.eval (P.bb1Phases A n d oracle₂ s₀ lost enc₂ st mpkW bit))
      ((Q₁ : ℝ≥0∞) * ε + (εE + (Q₂ : ℝ≥0∞) * ε)) := by
  simp only [bb1Phases, ProbComp.eval_bind]
  refine (ProbOracleComp.closeTo_run_sumHandler hq₁ horacle s₀).bind fun out₁ hout₁ => ?_
  rcases out₁ with ⟨⟨⟨m₀, m₁⟩, state⟩, s⟩
  simp only [bb1Challenge]
  split
  · rename_i hm
    simp only [Bool.and_eq_true] at hm
    have hmBit : P.isElemT (d, if bit then m₁ else m₀) = true := by cases bit <;> simp [hm]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure]
    exact (henc _).bind fun ctW hctW =>
      (ProbOracleComp.closeTo_run_sumHandler (hq₂ _ _ hout₁ _ hmBit ctW hctW) horacle
        s).bind_left _
  · exact (CloseTo.refl _).mono bot_le

private theorem closeTo_signingOracleOf_bb1KeyGenWith (P : FullDecodablePairingGroupFamily)
    (n : ℕ) (d : P.G₀.Desc) (mskW : List Bool) (q : Unit × List Bool) (qs : List (List Bool)) :
    CloseTo
      (ProbComp.eval (SignatureScheme.signingOracleOf (P.bb1KeyGenWith (P.G₀.sampleExp n d) d)
        mskW q qs))
      (ProbComp.eval (SignatureScheme.signingOracleOf (P.bb1KeyGenWith (P.G₀.uniformExp d) d)
        mskW q qs))
      (1 / 2 ^ n : ℝ≥0∞) := by
  have hmap : ∀ (fn : List Bool → List Bool → ProbComp (List Bool)),
      (ProbComp.eval (SignatureScheme.signingOracleOf fn mskW q qs)) =
        (ProbComp.eval (fn mskW q.2)).map (fun sig => (sig, q.2 :: qs)) := by
    intro fn
    simp only [SignatureScheme.signingOracleOf, SignatureScheme.signingOracleOn, ↓reduceIte,
      ProbComp.eval_bind, ProbComp.eval_pure]
    rfl
  rw [hmap, hmap]
  exact (P.closeTo_bb1KeyGenWith n d mskW q.2).map _

private theorem closeTo_bb1WordGameOn_gameWith (P : FullDecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) {A : SelectiveIBEAdversaryOf (List Bool)} (bit : Bool) (n : ℕ)
    {Q₁ Q₂ : ℕ} (hB : P.BB1BoundsPred description A n Q₁ Q₂) :
    CloseTo (P.bb1WordGameOn description A bit n)
      (ProbComp.eval (P.bb1GameWith (P.G₀.uniformExp (description n)) (description n) A bit n))
      (((4 + Q₁ + Q₂ : ℕ) : ℝ≥0∞) * (1 / 2 ^ n : ℝ≥0∞)) := by
  let d := description n
  rw [P.bb1WordGameOn_eq_gameWith description A bit n]
  simp only [bb1GameWith, ProbComp.eval_bind]
  refine CloseTo.bind_right (ProbComp.eval (A.target n)) fun t ht => ?_
  split
  · simp only [ProbComp.eval_bind]
    refine (CloseTo.bind (δ := (Q₁ : ℝ≥0∞) * (1 / 2 ^ n : ℝ≥0∞) +
      ((1 / 2 ^ n : ℝ≥0∞) + (Q₂ : ℝ≥0∞) * (1 / 2 ^ n : ℝ≥0∞))) (P.closeTo_bb1SetupWith n d)
      fun keys hkeys => ?_).mono (le_of_eq ?_)
    · obtain ⟨hq₁, hq₂⟩ := hB t ht keys.1 (P.bb1MPKShape_of_mem_setupWith _ d hkeys)
      exact P.closeTo_bb1Phases A n d [] _ t.2 keys.1 bit
        (fun q qs => P.closeTo_signingOracleOf_bb1KeyGenWith n d keys.2 q qs)
        (fun mW => P.closeTo_bb1EncryptWith n d keys.1 t.1 mW) hq₁
        fun out₁ _ hout₁ _ _ ctW hctW =>
          hq₂ _ _ _ _ out₁ hout₁ ctW (P.bb1CTShape_of_mem_encryptWith _ d hctW)
    · push_cast
      ring
  · exact (CloseTo.refl _).mono bot_le

private theorem closeTo_bb1SimCoreWith (P : FullDecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) {A : SelectiveIBEAdversaryOf (List Bool)} (bit : Bool) (n : ℕ)
    (u₀ : P.G₀.Carrier (description n)) (u₁ : P.G₁.Carrier (description n))
    (v₀ : P.G₀.Carrier (description n)) (w₁ : P.G₁.Carrier (description n))
    (z : P.GT.Carrier (description n)) {Q₁ Q₂ : ℕ} (hB : P.BB1BoundsPred description A n Q₁ Q₂) :
    CloseTo (ProbComp.eval (P.bb1SimCore A n (description n) u₀ u₁ v₀ w₁ z bit))
      (ProbComp.eval (P.bb1SimCoreWith (P.G₀.uniformExp (description n)) A n (description n)
        u₀ u₁ v₀ w₁ z bit))
      (((1 + Q₁ + Q₂ : ℕ) : ℝ≥0∞) * (1 / 2 ^ n : ℝ≥0∞)) := by
  let d := description n
  simp only [bb1SimCore, bb1SimCoreWith, ProbComp.eval_bind]
  refine CloseTo.bind_right (ProbComp.eval (A.target n)) fun t ht => ?_
  have hrun (δSim : ℕ) : CloseTo
      (ProbComp.eval (P.bb1SimRun (P.G₀.sampleExp n d) A n d u₀ u₁ v₀ w₁ z bit t δSim))
      (ProbComp.eval (P.bb1SimRun (P.G₀.uniformExp d) A n d u₀ u₁ v₀ w₁ z bit t δSim))
      ((Q₁ : ℝ≥0∞) * (1 / 2 ^ n : ℝ≥0∞) + (0 + (Q₂ : ℝ≥0∞) * (1 / 2 ^ n : ℝ≥0∞))) := by
    unfold bb1SimRun
    split
    · exact (CloseTo.refl _).mono bot_le
    · obtain ⟨hq₁, hq₂⟩ := hB t ht _ (P.bb1MPKShape_simMPK d u₀ u₁ v₀ t.1 δSim)
      refine P.closeTo_bb1Phases A n d false _ t.2 _ bit
        (fun q st => closeTo_bb1SimKeyHandlerWith P.toPairingGroupFamily n d t.1 u₀ v₀ δSim q st)
        (fun mW => CloseTo.refl _) hq₁ fun out₁ _ hout₁ mW hm ctW hctW => ?_
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hctW
      exact hq₂ _ _ _ _ out₁ hout₁ ctW (Or.inl (hctW ▸ P.bb1CTShape_simCT d z w₁ δSim hm))
  refine ((CloseTo.bind_right _ fun δSim _ => hrun δSim).trans
    (P.G₀.closeTo_bind_sampleExp_uniformExp n d _ fun δSim =>
      congrArg ProbComp.eval (P.bb1SimRun_val_cast _ A n d u₀ u₁ v₀ w₁ z bit t δSim))).mono
    (le_of_eq ?_)
  push_cast
  ring

/-! ### Bit-independence of `dbdhRandomGame` and main Selective-ID security theorems -/

/-- One-time pad: with a uniform target-group element in place of `z`, the simulated challenge
ciphertext of a `GT` plaintext is distributed as that of the zero plaintext. -/
private theorem bind_uniform_bb1SimCT (P : FullDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (w₁W : List Bool) (δSim : ℕ) (m : P.GT.Carrier d) {β : Type} (k : List Bool → PMF β) :
    ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun ρ =>
      k (bb1SimCT P.toPairingGroupFamily d (P.GT.encode d (ρ • P.GT.generator d)) w₁W δSim
        (P.GT.encode d m))) =
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun ρ =>
      k (bb1EncCT (P.GT.encode d (ρ • P.GT.generator d), w₁W, P.G₁.smul (d, δSim, w₁W))) := by
  simp only [bb1SimCT, P.GT.add_encode, add_comm m]
  exact P.GT.toFamily.uniform_smul_generator_add d m fun x =>
    k (bb1EncCT (P.GT.encode d x, w₁W, P.G₁.smul (d, δSim, w₁W)))

private theorem eval_bind_uniform_bb1SimRun (P : FullDecodablePairingGroupFamily)
    (samp : ProbComp ℕ) (d : P.G₀.Desc) (A : SelectiveIBEAdversaryOf (List Bool)) (n : ℕ)
    (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d) (w₁ : P.G₁.Carrier d)
    (bit : Bool) (t : List Bool × List Bool) (δSim : ℕ) :
    ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun ρ => ProbComp.eval
      (P.bb1SimRun samp A n d u₀ u₁ v₀ w₁ (ρ • P.GT.generator d) bit t δSim)) =
    ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun ρ => ProbComp.eval
      (P.bb1SimRun samp A n d u₀ u₁ v₀ w₁ (ρ • P.GT.generator d) false t δSim)) := by
  unfold bb1SimRun
  split
  · rfl
  · simp only [bb1Phases, ProbComp.eval_bind]
    rw [PMF.bind_comm]
    symm; rw [PMF.bind_comm]; symm
    refine congrArg _ (funext fun out₁ => ?_)
    rcases out₁ with ⟨⟨⟨m₀, m₁⟩, state⟩, queriedStar⟩
    simp only [bb1Challenge]
    split
    · rename_i hm
      simp only [Bool.and_eq_true] at hm
      have hmBit : P.isElemT (d, if bit then m₁ else m₀) = true := by cases bit <;> simp [hm]
      obtain ⟨mBit, hmBit'⟩ := P.exists_encode_of_isElemT hmBit
      obtain ⟨m₀', hm₀'⟩ := P.exists_encode_of_isElemT hm.1
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, Bool.false_eq_true,
        ↓reduceIte]
      rw [hmBit', hm₀']
      let k : List Bool → PMF Bool := fun ctW =>
        (ProbComp.eval ((OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (bb1SimKeyHandlerWith P.toPairingGroupFamily samp d t.1 (P.G₀.encode d u₀)
              (P.G₀.encode d v₀) δSim))
          (A.guess n state ctW)).run queriedStar)).bind fun out₂ => PMF.pure (out₂.1 && !out₂.2)
      exact (P.bind_uniform_bb1SimCT d _ δSim mBit k).trans
        (P.bind_uniform_bb1SimCT d _ δSim m₀' k).symm
    · rfl

private theorem eval_dbdhRandomExperiment_bb1SimCore_eq (P : FullDecodablePairingGroupFamily)
    (d : P.G₀.Desc) (A : SelectiveIBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    ProbComp.eval (dbdhRandomExperiment (P.G₀.order d) (P.G₀.generator d) (P.G₁.generator d)
      (P.GT.generator d) fun u₀ u₁ v₀ w₁ z => P.bb1SimCore A n d u₀ u₁ v₀ w₁ z bit) =
    ProbComp.eval (dbdhRandomExperiment (P.G₀.order d) (P.G₀.generator d) (P.G₁.generator d)
      (P.GT.generator d) fun u₀ u₁ v₀ w₁ z => P.bb1SimCore A n d u₀ u₁ v₀ w₁ z false) := by
  rw [eval_dbdhRandomExperiment, eval_dbdhRandomExperiment]
  refine congrArg _ (funext fun α => congrArg _ (funext fun β => congrArg _ (funext fun γ => ?_)))
  simp only [bb1SimCore, bb1SimCoreWith, ProbComp.eval_bind]
  rw [PMF.bind_comm]
  symm; rw [PMF.bind_comm]; symm
  refine congrArg _ (funext fun t => ?_)
  rw [PMF.bind_comm]
  symm; rw [PMF.bind_comm]; symm
  exact congrArg _ (funext fun δSim => P.eval_bind_uniform_bb1SimRun _ d A n _ _ _ _ bit t δSim)

private theorem eval_dbdhRandomGame_bb1ToDBDH (P : FullDecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (A : SelectiveIBEAdversaryOf (List Bool)) (n : ℕ) :
    P.dbdhRandomGame setup (P.bb1ToDBDH A) n = PMF.uniformOfFintype Bool := by
  have hexp (d : P.G₀.Desc) :
      ProbComp.eval (dbdhRandomExperiment (P.G₀.order d) (P.G₀.generator d)
        (P.G₁.generator d) (P.GT.generator d) (P.bb1ToDBDH A n d)) =
      PMF.uniformOfFintype Bool := by
    rw [eval_dbdhRandomExperiment]
    dsimp only [bb1ToDBDH]
    simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    have : ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun γ =>
            (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ =>
              (PMF.uniformOfFintype Bool).bind fun bit =>
                (ProbComp.eval (P.bb1SimCore A n d (α • P.G₀.generator d)
                  (α • P.G₁.generator d) (β • P.G₀.generator d) (γ • P.G₁.generator d)
                  (δ • P.GT.generator d) bit)).bind fun guess => PMF.pure (guess == bit)) =
        (PMF.uniformOfFintype Bool).bind fun bit =>
          (ProbComp.eval (dbdhRandomExperiment (P.G₀.order d) (P.G₀.generator d)
            (P.G₁.generator d) (P.GT.generator d) fun u₀ u₁ v₀ w₁ z =>
              P.bb1SimCore A n d u₀ u₁ v₀ w₁ z false)).map (fun guess => guess == bit) := by
      simp_rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (P.G₀.order d)))
        (PMF.uniformOfFintype Bool)]
      refine congrArg _ (funext fun bit => ?_)
      have hrand := P.eval_dbdhRandomExperiment_bb1SimCore_eq d A bit n
      rw [eval_dbdhRandomExperiment, eval_dbdhRandomExperiment] at hrand
      rw [eval_dbdhRandomExperiment]
      have hmapped := congrArg (fun p => p.bind fun guess => PMF.pure (guess == bit)) hrand
      simpa only [PMF.map, Function.comp_def, PMF.bind_bind] using hmapped
    rw [this]
    exact Game.uniform_bool_bind_map_beq_const _
  dsimp only [PairingGroupFamily.dbdhRandomGame, Game.withSetup]
  simp_rw [hexp]
  exact PMF.bind_const _ _

private theorem eval_dbdhRealGame_bb1ToDBDH (P : FullDecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) (A : SelectiveIBEAdversaryOf (List Bool)) (n : ℕ) :
    P.dbdhRealGame (fun m => PMF.pure (description m)) (P.bb1ToDBDH A) n =
      (PMF.uniformOfFintype Bool).bind fun bit =>
        (ProbComp.eval (dbdhRealExperiment (P.G₀.order (description n))
          (P.G₀.generator (description n)) (P.G₁.generator (description n))
          (P.GT.generator (description n)) fun u₀ u₁ v₀ w₁ z =>
            P.bb1SimCore A n (description n) u₀ u₁ v₀ w₁ z bit)).map
          (fun guess => guess == bit) := by
  dsimp only [PairingGroupFamily.dbdhRealGame]
  rw [Game.withSetup_pure, eval_dbdhRealExperiment]
  dsimp only [bb1ToDBDH]
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  simp_rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (P.G₀.order (description n))))
    (PMF.uniformOfFintype Bool)]
  refine congrArg _ (funext fun bit => ?_)
  rw [eval_dbdhRealExperiment]
  simp only [PMF.map, Function.comp_def, PMF.bind_bind]

private theorem closeTo_bb1WordGameOn_dbdhReal (P : FullDecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) {A : SelectiveIBEAdversaryOf (List Bool)} (bit : Bool) (n : ℕ)
    {Q₁ Q₂ : ℕ} (hB : P.BB1BoundsPred description A n Q₁ Q₂) :
    CloseTo (P.bb1WordGameOn description A bit n)
      (ProbComp.eval (dbdhRealExperiment (P.G₀.order (description n))
        (P.G₀.generator (description n)) (P.G₁.generator (description n))
        (P.GT.generator (description n)) fun u₀ u₁ v₀ w₁ z =>
          P.bb1SimCore A n (description n) u₀ u₁ v₀ w₁ z bit))
      (((5 + 2 * Q₁ + 2 * Q₂ : ℕ) : ℝ≥0∞) * (1 / 2 ^ n : ℝ≥0∞)) := by
  let d := description n
  have h1 := P.closeTo_bb1WordGameOn_gameWith description bit n hB
  rw [P.eval_bb1GameWith_uniformExp d A bit n] at h1
  have h2 : CloseTo
      (ProbComp.eval (dbdhRealExperiment (P.G₀.order d) (P.G₀.generator d)
        (P.G₁.generator d) (P.GT.generator d) fun u₀ u₁ v₀ w₁ z =>
          P.bb1SimCoreWith (P.G₀.uniformExp d) A n d u₀ u₁ v₀ w₁ z bit))
      (ProbComp.eval (dbdhRealExperiment (P.G₀.order d) (P.G₀.generator d)
        (P.G₁.generator d) (P.GT.generator d) fun u₀ u₁ v₀ w₁ z =>
          P.bb1SimCore A n d u₀ u₁ v₀ w₁ z bit))
      (((1 + Q₁ + Q₂ : ℕ) : ℝ≥0∞) * (1 / 2 ^ n : ℝ≥0∞)) := by
    rw [eval_dbdhRealExperiment, eval_dbdhRealExperiment]
    refine CloseTo.bind_right (PMF.uniformOfFintype (ZMod (P.G₀.order d))) fun α _ =>
      CloseTo.bind_right (PMF.uniformOfFintype (ZMod (P.G₀.order d))) fun β _ =>
        CloseTo.bind_right (PMF.uniformOfFintype (ZMod (P.G₀.order d))) fun γ _ =>
          (P.closeTo_bb1SimCoreWith description bit n _ _ _ _ _ hB).symm
  refine (h1.trans h2).mono (le_of_eq ?_)
  push_cast; ring

/-- Concrete selective-ID security bound for word-level `BB1`: the two-world advantage of every
uniform strict (oracle) PPT selective adversary `A` is at most twice the `DecisionBDH` advantage
of `P.bb1ToDBDH A` plus a `PolynomiallyBounded / 2 ^ n` term for `sampleExp`. The factor `2`
converts the two-world advantage to the `|Pr[b = b'] - 1/2|` of [BonehBoyen2011], Theorem 4.1. -/
theorem advantage_bb1WordIBE_le_dbdh (P : FullDecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc)
    (hdescription : PolynomiallyBounded fun n => (P.G₀.encDesc (description n)).length)
    {A : SelectiveIBEAdversaryOf (List Bool)} (hA : A.IsPPT encBits) :
    ∃ Q : ℕ → ℕ, PolynomiallyBounded Q ∧ ∀ n : ℕ,
      Game.advantage
        (ProbComp.eval (Encryption.privateIBEGameOn (P.bb1Valid description)
          (P.bb1WordIBE description) A.toAdaptive.toPrivate false n))
        (ProbComp.eval (Encryption.privateIBEGameOn (P.bb1Valid description)
          (P.bb1WordIBE description) A.toAdaptive.toPrivate true n)) ≤
        2 * Game.advantage
          (P.dbdhRealGame (fun m => PMF.pure (description m)) (P.bb1ToDBDH A) n)
          (P.dbdhRandomGame (fun m => PMF.pure (description m)) (P.bb1ToDBDH A) n) +
          (Q n : ℝ≥0) / 2 ^ n := by
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hB⟩ := P.exists_bb1QueryBounds description hdescription hA
  refine ⟨fun n => 10 + 4 * Q₁ n + 4 * Q₂ n, by fun_prop, fun n => ?_⟩
  let g : Bool → Game := fun bit =>
    ProbComp.eval (dbdhRealExperiment (P.G₀.order (description n))
      (P.G₀.generator (description n)) (P.G₁.generator (description n))
      (P.GT.generator (description n)) fun u₀ u₁ v₀ w₁ z =>
        P.bb1SimCore A n (description n) u₀ u₁ v₀ w₁ z bit)
  have hct (bit : Bool) : Game.advantage (P.bb1WordGameOn description A bit n) (g bit) ≤
      ((5 + 2 * Q₁ n + 2 * Q₂ n : ℕ) : ℝ≥0) / 2 ^ n := by
    have hc := Game.closeTo_iff_coe_advantage_le.mp
      (P.closeTo_bb1WordGameOn_dbdhReal description bit n (hB n))
    rw [← ENNReal.coe_natCast, show (1 / 2 ^ n : ℝ≥0∞) = ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) by
      rw [ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_one, ENNReal.coe_pow,
        ENNReal.coe_ofNat], ← ENNReal.coe_mul, mul_one_div, ENNReal.coe_le_coe] at hc
    exact hc
  have hdbdh : Game.advantage (g false) (g true) =
      2 * Game.advantage
        (P.dbdhRealGame (fun m => PMF.pure (description m)) (P.bb1ToDBDH A) n)
        (P.dbdhRandomGame (fun m => PMF.pure (description m)) (P.bb1ToDBDH A) n) := by
    rw [Game.advantage_eq_two_mul_guessingAdvantage_uniform_bool_beq g,
      Game.guessingAdvantage,
      ← P.eval_dbdhRealGame_bb1ToDBDH description A n,
      P.eval_dbdhRandomGame_bb1ToDBDH _ A n]
  have htri := ((Game.advantage_triangle _ (g false) _).trans
    (add_le_add le_rfl (Game.advantage_triangle _ (g true) _))).trans
    (add_le_add (hct false) (add_le_add (le_of_eq hdbdh)
      ((Game.advantage_comm _ _).trans_le (hct true))))
  refine htri.trans (le_of_eq ?_)
  dsimp only
  push_cast
  ring

/-- Selective-ID security (`IBESelectiveOn`) of the word-level `BB1` scheme `bb1WordIBE` in the
standard model under `PairingGroupFamily.DecisionBDH`: the depth-`1` case of [BonehBoyen2011],
Theorem 4.1 (Section 4.2), with identities ranging over all residues modulo `q`, group parameters
fixed by `description`, and exponents drawn by `sampleExp`. The module docstring compares the
statement with the source; the hybrid variant `E_BB` of [BonehShoup2023], Theorem 15.7, is open
(#5739). -/
theorem bb1WordIBE_ibeSelectiveOn (P : FullDecodablePairingGroupFamily)
    {description : ℕ → P.G₀.Desc}
    (hDBDH : P.DecisionBDH fun n => PMF.pure (description n))
    (hdescription : PolynomiallyBounded fun n => (P.G₀.encDesc (description n)).length) :
    Encryption.IBESelectiveOn (P.bb1Valid description) encBits (P.bb1WordIBE description) := by
  intro A hA
  obtain ⟨Q, hQ, hle⟩ := P.advantage_bb1WordIBE_le_dbdh description hdescription hA
  have hneglDBDH : Negligible fun n =>
      Game.advantage
        (P.dbdhRealGame (fun m => PMF.pure (description m)) (P.bb1ToDBDH A) n)
        (P.dbdhRandomGame (fun m => PMF.pure (description m)) (P.bb1ToDBDH A) n) :=
    hDBDH (P.bb1ToDBDH A) (P.isPPT_bb1ToDBDH hA)
  have hneglQ : Negligible fun n => (Q n : ℝ≥0) / 2 ^ n :=
    Negligible.polynomiallyBounded_div hQ negligible_inv_two_pow
  exact negligible_of_le (((hneglDBDH.const_mul 2).add hneglQ)) hle

end FullDecodablePairingGroupFamily

end Cslib.Crypto
