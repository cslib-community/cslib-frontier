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
# Selective-ID Security of Boneh–Boyen (`BB1`) IBE under Decision BDH

This module proves that the word-level Boneh–Boyen IBE scheme `bb1WordIBE` is selectively secure
(`IBESelectiveOn`) in the standard model under `PairingGroupFamily.DecisionBDH` (Boneh–Boyen,
EUROCRYPT 2004, Section 4; see also [BonehShoup2023], Section 15.6.3, Theorem 15.7).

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

When `z = (α * β * γ) • gT`, `guess` matches Attack Game 15.7 (`eval_privateIBEGameOn_toAdaptive`)
up to `sampleExp` statistical error. When `z = δ_rand • gT` is uniform in `GT`, `m_bit + z` is a
one-time pad independent of `bit`, so the distinguisher outputs `true` with probability `1 / 2`.

## Main definitions

* `Cslib.Crypto.FullDecodablePairingGroupFamily.bb1ToDBDH`: explicit uniform strict-PPT
  Decision BDH distinguisher reduced from a selective `BB1` adversary.

## Main results

* `Cslib.Crypto.FullDecodablePairingGroupFamily.isPPT_bb1ToDBDH`: uniform strict-PPT certificate
  for `bb1ToDBDH`.
* `Cslib.Crypto.FullDecodablePairingGroupFamily.advantage_bb1WordIBE_le_dbdh`: concrete advantage
  bound against `DecisionBDH`.
* `Cslib.Crypto.FullDecodablePairingGroupFamily.bb1WordIBE_ibeSelectiveOn`: asymptotic selective
  security (`IBESelectiveOn`) of `bb1WordIBE` under `P.DecisionBDH`.

## References

* D. Boneh, X. Boyen, *Efficient Selective-ID Secure Identity-Based Encryption Without Random
  Oracles*, EUROCRYPT 2004, Section 4.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 15.6.
-/

public section

namespace Cslib.Crypto

open Probability Encryption Turing.MultiTapeTM
open scoped ENNReal NNReal

namespace FullDecodablePairingGroupFamily

/-! ### Simulator words, key-extraction handler, and `DecisionBDH` distinguisher -/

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
@[expose] def bb1SimMPK (P : PairingGroupFamily) (d : P.G₀.Desc)
    (u₀W u₁W v₀W idStarW : List Bool) (δSim : ℕ) : List Bool :=
  let q := P.G₀.order d
  let negIdStar := q - ofBits idStarW % q
  let g₀W := P.G₀.encode d (P.G₀.generator d)
  let g₁W := P.G₁.encode d (P.G₁.generator d)
  let h₀W := P.G₀.add (d, P.G₀.smul (d, negIdStar, u₀W), P.G₀.smul (d, δSim, g₀W))
  let h₁W := P.G₁.add (d, P.G₁.smul (d, negIdStar, u₁W), P.G₁.smul (d, δSim, g₁W))
  let e₁₂W := P.pairEncoded (d, v₀W, u₁W)
  enc5Bits (u₀W, u₁W, h₀W, h₁W, e₁₂W)

private noncomputable def bb1SimKeyProb (P : PairingGroupFamily) (ctx : BB1SimCtx P)
    (idW : List Bool) : ProbComp (List Bool) :=
  if bb1IsValidId P ctx.groupParameters idW && !(idW == ctx.idStarWord) then do
    let d := ctx.groupParameters
    let q := P.G₀.order d
    let rTilde ← P.G₀.sampleExp ctx.secParam d
    let idNat := ofBits idW
    let idStarNat := ofBits ctx.idStarWord
    let negIdStar := q - idStarNat % q
    let diffNat := (negIdStar + idNat) % q
    let diffInv := BinaryGcd.modInv diffNat q
    let negDeltaInv := q - (ctx.deltaSim % q * diffInv) % q
    let negInv := q - diffInv % q
    let g₀W := P.G₀.encode d (P.G₀.generator d)
    let h₀W := P.G₀.add (d, P.G₀.smul (d, negIdStar, ctx.leftZeroWord),
      P.G₀.smul (d, ctx.deltaSim, g₀W))
    let idG₁₀PlusH₀ := P.G₀.add (d, P.G₀.smul (d, idNat, ctx.leftZeroWord), h₀W)
    let d₀W := P.G₀.add (d, P.G₀.smul (d, negDeltaInv, ctx.rightZeroWord),
      P.G₀.smul (d, rTilde, idG₁₀PlusH₀))
    let d₁W := P.G₀.add (d, P.G₀.smul (d, negInv, ctx.rightZeroWord),
      P.G₀.smul (d, rTilde, g₀W))
    return enc2Bits (d₀W, d₁W)
  else
    return []

private noncomputable def bb1SimKeyHandler (P : PairingGroupFamily) (ctx : BB1SimCtx P) :
    Unit × List Bool → StateT Bool ProbComp (List Bool) :=
  fun request queriedStar => do
    let skW ← bb1SimKeyProb P ctx request.2
    return (skW, queriedStar || (request.2 == ctx.idStarWord))

/-- Core simulator producing the adversary's challenge guess (or `false` on an inadmissible target
or identity query collision) for a candidate bit `bit` and DBDH input `(u₀, u₁, v₀, w₁, z)`. -/
noncomputable def bb1SimCore (P : FullDecodablePairingGroupFamily)
    (A : SelectiveIBEAdversaryOf (List Bool)) (n : ℕ) (d : P.G₀.Desc)
    (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d) (w₁ : P.G₁.Carrier d)
    (z : P.GT.Carrier d) (bit : Bool) : ProbComp Bool := do
  let t ← A.target n
  let δSim ← P.G₀.sampleExp n d
  if !bb1IsValidId P.toPairingGroupFamily d t.1 then
    return false
  else
    let u₀W := P.G₀.encode d u₀
    let u₁W := P.G₁.encode d u₁
    let v₀W := P.G₀.encode d v₀
    let mpkW := bb1SimMPK P.toPairingGroupFamily d u₀W u₁W v₀W t.1 δSim
    let ctx : BB1SimCtx P.toPairingGroupFamily := ⟨n, d, t.1, u₀W, v₀W, δSim⟩
    let out₁ ← (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (bb1SimKeyHandler P.toPairingGroupFamily ctx))
      (A.choose n t.2 mpkW)).run false
    match out₁.1 with
    | ((m₀, m₁), state) =>
      if P.isElemT (d, m₀) && P.isElemT (d, m₁) then
        let mW := if bit then m₁ else m₀
        let c₀W := P.GT.add (d, mW, P.GT.encode d z)
        let c₁W := P.G₁.encode d w₁
        let c₂W := P.G₁.smul (d, δSim, c₁W)
        let ctW := enc3Bits (c₀W, c₁W, c₂W)
        let out₂ ← (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (bb1SimKeyHandler P.toPairingGroupFamily ctx))
          (A.guess n state ctW)).run out₁.2
        return out₂.1 && !out₂.2
      else
        return false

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
  exact computableInPolyTime_enc5Bits (hu₀.prod (hu₁.prod (hh₀.prod (hh₁.prod he₁₂))))

private theorem isPPTOn_bb1SimKeyProb_ok (P : PairingGroupFamily) :
    IsPPTOn (encProd (encBB1SimCtx P) encBits) encBits
      (fun x : BB1SimCtx P × List Bool => do
        let d := x.1.groupParameters
        let q := P.G₀.order d
        let rTilde ← P.G₀.sampleExp x.1.secParam d
        let idNat := ofBits x.2
        let idStarNat := ofBits x.1.idStarWord
        let negIdStar := q - idStarNat % q
        let diffNat := (negIdStar + idNat) % q
        let diffInv := BinaryGcd.modInv diffNat q
        let negDeltaInv := q - (x.1.deltaSim % q * diffInv) % q
        let negInv := q - diffInv % q
        let g₀W := P.G₀.encode d (P.G₀.generator d)
        let h₀W := P.G₀.add (d, P.G₀.smul (d, negIdStar, x.1.leftZeroWord),
          P.G₀.smul (d, x.1.deltaSim, g₀W))
        let idG₁₀PlusH₀ := P.G₀.add (d, P.G₀.smul (d, idNat, x.1.leftZeroWord), h₀W)
        let d₀W := P.G₀.add (d, P.G₀.smul (d, negDeltaInv, x.1.rightZeroWord),
          P.G₀.smul (d, rTilde, idG₁₀PlusH₀))
        let d₁W := P.G₀.add (d, P.G₀.smul (d, negInv, x.1.rightZeroWord),
          P.G₀.smul (d, rTilde, g₀W))
        return enc2Bits (d₀W, d₁W)) := by
  refine (P.G₀.isPPTOn_sampleExp (by fun_prop) (by fun_prop)).bind_with ?_
  let E := encProd (encProd (encBB1SimCtx P) encBits) encNat
  have hd : ComputableInPolyTime (fun p : (BB1SimCtx P × List Bool) × ℕ =>
      p.1.1.groupParameters) E P.G₀.encDesc := by fun_prop
  have hq := P.G₀.computableInPolyTime_order.comp hd
  have hu₀ : ComputableInPolyTime (fun p : _ => p.1.1.leftZeroWord) E encBits := by fun_prop
  have hv₀ : ComputableInPolyTime (fun p : _ => p.1.1.rightZeroWord) E encBits := by fun_prop
  have hδ : ComputableInPolyTime (fun p : _ => p.1.1.deltaSim) E encNat := by fun_prop
  have hr : ComputableInPolyTime (fun p : _ => p.2) E encNat := by fun_prop
  have hid : ComputableInPolyTime (fun p : _ => ofBits p.1.2) E encNat :=
    Decoder.nat.computableInPolyTime.comp (by fun_prop)
  have hidStar : ComputableInPolyTime (fun p : _ => ofBits p.1.1.idStarWord) E encNat :=
    Decoder.nat.computableInPolyTime.comp (by fun_prop)
  have hnegIdStar := hq.binary_sub' (hidStar.binary_mod' hq)
  have hdiffInv := ((hnegIdStar.binary_add' hid).binary_mod' hq).binary_modInv' hq
  have hnegDeltaInv := hq.binary_sub' (((hδ.binary_mod' hq).binary_mul' hdiffInv).binary_mod' hq)
  have hnegInv := hq.binary_sub' (hdiffInv.binary_mod' hq)
  have hg₀ := P.G₀.computableInPolyTime_encode_generator hd
  have hh₀ := P.G₀.computableInPolyTime_add_comp hd
    (P.G₀.computableInPolyTime_smul_comp hd hnegIdStar hu₀)
    (P.G₀.computableInPolyTime_smul_comp hd hδ hg₀)
  have hidH₀ := P.G₀.computableInPolyTime_add_comp hd
    (P.G₀.computableInPolyTime_smul_comp hd hid hu₀) hh₀
  have hd₀ := P.G₀.computableInPolyTime_add_comp hd
    (P.G₀.computableInPolyTime_smul_comp hd hnegDeltaInv hv₀)
    (P.G₀.computableInPolyTime_smul_comp hd hr hidH₀)
  have hd₁ := P.G₀.computableInPolyTime_add_comp hd
    (P.G₀.computableInPolyTime_smul_comp hd hnegInv hv₀)
    (P.G₀.computableInPolyTime_smul_comp hd hr hg₀)
  exact (computableInPolyTime_enc2Bits (hd₀.prod hd₁)).isPPTOn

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
  exact ((isPPTOn_bb1SimKeyProb_ok P).cond hcond
    (ComputableInPolyTime.const ([] : List Bool)).isPPTOn).congr fun _ => rfl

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
    simp only [bb1SimKeyHandler, ProbComp.eval_bind, ProbComp.eval_pure,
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

private theorem isPPTOn_bb1SimCore_tail (P : FullDecodablePairingGroupFamily)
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
      if P.isElemT (q.1.1.1.1.groupParameters, q.2.1.1.1) &&
          P.isElemT (q.1.1.1.1.groupParameters, q.2.1.1.2) then do
        let b₂ ← (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (bb1SimKeyHandler P.toPairingGroupFamily
              ⟨q.1.1.1.1.secParam, q.1.1.1.1.groupParameters, q.1.1.2.1,
                P.G₀.encode _ q.1.1.1.1.leftZero, P.G₀.encode _ q.1.1.1.1.rightZero, q.1.2⟩))
          (A.guess q.1.1.1.1.secParam q.2.1.2
            (enc3Bits (P.GT.add (q.1.1.1.1.groupParameters,
                if q.1.1.1.2 then q.2.1.1.2 else q.2.1.1.1,
                P.GT.encode _ q.1.1.1.1.candidateTarget),
              P.G₁.encode _ q.1.1.1.1.thirdOne,
              P.G₁.smul (q.1.1.1.1.groupParameters, q.1.2,
                P.G₁.encode _ q.1.1.1.1.thirdOne))))).run q.2.2
        return b₂.1 && !b₂.2
      else return false := by
  let E0 := encProd P.encDBDHInput encBool
  let E2 := encProd (encProd E0 (encProd encBits encBits)) encNat
  let E3 := encProd E2 (encProd (encChoiceOut encBits) encBool)
  have hf3 : ComputableInPolyTime (fun q : _ => q.1) E3 E2 := by fun_prop
  have hflat3 := hflat2.comp hf3
  have hcond2 := ComputableInPolyTime.bool_and'
    (P.computableInPolyTime_isElemT_app hflat3.snd'.fst'
      (by fun_prop : ComputableInPolyTime (fun q : _ => q.2.1.1.1) E3 encBits))
    (P.computableInPolyTime_isElemT_app hflat3.snd'.fst'
      (by fun_prop : ComputableInPolyTime (fun q : _ => q.2.1.1.2) E3 encBits))
  refine IsPPTOn.cond hcond2 ?_ (ComputableInPolyTime.const false).isPPTOn
  have hbit : ComputableInPolyTime (fun q : _ => q.1.1.1.2) E3 encBool := by fun_prop
  have hc₀ := P.GT.computableInPolyTime_add.comp (hflat3.snd'.fst'.prod
    ((hbit.ite (by fun_prop : ComputableInPolyTime (fun q : _ => q.2.1.1.2) E3 encBits)
      (by fun_prop : ComputableInPolyTime (fun q : _ => q.2.1.1.1) E3 encBits)).prod
      hflat3.snd'.snd'.snd'.snd'.snd'.snd'))
  have hc₁ := hflat3.snd'.snd'.snd'.snd'.snd'.fst'
  have hc₂ := P.G₁.computableInPolyTime_smul.comp (hflat3.snd'.fst'.prod
    ((by fun_prop : ComputableInPolyTime (fun q : _ => q.1.2) E3 encNat).prod hc₁))
  have hprep2 : ComputableInPolyTime (fun q : _ => (q.1.1.1.1.secParam, q.2.1.2,
      enc3Bits (P.GT.add (q.1.1.1.1.groupParameters,
          if q.1.1.1.2 then q.2.1.1.2 else q.2.1.1.1,
          P.GT.encode _ q.1.1.1.1.candidateTarget),
        P.G₁.encode _ q.1.1.1.1.thirdOne,
        P.G₁.smul (q.1.1.1.1.groupParameters, q.1.2, P.G₁.encode _ q.1.1.1.1.thirdOne))))
      E3 encGuessInput :=
    hflat3.fst'.prod ((by fun_prop : ComputableInPolyTime (fun q : _ => q.2.1.2) E3 encBits).prod
      (computableInPolyTime_enc3Bits (hc₀.prod (hc₁.prod hc₂))))
  let E4 := encProd E3 (encProd encBool encBool)
  exact (isPPTOn_run_bb1SimKeyHandler P.toPairingGroupFamily (hctx1.comp hf3) hprep2 hA.guess
    (by fun_prop)).bind_with (ComputableInPolyTime.bool_and'
      (by fun_prop : ComputableInPolyTime (fun r : _ => r.2.1) E4 encBool)
      (ComputableInPolyTime.bool_not.comp
        (by fun_prop : ComputableInPolyTime (fun r : _ => r.2.2) E4 encBool))).isPPTOn

private theorem isPPTOn_bb1SimCore (P : FullDecodablePairingGroupFamily)
    {A : SelectiveIBEAdversaryOf (List Bool)} (hA : A.IsPPT encBits) :
    IsPPTOn (encProd P.encDBDHInput encBool) encBool (fun x =>
      P.bb1SimCore A x.1.secParam x.1.groupParameters x.1.leftZero x.1.leftOne x.1.rightZero
        x.1.thirdOne x.1.candidateTarget x.2) := by
  unfold bb1SimCore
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
    (isPPTOn_bb1SimCore_tail P hA hflat2 hctx1)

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

/-! ### Ideal uniform-exponent schemes and exact abort-on-challenge invariance -/

private noncomputable def bb1IdealSetup (P : FullDecodablePairingGroupFamily) (d : P.G₀.Desc) :
    ProbComp (List Bool × List Bool) := do
  let α ← ProbComp.uniform (ZMod (P.G₀.order d))
  let β ← ProbComp.uniform (ZMod (P.G₀.order d))
  let δ ← ProbComp.uniform (ZMod (P.G₀.order d))
  let g₀W := P.G₀.encode d (P.G₀.generator d)
  let g₁W := P.G₁.encode d (P.G₁.generator d)
  let g₁₀W := P.G₀.smul (d, α.val, g₀W)
  let g₁₁W := P.G₁.smul (d, α.val, g₁W)
  let h₀W := P.G₀.smul (d, δ.val, g₀W)
  let h₁W := P.G₁.smul (d, δ.val, g₁W)
  let e₁₂W := P.pairEncoded (d, P.G₀.smul (d, β.val, g₀W), g₁₁W)
  let msk₀W := P.G₀.smul (d, β.val, g₁₀W)
  return (enc5Bits (g₁₀W, g₁₁W, h₀W, h₁W, e₁₂W), enc3Bits (msk₀W, g₁₀W, h₀W))

private noncomputable def bb1IdealKeyGen (P : FullDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (mskW idW : List Bool) : ProbComp (List Bool) :=
  let (msk₀W, g₁₀W, h₀W) := dec3Bits mskW
  if bb1IsValidId P.toPairingGroupFamily d idW &&
      mskW == enc3Bits (msk₀W, g₁₀W, h₀W) && P.isElem₀ (d, msk₀W) &&
      P.isElem₀ (d, g₁₀W) && P.isElem₀ (d, h₀W) then do
    let r ← ProbComp.uniform (ZMod (P.G₀.order d))
    let g₀W := P.G₀.encode d (P.G₀.generator d)
    let id := ofBits idW
    let d₀W := P.G₀.add (d, msk₀W, P.G₀.smul (d, r.val,
      P.G₀.add (d, P.G₀.smul (d, id, g₁₀W), h₀W)))
    let d₁W := P.G₀.smul (d, r.val, g₀W)
    return enc2Bits (d₀W, d₁W)
  else
    return []

private noncomputable def bb1IdealEncrypt (P : FullDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (mpkW idW mW : List Bool) : ProbComp (List Bool) :=
  let (g₁₀W, g₁₁W, h₀W, h₁W, e₁₂W) := dec5Bits mpkW
  if bb1IsValidId P.toPairingGroupFamily d idW && P.isElemT (d, mW) &&
      mpkW == enc5Bits (g₁₀W, g₁₁W, h₀W, h₁W, e₁₂W) && P.isElem₀ (d, g₁₀W) &&
      P.isElem₁ (d, g₁₁W) && P.isElem₀ (d, h₀W) && P.isElem₁ (d, h₁W) &&
      P.isElemT (d, e₁₂W) then do
    let s ← ProbComp.uniform (ZMod (P.G₀.order d))
    let g₁W := P.G₁.encode d (P.G₁.generator d)
    let id := ofBits idW
    let c₀W := P.GT.add (d, mW, P.GT.smul (d, s.val, e₁₂W))
    let c₁W := P.G₁.smul (d, s.val, g₁W)
    let c₂W := P.G₁.smul (d, s.val, P.G₁.add (d, P.G₁.smul (d, id, g₁₁W), h₁W))
    return enc3Bits (c₀W, c₁W, c₂W)
  else
    return []

private noncomputable def bb1IdealSimKeyProb (P : PairingGroupFamily) (d : P.G₀.Desc)
    (idStarW u₀W v₀W : List Bool) (δSim : ZMod (P.G₀.order d)) (idW : List Bool) :
    ProbComp (List Bool) :=
  let q := P.G₀.order d
  if bb1IsValidId P d idW && !(idW == idStarW) then do
    let rTilde ← ProbComp.uniform (ZMod q)
    let idNat := ofBits idW
    let idStarNat := ofBits idStarW
    let negIdStar := q - idStarNat % q
    let diffNat := (negIdStar + idNat) % q
    let diffInv := BinaryGcd.modInv diffNat q
    let negDeltaInv := q - (δSim.val % q * diffInv) % q
    let negInv := q - diffInv % q
    let g₀W := P.G₀.encode d (P.G₀.generator d)
    let h₀W := P.G₀.add (d, P.G₀.smul (d, negIdStar, u₀W), P.G₀.smul (d, δSim.val, g₀W))
    let idG₁₀PlusH₀ := P.G₀.add (d, P.G₀.smul (d, idNat, u₀W), h₀W)
    let d₀W := P.G₀.add (d, P.G₀.smul (d, negDeltaInv, v₀W),
      P.G₀.smul (d, rTilde.val, idG₁₀PlusH₀))
    let d₁W := P.G₀.add (d, P.G₀.smul (d, negInv, v₀W), P.G₀.smul (d, rTilde.val, g₀W))
    return enc2Bits (d₀W, d₁W)
  else
    return []

private noncomputable def bb1IdealSimKeyHandler (P : PairingGroupFamily) (d : P.G₀.Desc)
    (idStarW u₀W v₀W : List Bool) (δSim : ZMod (P.G₀.order d)) :
    Unit × List Bool → StateT Bool ProbComp (List Bool) :=
  fun request queriedStar => do
    let skW ← bb1IdealSimKeyProb P d idStarW u₀W v₀W δSim request.2
    return (skW, queriedStar || (request.2 == idStarW))

private theorem eval_bb1IdealKeyGen_eq_idealSimKeyProb (P : FullDecodablePairingGroupFamily)
    (d : P.G₀.Desc) (α β δSim : ZMod (P.G₀.order d)) {idStarW idW : List Bool}
    (hidStar : bb1IsValidId P.toPairingGroupFamily d idStarW = true) (hne : idW ≠ idStarW) :
    let u₀W := P.G₀.encode d (α • P.G₀.generator d)
    let v₀W := P.G₀.encode d (β • P.G₀.generator d)
    let h₀ := (-((ofBits idStarW : ZMod (P.G₀.order d)) * α) + δSim) • P.G₀.generator d
    let mskW := enc3Bits (P.G₀.encode d ((α * β) • P.G₀.generator d), u₀W, P.G₀.encode d h₀)
    ProbComp.eval (P.bb1IdealKeyGen d mskW idW) =
      ProbComp.eval (bb1IdealSimKeyProb P.toPairingGroupFamily d idStarW u₀W v₀W δSim idW) := by
  intro u₀W v₀W h₀ mskW
  by_cases hid : bb1IsValidId P.toPairingGroupFamily d idW = true
  · dsimp only [bb1IdealKeyGen, bb1IdealSimKeyProb, mskW, u₀W, v₀W, h₀]
    rw [dec3Bits_enc3Bits]
    have hneBool : (idW == idStarW) = false := beq_false_of_ne hne
    simp only [hid, beq_self_eq_true, isElem₀_encode, Bool.and_self, hneBool, Bool.not_false,
      ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    set off : ZMod (P.G₀.order d) :=
      -(β * ((ofBits idW : ZMod (P.G₀.order d)) - (ofBits idStarW : ZMod (P.G₀.order d)))⁻¹)
    rw [← PMF.uniformOfFintype_bind_equiv (Equiv.addLeft off)]
    refine congrArg _ (funext fun rTilde => congrArg PMF.pure (congrArg enc2Bits ?_))
    have halg := bb1SimKey_algebra P.toPairingGroupFamily d α β δSim hidStar hid hne rTilde
    have hidStarCast : ((P.G₀.order d - ofBits idStarW % P.G₀.order d : ℕ) :
        ZMod (P.G₀.order d)) = -(ofBits idStarW : ZMod (P.G₀.order d)) :=
      ZMod.natCast_sub_mod_eq_neg _ _
    have hh₀W : P.G₀.add (d, P.G₀.smul (d, P.G₀.order d - ofBits idStarW % P.G₀.order d, u₀W),
        P.G₀.smul (d, δSim.val, P.G₀.encode d (P.G₀.generator d))) = P.G₀.encode d h₀ := by
      simp only [u₀W, P.G₀.smul_encode, P.G₀.add_encode, hidStarCast, ZMod.natCast_zmod_val,
        smul_smul, ← add_smul, neg_mul, h₀]
    dsimp only [u₀W] at hh₀W
    rw [hh₀W]
    simp only [Equiv.coe_addLeft, off, P.G₀.smul_encode, P.G₀.add_encode,
      ZMod.natCast_zmod_val, neg_mul] at halg ⊢
    exact Prod.ext (congrArg (P.G₀.encode d) halg.1.symm) (congrArg (P.G₀.encode d) halg.2.symm)
  · have hfalse : bb1IsValidId P.toPairingGroupFamily d idW = false :=
      Bool.eq_false_iff.mpr hid
    simp [bb1IdealKeyGen, bb1IdealSimKeyProb, hfalse]

private theorem pmf_bind_const_of_support {α β : Type*} (p : PMF α) (f : α → PMF β)
    (c : PMF β) (h : ∀ a ∈ p.support, f a = c) : p.bind f = c := by
  calc p.bind f = p.bind fun _ => c := by
        ext b
        simp only [PMF.bind_apply]
        exact tsum_congr fun a => by
          by_cases ha : a ∈ p.support
          · rw [h a ha]
          · have hzero : p a = 0 := by simpa [PMF.mem_support_iff] using ha
            simp [hzero]
    _ = c := PMF.bind_const p c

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
      exact pmf_bind_const_of_support _ _ _ fun res hres => by
        rw [hstep ((), qIdW) queried res hres]
        exact ih res.1 (by simp only [List.contains_cons, hmem, Bool.or_true])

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
      exact pmf_bind_const_of_support _ _ _ fun res hres => by rw [hstep _ res hres]; exact ih res.1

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

private theorem bb1IdealSimKeyHandler_snd_true (P : PairingGroupFamily) (d : P.G₀.Desc)
    (idStarW u₀W v₀W : List Bool) (δSim : ZMod (P.G₀.order d))
    (q : Unit × List Bool) (res : List Bool × Bool)
    (hres : res ∈ (ProbComp.eval (bb1IdealSimKeyHandler P d idStarW u₀W v₀W δSim q true)).support) :
    res.2 = true := by
  simp only [bb1IdealSimKeyHandler, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Bool.true_or] at hres
  obtain ⟨_, _, rfl⟩ := hres
  rfl

private theorem eval_run_idealKey_hit_eq {γ : Type}
    (P : FullDecodablePairingGroupFamily) (d : P.G₀.Desc) (idStarW u₀W v₀W : List Bool)
    (δSim : ZMod (P.G₀.order d)) (mskW : List Bool)
    (cont : List Bool → WordOracleComp Unit γ) (queried : List (List Bool))
    (post : γ → Bool → PMF Bool) (hpost : ∀ x, post x true = PMF.pure false) :
    ((ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (SignatureScheme.signingOracleOf (P.bb1IdealKeyGen d) mskW))
      (OracleComp.query (Sum.inr ((), idStarW)) >>= cont)).run queried)).bind
      fun out => post out.1 (out.2.contains idStarW)) =
    ((ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (bb1IdealSimKeyHandler P.toPairingGroupFamily d idStarW u₀W v₀W δSim))
      (OracleComp.query (Sum.inr ((), idStarW)) >>= cont)).run false)).bind
      fun out => post out.1 out.2) := by
  simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
    ProbComp.eval_bind, PMF.bind_bind]
  dsimp only [OracleComp.sumHandler, StateT.run]
  have hl : ((ProbComp.eval (SignatureScheme.signingOracleOf (P.bb1IdealKeyGen d) mskW
      ((), idStarW) queried)).bind fun res =>
      (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (SignatureScheme.signingOracleOf (P.bb1IdealKeyGen d) mskW))
        (cont res.1)).run res.2)).bind
        fun out => post out.1 (out.2.contains idStarW)) = PMF.pure false :=
    pmf_bind_const_of_support _ _ _ fun res hres => by
      rw [signingOracleOf_snd_eq _ _ _ _ hres]
      exact eval_run_contains_eq_pure_false (signingOracleOf_snd_eq mskW) (cont res.1) idStarW
        (by simp) post hpost
  have hr : ((ProbComp.eval (bb1IdealSimKeyHandler P.toPairingGroupFamily d idStarW u₀W v₀W
      δSim ((), idStarW) false)).bind fun res =>
      (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (bb1IdealSimKeyHandler P.toPairingGroupFamily d idStarW u₀W v₀W δSim))
        (cont res.1)).run res.2)).bind
        fun out => post out.1 out.2) = PMF.pure false :=
    pmf_bind_const_of_support _ _ _ fun res hres => by
      simp only [bb1IdealSimKeyHandler, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, beq_self_eq_true,
        Bool.false_or] at hres
      obtain ⟨skVal, _, hresEq⟩ := hres
      rw [hresEq]
      exact eval_run_bool_eq_pure_false
        (bb1IdealSimKeyHandler_snd_true P.toPairingGroupFamily d idStarW u₀W v₀W δSim)
        (cont skVal) post hpost
  exact hl.trans hr.symm

private theorem eval_run_idealKey_eq_idealSimKey {γ : Type}
    (P : FullDecodablePairingGroupFamily) (d : P.G₀.Desc) (α β δSim : ZMod (P.G₀.order d))
    {idStarW : List Bool} (hidStar : bb1IsValidId P.toPairingGroupFamily d idStarW = true)
    (prog : WordOracleComp Unit γ) (queried : List (List Bool))
    (post : γ → Bool → PMF Bool) (hpost : ∀ x, post x true = PMF.pure false) :
    let u₀W := P.G₀.encode d (α • P.G₀.generator d)
    let v₀W := P.G₀.encode d (β • P.G₀.generator d)
    let h₀ := (-((ofBits idStarW : ZMod (P.G₀.order d)) * α) + δSim) • P.G₀.generator d
    let mskW := enc3Bits (P.G₀.encode d ((α * β) • P.G₀.generator d), u₀W, P.G₀.encode d h₀)
    ((ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (SignatureScheme.signingOracleOf (P.bb1IdealKeyGen d) mskW))
      prog).run queried)).bind fun out => post out.1 (out.2.contains idStarW)) =
    ((ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (bb1IdealSimKeyHandler P.toPairingGroupFamily d idStarW u₀W v₀W δSim))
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
          exact eval_run_idealKey_hit_eq P d qIdW u₀W v₀W δSim mskW cont queried post hpost
        · have hneBool : (qIdW == idStarW) = false := beq_false_of_ne heq
          have hprob := P.eval_bb1IdealKeyGen_eq_idealSimKeyProb d α β δSim hidStar heq
          simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
            ProbComp.eval_bind]
          dsimp only [OracleComp.sumHandler, SignatureScheme.signingOracleOf,
            SignatureScheme.signingOracleOn, bb1IdealSimKeyHandler, StateT.run]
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
          (bb1IdealSimKeyHandler_snd_true P.toPairingGroupFamily d idStarW u₀W v₀W δSim)
          _ post hpost]

/-! ### Equivalence of `bb1IdealGame` and `bb1IdealSimCore` -/

private noncomputable def bb1WordGameOn (P : FullDecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) (A : SelectiveIBEAdversaryOf (List Bool))
    (bit : Bool) (n : ℕ) : Game :=
  ProbComp.eval (privateIBEGameOn (P.bb1Valid description) (P.bb1WordIBE description)
    A.toAdaptive.toPrivate bit n)

private noncomputable def bb1IdealGame (P : FullDecodablePairingGroupFamily)
    (d : P.G₀.Desc) (A : SelectiveIBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ) : Game :=
  ProbComp.eval do
    let t ← A.target n
    let keys ← P.bb1IdealSetup d
    let out₁ ← (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (SignatureScheme.signingOracleOf (P.bb1IdealKeyGen d) keys.2))
      (A.choose n t.2 keys.1)).run []
    match out₁.1 with
    | ((m₀, m₁), state) =>
      if bb1IsValidId P.toPairingGroupFamily d t.1 &&
          P.isElemT (d, m₀) && P.isElemT (d, m₁) then do
        let ct ← P.bb1IdealEncrypt d keys.1 t.1 (if bit then m₁ else m₀)
        let out₂ ← (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (SignatureScheme.signingOracleOf (P.bb1IdealKeyGen d) keys.2))
          (A.guess n state ct)).run out₁.2
        return out₂.1 && !(out₂.2.contains t.1)
      else
        return false

private noncomputable def bb1IdealSimCore (P : FullDecodablePairingGroupFamily)
    (A : SelectiveIBEAdversaryOf (List Bool)) (n : ℕ) (d : P.G₀.Desc)
    (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d) (w₁ : P.G₁.Carrier d)
    (z : P.GT.Carrier d) (bit : Bool) : ProbComp Bool := do
  let t ← A.target n
  let δSim ← ProbComp.uniform (ZMod (P.G₀.order d))
  if !bb1IsValidId P.toPairingGroupFamily d t.1 then
    return false
  else
    let u₀W := P.G₀.encode d u₀
    let u₁W := P.G₁.encode d u₁
    let v₀W := P.G₀.encode d v₀
    let mpkW := bb1SimMPK P.toPairingGroupFamily d u₀W u₁W v₀W t.1 δSim.val
    let out₁ ← (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (bb1IdealSimKeyHandler P.toPairingGroupFamily d t.1 u₀W v₀W δSim))
      (A.choose n t.2 mpkW)).run false
    match out₁.1 with
    | ((m₀, m₁), state) =>
      if P.isElemT (d, m₀) && P.isElemT (d, m₁) then
        let mW := if bit then m₁ else m₀
        let c₀W := P.GT.add (d, mW, P.GT.encode d z)
        let c₁W := P.G₁.encode d w₁
        let c₂W := P.G₁.smul (d, δSim.val, c₁W)
        let ctW := enc3Bits (c₀W, c₁W, c₂W)
        let out₂ ← (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (bb1IdealSimKeyHandler P.toPairingGroupFamily d t.1 u₀W v₀W δSim))
          (A.guess n state ctW)).run out₁.2
        return out₂.1 && !out₂.2
      else
        return false

private theorem bb1IdealSetup_reparam (P : FullDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (idStarW : List Bool) (α β δSim : ZMod (P.G₀.order d)) :
    let δ := -((ofBits idStarW : ZMod (P.G₀.order d)) * α) + δSim
    let u₀W := P.G₀.encode d (α • P.G₀.generator d)
    let u₁W := P.G₁.encode d (α • P.G₁.generator d)
    let v₀W := P.G₀.encode d (β • P.G₀.generator d)
    let mpkW := bb1SimMPK P.toPairingGroupFamily d u₀W u₁W v₀W idStarW δSim.val
    let h₀ := δ • P.G₀.generator d
    let mskW := enc3Bits (P.G₀.encode d ((α * β) • P.G₀.generator d), u₀W, P.G₀.encode d h₀)
    (enc5Bits (P.G₀.smul (d, α.val, P.G₀.encode d (P.G₀.generator d)),
        P.G₁.smul (d, α.val, P.G₁.encode d (P.G₁.generator d)),
        P.G₀.smul (d, δ.val, P.G₀.encode d (P.G₀.generator d)),
        P.G₁.smul (d, δ.val, P.G₁.encode d (P.G₁.generator d)),
        P.pairEncoded (d, P.G₀.smul (d, β.val, P.G₀.encode d (P.G₀.generator d)),
          P.G₁.smul (d, α.val, P.G₁.encode d (P.G₁.generator d)))),
      enc3Bits (P.G₀.smul (d, β.val, P.G₀.smul (d, α.val, P.G₀.encode d (P.G₀.generator d))),
        P.G₀.smul (d, α.val, P.G₀.encode d (P.G₀.generator d)),
        P.G₀.smul (d, δ.val, P.G₀.encode d (P.G₀.generator d)))) = (mpkW, mskW) := by
  intro δ u₀W u₁W v₀W mpkW h₀ mskW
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
  dsimp only [mpkW, mskW, bb1SimMPK]
  rw [hh₀, hh₀', hh₁', he₁₂, hmsk₀]
  simp only [u₀W, u₁W, v₀W, P.G₀.smul_encode, P.G₁.smul_encode, ZMod.natCast_zmod_val, h₀]

private theorem bb1IdealEncrypt_eq_simCT (P : FullDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (idStarW : List Bool) (α β δSim γ : ZMod (P.G₀.order d)) (mW : List Bool) :
    let u₀W := P.G₀.encode d (α • P.G₀.generator d)
    let u₁W := P.G₁.encode d (α • P.G₁.generator d)
    let v₀W := P.G₀.encode d (β • P.G₀.generator d)
    let mpkW := bb1SimMPK P.toPairingGroupFamily d u₀W u₁W v₀W idStarW δSim.val
    let g₁W := P.G₁.encode d (P.G₁.generator d)
    let id := ofBits idStarW
    let c₀W := P.GT.add (d, mW, P.GT.smul (d, γ.val, (dec5Bits mpkW).2.2.2.2))
    let c₁W := P.G₁.smul (d, γ.val, g₁W)
    let c₂W := P.G₁.smul (d, γ.val, P.G₁.add (d, P.G₁.smul (d, id, (dec5Bits mpkW).2.1),
      (dec5Bits mpkW).2.2.2.1))
    enc3Bits (c₀W, c₁W, c₂W) = enc3Bits (P.GT.add (d, mW, P.GT.encode d ((α * β * γ) •
      P.GT.generator d)), P.G₁.encode d (γ • P.G₁.generator d),
      P.G₁.smul (d, δSim.val, P.G₁.encode d (γ • P.G₁.generator d))) := by
  intro u₀W u₁W v₀W mpkW g₁W id c₀W c₁W c₂W
  have hidCast : ((P.G₀.order d - ofBits idStarW % P.G₀.order d : ℕ) : ZMod (P.G₀.order d)) =
      -(ofBits idStarW : ZMod (P.G₀.order d)) := ZMod.natCast_sub_mod_eq_neg _ _
  have hc₀ : c₀W = P.GT.add (d, mW, P.GT.encode d ((α * β * γ) • P.GT.generator d)) := by
    dsimp only [c₀W, mpkW, bb1SimMPK, u₁W, v₀W]
    simp only [dec5Bits_enc5Bits, P.pairEncoded_encode, P.GT.smul_encode, ZMod.natCast_zmod_val,
      map_smul, LinearMap.smul_apply, P.pair_generator, smul_smul]
    congr 2
    ring_nf
  have hc₁ : c₁W = P.G₁.encode d (γ • P.G₁.generator d) := by
    simp only [c₁W, g₁W, P.G₁.smul_encode, ZMod.natCast_zmod_val]
  have hc₂ : c₂W = P.G₁.smul (d, δSim.val, P.G₁.encode d (γ • P.G₁.generator d)) := by
    dsimp only [c₂W, mpkW, bb1SimMPK, u₁W, id]
    rw [dec5Bits_enc5Bits]
    simp only [P.G₁.smul_encode, P.G₁.add_encode, hidCast, ZMod.natCast_zmod_val, smul_smul,
      ← add_smul, neg_mul]
    congr 2
    ring_nf
  rw [hc₀, hc₁, hc₂]

private theorem bb1IdealEncrypt_simMPK (P : FullDecodablePairingGroupFamily) (d : P.G₀.Desc)
    {idStarW mW : List Bool} (ht : bb1IsValidId P.toPairingGroupFamily d idStarW = true)
    (hm : P.isElemT (d, mW) = true) (α β δSim : ZMod (P.G₀.order d)) :
    let u₀W := P.G₀.encode d (α • P.G₀.generator d)
    let u₁W := P.G₁.encode d (α • P.G₁.generator d)
    let v₀W := P.G₀.encode d (β • P.G₀.generator d)
    let mpkW := bb1SimMPK P.toPairingGroupFamily d u₀W u₁W v₀W idStarW δSim.val
    ProbComp.eval (P.bb1IdealEncrypt d mpkW idStarW mW) =
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun γ =>
        enc3Bits (P.GT.add (d, mW, P.GT.encode d ((α * β * γ) • P.GT.generator d)),
          P.G₁.encode d (γ • P.G₁.generator d),
          P.G₁.smul (d, δSim.val, P.G₁.encode d (γ • P.G₁.generator d))) := by
  intro u₀W u₁W v₀W mpkW
  have hidCast : ((P.G₀.order d - ofBits idStarW % P.G₀.order d : ℕ) : ZMod (P.G₀.order d)) =
      -(ofBits idStarW : ZMod (P.G₀.order d)) := ZMod.natCast_sub_mod_eq_neg _ _
  have hmpkEq : enc5Bits (dec5Bits mpkW) = mpkW := by
    dsimp only [mpkW, bb1SimMPK]
    exact congrArg enc5Bits (dec5Bits_enc5Bits _)
  have hel : P.isElem₀ (d, (dec5Bits mpkW).1) = true ∧
      P.isElem₁ (d, (dec5Bits mpkW).2.1) = true ∧
      P.isElem₀ (d, (dec5Bits mpkW).2.2.1) = true ∧
      P.isElem₁ (d, (dec5Bits mpkW).2.2.2.1) = true ∧
      P.isElemT (d, (dec5Bits mpkW).2.2.2.2) = true := by
    simp only [mpkW, bb1SimMPK, dec5Bits_enc5Bits, u₀W, u₁W, v₀W, P.G₀.smul_encode,
      P.G₀.add_encode, P.G₁.smul_encode, P.G₁.add_encode, P.pairEncoded_encode, isElem₀_encode,
      isElem₁_encode, isElemT_encode, and_self]
  dsimp only [bb1IdealEncrypt]
  rw [hmpkEq, beq_self_eq_true, ht, hm, hel.1, hel.2.1, hel.2.2.1, hel.2.2.2.1, hel.2.2.2.2]
  simp only [Bool.and_self, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, PMF.map]
  refine congrArg _ (funext fun γ => congrArg PMF.pure ?_)
  exact bb1IdealEncrypt_eq_simCT P d idStarW α β δSim γ mW

private theorem bb1IdealGame_valid_step1 (P : FullDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (A : SelectiveIBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ) (t : List Bool × List Bool)
    (ht : bb1IsValidId P.toPairingGroupFamily d t.1 = true)
    (α β δSim : ZMod (P.G₀.order d)) :
    let u₀W := P.G₀.encode d (α • P.G₀.generator d)
    let u₁W := P.G₁.encode d (α • P.G₁.generator d)
    let v₀W := P.G₀.encode d (β • P.G₀.generator d)
    let mpkW := bb1SimMPK P.toPairingGroupFamily d u₀W u₁W v₀W t.1 δSim.val
    let δ := -((ofBits t.1 : ZMod (P.G₀.order d)) * α) + δSim
    let mskW := enc3Bits (P.G₀.encode d ((α * β) • P.G₀.generator d), u₀W,
      P.G₀.encode d (δ • P.G₀.generator d))
    let post₁ : ((List Bool × List Bool) × List Bool) → Bool → PMF Bool := fun c₁ b₁ =>
      if (P.isElemT (d, c₁.1.1) && P.isElemT (d, c₁.1.2)) = true then
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun γ =>
          let ctW := enc3Bits (P.GT.add (d, if bit then c₁.1.2 else c₁.1.1,
            P.GT.encode d ((α * β * γ) • P.GT.generator d)),
            P.G₁.encode d (γ • P.G₁.generator d),
            P.G₁.smul (d, δSim.val, P.G₁.encode d (γ • P.G₁.generator d)))
          (ProbComp.eval ((OracleComp.interpret
            (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
              (bb1IdealSimKeyHandler P.toPairingGroupFamily d t.1 u₀W v₀W δSim))
            (A.guess n c₁.2 ctW)).run b₁)).bind fun out₂ => PMF.pure (out₂.1 && !out₂.2)
      else PMF.pure false
    ((ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (SignatureScheme.signingOracleOf (P.bb1IdealKeyGen d) mskW))
      (A.choose n t.2 mpkW)).run [])).bind fun out₁ =>
      match out₁.1 with
      | ((m₀, m₁), state) =>
        if (P.isElemT (d, m₀) && P.isElemT (d, m₁)) = true then
          (ProbComp.eval (P.bb1IdealEncrypt d mpkW t.1 (if bit then m₁ else m₀))).bind fun ct =>
            (ProbComp.eval ((OracleComp.interpret
              (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
                (SignatureScheme.signingOracleOf (P.bb1IdealKeyGen d) mskW))
              (A.guess n state ct)).run out₁.2)).bind fun out₂ =>
              PMF.pure (out₂.1 && !(out₂.2.contains t.1))
        else PMF.pure false) =
    ((ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (bb1IdealSimKeyHandler P.toPairingGroupFamily d t.1 u₀W v₀W δSim))
      (A.choose n t.2 mpkW)).run false)).bind fun out₁ => post₁ out₁.1 out₁.2) := by
  intro u₀W u₁W v₀W mpkW δ mskW post₁
  have hpost₁ : ∀ c₁, post₁ c₁ true = PMF.pure false := by
    intro c₁
    dsimp only [post₁]
    split
    · refine pmf_bind_const_of_support _ _ _ fun γ _ => ?_
      exact eval_run_bool_eq_pure_false
        (bb1IdealSimKeyHandler_snd_true P.toPairingGroupFamily d t.1 u₀W v₀W δSim) _
        (fun x b => PMF.pure (x && !b)) (fun _ => by simp)
    · rfl
  have hchoose := eval_run_idealKey_eq_idealSimKey P d α β δSim ht (A.choose n t.2 mpkW) []
    post₁ hpost₁
  refine Eq.trans (congrArg _ (funext fun out₁ => ?_))
    (by simpa only [List.contains_nil] using hchoose)
  rcases out₁ with ⟨⟨⟨m₀, m₁⟩, state⟩, qs₁⟩
  dsimp only [post₁]
  split
  · rename_i hm
    simp only [Bool.and_eq_true] at hm
    have hm' : P.isElemT (d, if bit then m₁ else m₀) = true := by cases bit <;> simp [hm]
    rw [bb1IdealEncrypt_simMPK P d ht hm' α β δSim]
    simp only [PMF.map, Function.comp_apply, PMF.bind_bind, PMF.pure_bind]
    refine congrArg _ (funext fun γ => ?_)
    exact eval_run_idealKey_eq_idealSimKey P d α β δSim ht
      (A.guess n state _) qs₁ (fun x b => PMF.pure (x && !b)) (fun _ => by simp)
  · rfl

private theorem bb1IdealGame_valid_target_eq (P : FullDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (A : SelectiveIBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ) (t : List Bool × List Bool)
    (ht : bb1IsValidId P.toPairingGroupFamily d t.1 = true)
    (α β δSim : ZMod (P.G₀.order d)) :
    let u₀W := P.G₀.encode d (α • P.G₀.generator d)
    let u₁W := P.G₁.encode d (α • P.G₁.generator d)
    let v₀W := P.G₀.encode d (β • P.G₀.generator d)
    let mpkW := bb1SimMPK P.toPairingGroupFamily d u₀W u₁W v₀W t.1 δSim.val
    let δ := -((ofBits t.1 : ZMod (P.G₀.order d)) * α) + δSim
    let mskW := enc3Bits (P.G₀.encode d ((α * β) • P.G₀.generator d), u₀W,
      P.G₀.encode d (δ • P.G₀.generator d))
    ((ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (SignatureScheme.signingOracleOf (P.bb1IdealKeyGen d) mskW))
      (A.choose n t.2 mpkW)).run [])).bind fun out₁ =>
      match out₁.1 with
      | ((m₀, m₁), state) =>
        if (P.isElemT (d, m₀) && P.isElemT (d, m₁)) = true then
          (ProbComp.eval (P.bb1IdealEncrypt d mpkW t.1 (if bit then m₁ else m₀))).bind fun ct =>
            (ProbComp.eval ((OracleComp.interpret
              (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
                (SignatureScheme.signingOracleOf (P.bb1IdealKeyGen d) mskW))
              (A.guess n state ct)).run out₁.2)).bind fun out₂ =>
              PMF.pure (out₂.1 && !(out₂.2.contains t.1))
        else PMF.pure false) =
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun γ =>
      ((ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (bb1IdealSimKeyHandler P.toPairingGroupFamily d t.1 u₀W v₀W δSim))
        (A.choose n t.2 mpkW)).run false)).bind fun out₁ =>
        match out₁.1 with
        | ((m₀, m₁), state) =>
          if (P.isElemT (d, m₀) && P.isElemT (d, m₁)) = true then
            let ctW := enc3Bits (P.GT.add (d, if bit then m₁ else m₀,
              P.GT.encode d ((α * β * γ) • P.GT.generator d)),
              P.G₁.encode d (γ • P.G₁.generator d),
              P.G₁.smul (d, δSim.val, P.G₁.encode d (γ • P.G₁.generator d)))
            (ProbComp.eval ((OracleComp.interpret
              (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
                (bb1IdealSimKeyHandler P.toPairingGroupFamily d t.1 u₀W v₀W δSim))
              (A.guess n state ctW)).run out₁.2)).bind fun out₂ =>
              PMF.pure (out₂.1 && !out₂.2)
          else PMF.pure false) := by
  intro u₀W u₁W v₀W mpkW δ mskW
  rw [bb1IdealGame_valid_step1 P d A bit n t ht α β δSim]
  symm
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun out₁ => ?_)
  rcases out₁ with ⟨⟨⟨m₀, m₁⟩, state⟩, b₁⟩
  dsimp only
  split
  · rfl
  · exact PMF.bind_const _ _

private theorem pmf_uniform3_bind_comm {α β : Type} [Fintype α] [Nonempty α]
    (p : PMF β) (f : β → α → α → α → PMF Bool) :
    ((PMF.uniformOfFintype α).bind fun a =>
      (PMF.uniformOfFintype α).bind fun b =>
        (PMF.uniformOfFintype α).bind fun c => p.bind fun t => f t a b c) =
    p.bind fun t =>
      (PMF.uniformOfFintype α).bind fun a =>
        (PMF.uniformOfFintype α).bind fun b =>
          (PMF.uniformOfFintype α).bind fun c => f t a b c := by
  have hc : ∀ a b, ((PMF.uniformOfFintype α).bind fun c => p.bind fun t => f t a b c) =
      p.bind fun t => (PMF.uniformOfFintype α).bind fun c => f t a b c :=
    fun a b => PMF.bind_comm _ _ _
  simp_rw [hc]
  have hb : ∀ a, ((PMF.uniformOfFintype α).bind fun b =>
      p.bind fun t => (PMF.uniformOfFintype α).bind fun c => f t a b c) =
      p.bind fun t => (PMF.uniformOfFintype α).bind fun b =>
        (PMF.uniformOfFintype α).bind fun c => f t a b c :=
    fun a => PMF.bind_comm _ _ _
  simp_rw [hb]
  exact PMF.bind_comm _ _ _

private theorem bb1IdealGame_eq_idealSimCore (P : FullDecodablePairingGroupFamily)
    (d : P.G₀.Desc) (A : SelectiveIBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    P.bb1IdealGame d A bit n =
      ProbComp.eval (dbdhRealExperiment (P.G₀.order d) (P.G₀.generator d) (P.G₁.generator d)
        (P.GT.generator d) fun u₀ u₁ v₀ w₁ z =>
          P.bb1IdealSimCore A n d u₀ u₁ v₀ w₁ z bit) := by
  rw [eval_dbdhRealExperiment]
  dsimp only [bb1IdealGame, bb1IdealSimCore]
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform]
  rw [pmf_uniform3_bind_comm]
  refine congrArg _ (funext fun t => ?_)
  rcases ht : bb1IsValidId P.toPairingGroupFamily d t.1 with _ | _
  · simp only [Bool.not_false, ↓reduceIte, Bool.false_and, ProbComp.eval_pure, PMF.bind_const]
    dsimp only [bb1IdealSetup]
    simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind,
      PMF.pure_bind]
    refine pmf_bind_const_of_support _ _ _ fun α _ => ?_
    refine pmf_bind_const_of_support _ _ _ fun β _ => ?_
    refine pmf_bind_const_of_support _ _ _ fun δ _ => ?_
    refine pmf_bind_const_of_support _ _ _ fun out₁ _ => ?_
    rcases out₁.1 with ⟨⟨m₀, m₁⟩, state⟩
    rfl
  · simp only [Bool.not_true, Bool.true_and]
    dsimp only [bb1IdealSetup]
    simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind,
      PMF.pure_bind]
    refine congrArg _ (funext fun α => congrArg _ (funext fun β => ?_))
    rw [← PMF.uniformOfFintype_bind_equiv
      (Equiv.addLeft (-((ofBits t.1 : ZMod (P.G₀.order d)) * α)))]
    simp only [Equiv.coe_addLeft]
    have hr := fun δSim => congrArg (fun p : List Bool × List Bool =>
      (ProbComp.eval ((OracleComp.interpret (OracleComp.sumHandler
        (fun m => StateT.lift (ProbComp.unifFin m))
        (SignatureScheme.signingOracleOf (P.bb1IdealKeyGen d) p.2))
        (A.choose n t.2 p.1)).run [])).bind fun out₁ =>
        match out₁.1 with
        | ((m₀, m₁), state) =>
          if (P.isElemT (d, m₀) && P.isElemT (d, m₁)) = true then
            (ProbComp.eval (P.bb1IdealEncrypt d p.1 t.1 (if bit then m₁ else m₀))).bind fun ct =>
              (ProbComp.eval ((OracleComp.interpret (OracleComp.sumHandler
                (fun m => StateT.lift (ProbComp.unifFin m))
                (SignatureScheme.signingOracleOf (P.bb1IdealKeyGen d) p.2))
                (A.guess n state ct)).run out₁.2)).bind fun out₂ =>
                PMF.pure (out₂.1 && !(out₂.2.contains t.1))
          else PMF.pure false) (P.bb1IdealSetup_reparam d t.1 α β δSim)
    refine Eq.trans (congrArg _ (funext fun δSim => ?_)) (PMF.bind_comm _ _ _)
    have h1 := congrArg Prod.fst (P.bb1IdealSetup_reparam d t.1 α β δSim)
    have h2 := congrArg Prod.snd (P.bb1IdealSetup_reparam d t.1 α β δSim)
    dsimp only at h1 h2
    rw [h1, h2]
    simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind]
    refine Eq.trans ?_ ((bb1IdealGame_valid_target_eq P d A bit n t ht α β δSim).trans ?_)
    · refine congrArg _ (funext fun out₁ => ?_)
      rcases out₁ with ⟨⟨⟨m₀, m₁⟩, state⟩, b₁⟩; dsimp only
      split <;> [simp only [ProbComp.eval_bind, ProbComp.eval_pure]; exact ProbComp.eval_pure false]
    · symm
      refine congrArg _ (funext fun γ => congrArg _ (funext fun out₁ => ?_))
      rcases out₁ with ⟨⟨⟨m₀, m₁⟩, state⟩, b₁⟩; dsimp only
      split <;> [simp only [ProbComp.eval_bind, ProbComp.eval_pure]; exact ProbComp.eval_pure false]

/-! ### Statistical `CloseTo` hops from `sampleExp` to exact uniform exponents -/

private theorem closeTo_run_sumHandler {Operation α σ : Type}
    {prog : WordOracleComp Operation α} {Q : ℕ}
    (hQ : prog.IsQueryBounded Q)
    {left right : Operation × List Bool → StateT σ ProbComp (List Bool)}
    {ε : ℝ≥0∞}
    (hstep : ∀ q s, CloseTo (ProbComp.eval (left q s)) (ProbComp.eval (right q s)) ε)
    (s : σ) :
    CloseTo
      (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m)) left) prog).run s))
      (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m)) right) prog).run s))
      (Q * ε) := by
  rw [ProbOracleComp.eval_run_interpret, ProbOracleComp.eval_run_interpret,
    ← OracleComp.runWith_eq_run_interpret, ← OracleComp.runWith_eq_run_interpret]
  refine hQ.closeTo_runWith (fun q st => ?_) s
  cases q with
  | inl m => simp only [Sum.elim_inl, Nat.cast_zero, zero_mul]; exact CloseTo.refl _
  | inr q => simpa only [Sum.elim_inr, Nat.cast_one, one_mul] using hstep q st

private theorem closeTo_sampleExp_uniform (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    CloseTo (ProbComp.eval ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d))
      (PMF.uniformOfFintype (ZMod (F.order d))) (1 / 2 ^ n : ℝ≥0∞) := by
  simpa only [ProbComp.eval_map, ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_one,
    ENNReal.coe_pow, ENNReal.coe_ofNat] using (F.closeTo_uniform_sampleExp n d).symm

private theorem closeTo_sampleExp_bind {β : Type} (F : PrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (k : ZMod (F.order d) → PMF β) :
    CloseTo ((ProbComp.eval (F.sampleExp n d)).bind fun rNat => k (rNat : ZMod (F.order d)))
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind k) (1 / 2 ^ n : ℝ≥0∞) := by
  have hmap : ((ProbComp.eval (F.sampleExp n d)).bind fun rNat => k (rNat : ZMod (F.order d))) =
      (ProbComp.eval ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d)).bind k := by
    rw [ProbComp.eval_map, PMF.bind_map]
    rfl
  rw [hmap]
  exact (closeTo_sampleExp_uniform F n d).bind_left k

private theorem smul_nat_eq_val (F : PrimeOrderGroupFamily) (d : F.Desc) (k : ℕ) (x : List Bool)
    (hx : ∃ g : F.Carrier d, F.encode d g = x) :
    F.smul (d, k, x) = F.smul (d, (k : ZMod (F.order d)).val, x) := by
  rcases hx with ⟨g, rfl⟩
  simp only [F.smul_encode, ZMod.natCast_zmod_val]

private noncomputable def bb1SetupPure (P : PairingGroupFamily) (d : P.G₀.Desc)
    (α β δ : ℕ) : List Bool × List Bool :=
  let g₀W := P.G₀.encode d (P.G₀.generator d)
  let g₁W := P.G₁.encode d (P.G₁.generator d)
  let g₁₀W := P.G₀.smul (d, α, g₀W)
  let g₁₁W := P.G₁.smul (d, α, g₁W)
  let h₀W := P.G₀.smul (d, δ, g₀W)
  let h₁W := P.G₁.smul (d, δ, g₁W)
  let e₁₂W := P.pairEncoded (d, P.G₀.smul (d, β, g₀W), g₁₁W)
  let msk₀W := P.G₀.smul (d, β, g₁₀W)
  (enc5Bits (g₁₀W, g₁₁W, h₀W, h₁W, e₁₂W), enc3Bits (msk₀W, g₁₀W, h₀W))

private theorem bb1SetupPure_mod (P : PairingGroupFamily) (d : P.G₀.Desc) (α β δ : ℕ) :
    bb1SetupPure P d α β δ =
      bb1SetupPure P d (α : ZMod (P.G₀.order d)).val (β : ZMod (P.G₀.order d)).val
        (δ : ZMod (P.G₀.order d)).val := by
  simp only [bb1SetupPure, P.G₀.smul_encode, P.G₁.smul_encode, ZMod.natCast_zmod_val]

private noncomputable def bb1KeyGenPure (P : PairingGroupFamily) (d : P.G₀.Desc)
    (msk₀W g₁₀W h₀W idW : List Bool) (r : ℕ) : List Bool :=
  let g₀W := P.G₀.encode d (P.G₀.generator d)
  let d₀W := P.G₀.add (d, msk₀W, P.G₀.smul (d, r,
    P.G₀.add (d, P.G₀.smul (d, ofBits idW, g₁₀W), h₀W)))
  let d₁W := P.G₀.smul (d, r, g₀W)
  enc2Bits (d₀W, d₁W)

private noncomputable def bb1EncryptPure (P : PairingGroupFamily) (d : P.G₀.Desc)
    (g₁₁W h₁W e₁₂W idW mW : List Bool) (s : ℕ) : List Bool :=
  let g₁W := P.G₁.encode d (P.G₁.generator d)
  let c₀W := P.GT.add (d, mW, P.GT.smul (d, s, e₁₂W))
  let c₁W := P.G₁.smul (d, s, g₁W)
  let c₂W := P.G₁.smul (d, s, P.G₁.add (d, P.G₁.smul (d, ofBits idW, g₁₁W), h₁W))
  enc3Bits (c₀W, c₁W, c₂W)

private noncomputable def bb1SimKeyPure (P : PairingGroupFamily) (d : P.G₀.Desc)
    (idStarW u₀W v₀W : List Bool) (δSimNat : ℕ) (idW : List Bool) (rNat : ℕ) : List Bool :=
  let q := P.G₀.order d
  let idNat := ofBits idW
  let idStarNat := ofBits idStarW
  let negIdStar := q - idStarNat % q
  let diffInv := BinaryGcd.modInv ((negIdStar + idNat) % q) q
  let negDeltaInv := q - (δSimNat % q * diffInv) % q
  let negInv := q - diffInv % q
  let g₀W := P.G₀.encode d (P.G₀.generator d)
  let h₀W := P.G₀.add (d, P.G₀.smul (d, negIdStar, u₀W), P.G₀.smul (d, δSimNat, g₀W))
  let idG₁₀PlusH₀ := P.G₀.add (d, P.G₀.smul (d, idNat, u₀W), h₀W)
  let d₀W := P.G₀.add (d, P.G₀.smul (d, negDeltaInv, v₀W), P.G₀.smul (d, rNat, idG₁₀PlusH₀))
  let d₁W := P.G₀.add (d, P.G₀.smul (d, negInv, v₀W), P.G₀.smul (d, rNat, g₀W))
  enc2Bits (d₀W, d₁W)

private theorem bb1SimKeyPure_mod (P : PairingGroupFamily) (d : P.G₀.Desc) (idStarW : List Bool)
    (u₀ v₀ : P.G₀.Carrier d) (δSimNat : ℕ) (idW : List Bool) (rNat : ℕ) :
    bb1SimKeyPure P d idStarW (P.G₀.encode d u₀) (P.G₀.encode d v₀) δSimNat idW rNat =
      bb1SimKeyPure P d idStarW (P.G₀.encode d u₀) (P.G₀.encode d v₀)
        (δSimNat : ZMod (P.G₀.order d)).val idW (rNat : ZMod (P.G₀.order d)).val := by
  simp only [bb1SimKeyPure, ZMod.val_natCast, Nat.mod_mod, P.G₀.smul_encode, P.G₀.add_encode,
    ZMod.natCast_mod]

private theorem closeTo_bb1WordSetup_ideal (P : FullDecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) :
    CloseTo (ProbComp.eval (P.bb1WordSetup n d)) (ProbComp.eval (P.bb1IdealSetup d))
      ((3 : ℕ) * (1 / 2 ^ n : ℝ≥0∞)) := by
  let q := P.G₀.order d
  have hW : ProbComp.eval (P.bb1WordSetup n d) =
      (ProbComp.eval (P.G₀.sampleExp n d)).bind fun α =>
        (ProbComp.eval (P.G₀.sampleExp n d)).bind fun β =>
          (ProbComp.eval (P.G₀.sampleExp n d)).bind fun δ =>
            PMF.pure (bb1SetupPure P.toPairingGroupFamily d (α : ZMod q).val (β : ZMod q).val
              (δ : ZMod q).val) := by
    dsimp only [bb1WordSetup]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure]
    refine congrArg _ (funext fun α => congrArg _ (funext fun β =>
      congrArg _ (funext fun δ => congrArg PMF.pure (bb1SetupPure_mod _ d α β δ))))
  have hI : ProbComp.eval (P.bb1IdealSetup d) =
      (PMF.uniformOfFintype (ZMod q)).bind fun α =>
        (PMF.uniformOfFintype (ZMod q)).bind fun β =>
          (PMF.uniformOfFintype (ZMod q)).bind fun δ =>
            PMF.pure (bb1SetupPure P.toPairingGroupFamily d α.val β.val δ.val) := by
    dsimp only [bb1IdealSetup]
    simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    rfl
  rw [hW, hI]
  let body : ZMod q → ZMod q → ZMod q → PMF (List Bool × List Bool) := fun α β δ =>
    PMF.pure (bb1SetupPure P.toPairingGroupFamily d α.val β.val δ.val)
  have h2 (α : ZMod q) :
      CloseTo
        ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun β =>
          (ProbComp.eval (P.G₀.sampleExp n d)).bind fun δ =>
            body α (β : ZMod q) (δ : ZMod q))
        ((PMF.uniformOfFintype (ZMod q)).bind fun β =>
          (PMF.uniformOfFintype (ZMod q)).bind fun δ => body α β δ)
        (1 / 2 ^ n + 1 / 2 ^ n : ℝ≥0∞) :=
    (closeTo_sampleExp_bind P.G₀ n d (fun β =>
      (ProbComp.eval (P.G₀.sampleExp n d)).bind fun δ => body α β (δ : ZMod q))).trans
      (CloseTo.bind_right (PMF.uniformOfFintype (ZMod q)) fun β _ =>
        closeTo_sampleExp_bind P.G₀ n d (body α β))
  have h3 := (closeTo_sampleExp_bind P.G₀ n d (fun α =>
      (ProbComp.eval (P.G₀.sampleExp n d)).bind fun β =>
        (ProbComp.eval (P.G₀.sampleExp n d)).bind fun δ =>
          body α (β : ZMod q) (δ : ZMod q))).trans
    (CloseTo.bind_right (PMF.uniformOfFintype (ZMod q)) fun α _ => h2 α)
  refine h3.mono (le_of_eq ?_)
  push_cast
  ring

private theorem closeTo_bb1WordKeyGen_ideal (P : FullDecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (mskW idW : List Bool) :
    CloseTo (ProbComp.eval (P.bb1WordKeyGen n d mskW idW))
      (ProbComp.eval (P.bb1IdealKeyGen d mskW idW)) (1 / 2 ^ n : ℝ≥0∞) := by
  dsimp only [bb1WordKeyGen, bb1IdealKeyGen]
  rcases dec3Bits mskW with ⟨msk₀W, g₁₀W, h₀W⟩
  by_cases hcond : (bb1IsValidId P.toPairingGroupFamily d idW &&
      (mskW == enc3Bits (msk₀W, g₁₀W, h₀W)) && P.isElem₀ (d, msk₀W) &&
      P.isElem₀ (d, g₁₀W) && P.isElem₀ (d, h₀W)) = true
  · simp only [hcond, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    simp only [Bool.and_eq_true] at hcond
    obtain ⟨g₁₀, hg₁₀'⟩ := P.exists_encode_of_isElem₀ hcond.1.2
    obtain ⟨h₀, hh₀'⟩ := P.exists_encode_of_isElem₀ hcond.2
    have hsmul :
        ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun r =>
          PMF.pure (bb1KeyGenPure P.toPairingGroupFamily d msk₀W g₁₀W h₀W idW r)) =
        ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun r =>
          PMF.pure (bb1KeyGenPure P.toPairingGroupFamily d msk₀W g₁₀W h₀W idW
            (r : ZMod (P.G₀.order d)).val)) := by
      refine congrArg _ (funext fun r => congrArg PMF.pure ?_)
      dsimp only [bb1KeyGenPure]
      rw [smul_nat_eq_val P.G₀ d r _ ⟨(ofBits idW : ZMod (P.G₀.order d)) • g₁₀ + h₀, by
          simp only [hg₁₀', hh₀', P.G₀.smul_encode, P.G₀.add_encode]⟩,
        smul_nat_eq_val P.G₀ d r _ ⟨P.G₀.generator d, rfl⟩]
    change CloseTo
      ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun r =>
        PMF.pure (bb1KeyGenPure P.toPairingGroupFamily d msk₀W g₁₀W h₀W idW r))
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun r =>
        PMF.pure (bb1KeyGenPure P.toPairingGroupFamily d msk₀W g₁₀W h₀W idW r.val))
      (1 / 2 ^ n : ℝ≥0∞)
    rw [hsmul]
    exact closeTo_sampleExp_bind P.G₀ n d (fun r : ZMod (P.G₀.order d) =>
      PMF.pure (bb1KeyGenPure P.toPairingGroupFamily d msk₀W g₁₀W h₀W idW r.val))
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    exact (CloseTo.refl _).mono bot_le

private theorem closeTo_bb1WordEncrypt_ideal (P : FullDecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (mpkW idW mW : List Bool) :
    CloseTo (ProbComp.eval (P.bb1WordEncrypt n d mpkW idW mW))
      (ProbComp.eval (P.bb1IdealEncrypt d mpkW idW mW)) (1 / 2 ^ n : ℝ≥0∞) := by
  dsimp only [bb1WordEncrypt, bb1IdealEncrypt]
  rcases dec5Bits mpkW with ⟨g₁₀W, g₁₁W, h₀W, h₁W, e₁₂W⟩
  by_cases hcond : (bb1IsValidId P.toPairingGroupFamily d idW && P.isElemT (d, mW) &&
      (mpkW == enc5Bits (g₁₀W, g₁₁W, h₀W, h₁W, e₁₂W)) && P.isElem₀ (d, g₁₀W) &&
      P.isElem₁ (d, g₁₁W) && P.isElem₀ (d, h₀W) && P.isElem₁ (d, h₁W) &&
      P.isElemT (d, e₁₂W)) = true
  · simp only [hcond, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    simp only [Bool.and_eq_true] at hcond
    obtain ⟨g₁₁, hg₁₁'⟩ := P.exists_encode_of_isElem₁ hcond.1.1.1.2
    obtain ⟨h₁, hh₁'⟩ := P.exists_encode_of_isElem₁ hcond.1.2
    obtain ⟨e₁₂, he₁₂'⟩ := P.exists_encode_of_isElemT hcond.2
    have hsmul :
        ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun s =>
          PMF.pure (bb1EncryptPure P.toPairingGroupFamily d g₁₁W h₁W e₁₂W idW mW s)) =
        ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun s =>
          PMF.pure (bb1EncryptPure P.toPairingGroupFamily d g₁₁W h₁W e₁₂W idW mW
            (s : ZMod (P.G₀.order d)).val)) := by
      refine congrArg _ (funext fun s => congrArg PMF.pure ?_)
      dsimp only [bb1EncryptPure]
      have hs₁ : P.GT.smul (d, s, e₁₂W) =
          P.GT.smul (d, (s : ZMod (P.G₀.order d)).val, e₁₂W) := by
        simp only [he₁₂', P.GT.smul_encode, ZMod.natCast_zmod_val]
      have hs₂ : P.G₁.smul (d, s, P.G₁.encode d (P.G₁.generator d)) =
          P.G₁.smul (d, (s : ZMod (P.G₀.order d)).val, P.G₁.encode d (P.G₁.generator d)) := by
        simp only [P.G₁.smul_encode, ZMod.natCast_zmod_val]
      have hs₃ : P.G₁.smul (d, s, P.G₁.add (d, P.G₁.smul (d, ofBits idW, g₁₁W), h₁W)) =
          P.G₁.smul (d, (s : ZMod (P.G₀.order d)).val,
            P.G₁.add (d, P.G₁.smul (d, ofBits idW, g₁₁W), h₁W)) := by
        simp only [hg₁₁', hh₁', P.G₁.smul_encode, P.G₁.add_encode, ZMod.natCast_zmod_val]
      rw [hs₁, hs₂, hs₃]
    change CloseTo
      ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun s =>
        PMF.pure (bb1EncryptPure P.toPairingGroupFamily d g₁₁W h₁W e₁₂W idW mW s))
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
        PMF.pure (bb1EncryptPure P.toPairingGroupFamily d g₁₁W h₁W e₁₂W idW mW s.val))
      (1 / 2 ^ n : ℝ≥0∞)
    rw [hsmul]
    exact closeTo_sampleExp_bind P.G₀ n d (fun s : ZMod (P.G₀.order d) =>
      PMF.pure (bb1EncryptPure P.toPairingGroupFamily d g₁₁W h₁W e₁₂W idW mW s.val))
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    exact (CloseTo.refl _).mono bot_le

private theorem closeTo_bb1SimKeyProb_ideal (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (idStarW : List Bool) (u₀ v₀ : P.G₀.Carrier d) (δSimNat : ℕ) (idW : List Bool) :
    let u₀W := P.G₀.encode d u₀
    let v₀W := P.G₀.encode d v₀
    let ctx : BB1SimCtx P := ⟨n, d, idStarW, u₀W, v₀W, δSimNat⟩
    CloseTo (ProbComp.eval (bb1SimKeyProb P ctx idW))
      (ProbComp.eval (bb1IdealSimKeyProb P d idStarW u₀W v₀W
        (δSimNat : ZMod (P.G₀.order d)) idW))
      (1 / 2 ^ n : ℝ≥0∞) := by
  intro u₀W v₀W ctx
  dsimp only [bb1SimKeyProb, bb1IdealSimKeyProb]
  by_cases hcond : (bb1IsValidId P d idW && !(idW == idStarW)) = true
  · simp only [ctx, hcond, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure]
    have hsmul :
        ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun rNat =>
          PMF.pure (bb1SimKeyPure P d idStarW u₀W v₀W δSimNat idW rNat)) =
        ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun rNat =>
          PMF.pure (bb1SimKeyPure P d idStarW u₀W v₀W (δSimNat : ZMod (P.G₀.order d)).val idW
            (rNat : ZMod (P.G₀.order d)).val)) :=
      congrArg _ (funext fun rNat => congrArg PMF.pure
        (bb1SimKeyPure_mod P d idStarW u₀ v₀ δSimNat idW rNat))
    change CloseTo
      ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun rNat =>
        PMF.pure (bb1SimKeyPure P d idStarW u₀W v₀W δSimNat idW rNat))
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun r =>
        PMF.pure (bb1SimKeyPure P d idStarW u₀W v₀W (δSimNat : ZMod (P.G₀.order d)).val idW r.val))
      (1 / 2 ^ n : ℝ≥0∞)
    rw [hsmul]
    exact closeTo_sampleExp_bind P.G₀ n d (fun r : ZMod (P.G₀.order d) =>
      PMF.pure (bb1SimKeyPure P d idStarW u₀W v₀W
        (δSimNat : ZMod (P.G₀.order d)).val idW r.val))
  · simp only [ctx, hcond, Bool.false_eq_true, ↓reduceIte]
    exact (CloseTo.refl _).mono bot_le

private theorem closeTo_bb1SimKeyHandler_ideal (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (idStarW : List Bool) (u₀ v₀ : P.G₀.Carrier d) (δSimNat : ℕ) :
    let u₀W := P.G₀.encode d u₀
    let v₀W := P.G₀.encode d v₀
    let ctx : BB1SimCtx P := ⟨n, d, idStarW, u₀W, v₀W, δSimNat⟩
    ∀ q st,
      CloseTo (ProbComp.eval (bb1SimKeyHandler P ctx q st))
        (ProbComp.eval (bb1IdealSimKeyHandler P d idStarW u₀W v₀W
          (δSimNat : ZMod (P.G₀.order d)) q st))
        (1 / 2 ^ n : ℝ≥0∞) := by
  intro u₀W v₀W ctx q st
  have hmap : ∀ (fn : ProbComp (List Bool)),
      ProbComp.eval (do let skW ← fn; return (skW, st || (q.2 == idStarW))) =
        (ProbComp.eval fn).map (fun skW => (skW, st || (q.2 == idStarW))) := by
    intro fn; simp only [ProbComp.eval_bind, ProbComp.eval_pure]; rfl
  dsimp only [bb1SimKeyHandler, bb1IdealSimKeyHandler]
  rw [hmap, hmap]
  exact (closeTo_bb1SimKeyProb_ideal P n d idStarW u₀ v₀ δSimNat q.2).map _

private theorem bb1SimMPK_nat_eq_val (P : PairingGroupFamily) (d : P.G₀.Desc)
    (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d)
    (idStarW : List Bool) (δSimNat : ℕ) :
    bb1SimMPK P d (P.G₀.encode d u₀) (P.G₁.encode d u₁) (P.G₀.encode d v₀) idStarW δSimNat =
      bb1SimMPK P d (P.G₀.encode d u₀) (P.G₁.encode d u₁) (P.G₀.encode d v₀) idStarW
        (δSimNat : ZMod (P.G₀.order d)).val := by
  simp only [bb1SimMPK, P.G₀.smul_encode, P.G₁.smul_encode, ZMod.natCast_zmod_val]

/-! ### Polynomial query bounds for `A.choose` and `A.guess` -/

private def BB1MPKShape (P : FullDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (mpkW : List Bool) : Prop :=
  ∃ (x₀ h₀ : P.G₀.Carrier d) (y₁ h₁ : P.G₁.Carrier d) (z : P.GT.Carrier d),
    mpkW = enc5Bits (P.G₀.encode d x₀, P.G₁.encode d y₁, P.G₀.encode d h₀, P.G₁.encode d h₁,
      P.GT.encode d z)

private def BB1CTShape (P : FullDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (ctW : List Bool) : Prop :=
  ∃ (c₀ : P.GT.Carrier d) (c₁ c₂ : P.G₁.Carrier d),
    ctW = enc3Bits (P.GT.encode d c₀, P.G₁.encode d c₁, P.G₁.encode d c₂)

private theorem bb1MPKShape_idealSetup (P : FullDecodablePairingGroupFamily) (d : P.G₀.Desc)
    {mpkW mskW : List Bool} (h : (mpkW, mskW) ∈ (ProbComp.eval (P.bb1IdealSetup d)).support) :
    P.BB1MPKShape d mpkW := by
  simp only [bb1IdealSetup, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
  obtain ⟨α, _, β, _, δ, _, hpair⟩ := h
  rcases Prod.mk.inj hpair with ⟨rfl, _⟩
  refine ⟨α • P.G₀.generator d, δ • P.G₀.generator d, α • P.G₁.generator d,
    δ • P.G₁.generator d, P.pair d (β • P.G₀.generator d) (α • P.G₁.generator d), ?_⟩
  simp only [P.G₀.smul_encode, P.G₁.smul_encode, P.pairEncoded_encode, ZMod.natCast_zmod_val]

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

private theorem bb1CTShape_idealEncrypt (P : FullDecodablePairingGroupFamily) (d : P.G₀.Desc)
    {mpkW idW mW ctW : List Bool} (hm : P.isElemT (d, mW) = true)
    (h : ctW ∈ (ProbComp.eval (P.bb1IdealEncrypt d mpkW idW mW)).support) :
    P.BB1CTShape d ctW ∨ ctW = [] := by
  dsimp only [bb1IdealEncrypt] at h
  rcases dec5Bits mpkW with ⟨g₁₀W, g₁₁W, h₀W, h₁W, e₁₂W⟩
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true] at hcond
    obtain ⟨_, hg₁₁⟩ := hcond.1.1.1
    obtain ⟨_, hh₁⟩ := hcond.1
    obtain ⟨g₁₁, hg₁₁'⟩ := P.exists_encode_of_isElem₁ hg₁₁
    obtain ⟨h₁, hh₁'⟩ := P.exists_encode_of_isElem₁ hh₁
    obtain ⟨e₁₂, he₁₂'⟩ := P.exists_encode_of_isElemT hcond.2
    obtain ⟨m, hm'⟩ := P.exists_encode_of_isElemT hm
    simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
    obtain ⟨s, _, rfl⟩ := h
    refine Or.inl ⟨m + s • e₁₂, s • P.G₁.generator d,
      s • ((ofBits idW : ZMod (P.G₀.order d)) • g₁₁ + h₁), ?_⟩
    rw [hm', he₁₂', hg₁₁', hh₁']
    simp only [P.GT.smul_encode, P.GT.add_encode, P.G₁.smul_encode, P.G₁.add_encode,
      ZMod.natCast_zmod_val]
  · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at h
    exact Or.inr h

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
    simp only [enc5Bits_apply, length_encProd, encBits_apply]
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
    · simp only [enc3Bits_apply, length_encProd, encBits_apply]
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

private theorem closeTo_signingOracle_word_ideal (P : FullDecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (mskW : List Bool) (q : Unit × List Bool) (qs : List (List Bool)) :
    CloseTo
      (ProbComp.eval (SignatureScheme.signingOracleOf (P.bb1WordKeyGen n d) mskW q qs))
      (ProbComp.eval (SignatureScheme.signingOracleOf (P.bb1IdealKeyGen d) mskW q qs))
      (1 / 2 ^ n : ℝ≥0∞) := by
  have hmap : ∀ (fn : List Bool → List Bool → ProbComp (List Bool)),
      (ProbComp.eval (SignatureScheme.signingOracleOf fn mskW q qs)) =
        (ProbComp.eval (fn mskW q.2)).map (fun sig => (sig, q.2 :: qs)) := by
    intro fn
    simp only [SignatureScheme.signingOracleOf, SignatureScheme.signingOracleOn, ↓reduceIte,
      ProbComp.eval_bind, ProbComp.eval_pure]
    rfl
  rw [hmap, hmap]
  exact (P.closeTo_bb1WordKeyGen_ideal n d mskW q.2).map _

private theorem bb1WordGameOn_challenge_closeTo (P : FullDecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (A : SelectiveIBEAdversaryOf (List Bool)) (bit : Bool)
    (keys : List Bool × List Bool)
    (t : List Bool × List Bool) (out₁ : ((List Bool × List Bool) × List Bool) × List (List Bool))
    {Q₂ : ℕ}
    (hq₂ : ∀ ctW, (P.BB1CTShape d ctW ∨ ctW = []) → (A.guess n out₁.1.2 ctW).IsQueryBounded Q₂) :
    let m₀ := out₁.1.1.1; let m₁ := out₁.1.1.2; let state := out₁.1.2
    CloseTo
      (if bb1IsValidId P.toPairingGroupFamily d t.1 && P.isElemT (d, m₀) && P.isElemT (d, m₁) then
        (ProbComp.eval (P.bb1WordEncrypt n d keys.1 t.1 (if bit then m₁ else m₀))).bind fun ct =>
          (ProbComp.eval ((OracleComp.interpret
            (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
              (SignatureScheme.signingOracleOf (P.bb1WordKeyGen n d) keys.2))
            (A.guess n state ct)).run out₁.2)).bind fun out₂ =>
            PMF.pure (out₂.1 && !(out₂.2.contains t.1))
      else PMF.pure false)
      (if bb1IsValidId P.toPairingGroupFamily d t.1 && P.isElemT (d, m₀) && P.isElemT (d, m₁) then
        (ProbComp.eval (P.bb1IdealEncrypt d keys.1 t.1 (if bit then m₁ else m₀))).bind fun ct =>
          (ProbComp.eval ((OracleComp.interpret
            (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
              (SignatureScheme.signingOracleOf (P.bb1IdealKeyGen d) keys.2))
            (A.guess n state ct)).run out₁.2)).bind fun out₂ =>
            PMF.pure (out₂.1 && !(out₂.2.contains t.1))
      else PMF.pure false)
      (1 * (1 / 2 ^ n : ℝ≥0∞) + Q₂ * (1 / 2 ^ n : ℝ≥0∞)) := by
  intro m₀ m₁ state
  split
  · rename_i hval
    simp only [Bool.and_eq_true] at hval
    have hmBit : P.isElemT (d, if bit then m₁ else m₀) = true := by cases bit <;> simp [hval]
    have henc := (P.closeTo_bb1WordEncrypt_ideal n d keys.1 t.1
      (if bit then m₁ else m₀)).bind_left (fun ct =>
        (ProbComp.eval ((OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (SignatureScheme.signingOracleOf (P.bb1WordKeyGen n d) keys.2))
          (A.guess n state ct)).run out₁.2)).bind fun out₂ =>
          PMF.pure (out₂.1 && !(out₂.2.contains t.1)))
    have hguess := CloseTo.bind_right
      (ProbComp.eval (P.bb1IdealEncrypt d keys.1 t.1 (if bit then m₁ else m₀)))
      fun ct hct =>
        (closeTo_run_sumHandler (hq₂ ct (P.bb1CTShape_idealEncrypt d hmBit hct))
          (fun q qs => P.closeTo_signingOracle_word_ideal n d keys.2 q qs)
          out₁.2).bind_left (fun out₂ => PMF.pure (out₂.1 && !(out₂.2.contains t.1)))
    exact (henc.trans hguess).mono (le_of_eq (by rw [one_mul]))
  · exact (CloseTo.refl _).mono bot_le

private theorem bb1WordGameOn_eq_explicit (P : FullDecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) (A : SelectiveIBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    let d := description n
    P.bb1WordGameOn description A bit n =
      (ProbComp.eval (A.target n)).bind fun t =>
        (ProbComp.eval (P.bb1WordSetup n d)).bind fun keys =>
          (ProbComp.eval ((OracleComp.interpret
            (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
              (SignatureScheme.signingOracleOf (P.bb1WordKeyGen n d) keys.2))
            (A.choose n t.2 keys.1)).run [])).bind fun out₁ =>
            if bb1IsValidId P.toPairingGroupFamily d t.1 &&
                P.isElemT (d, out₁.1.1.1) && P.isElemT (d, out₁.1.1.2) then
              (ProbComp.eval (P.bb1WordEncrypt n d keys.1 t.1
                (if bit then out₁.1.1.2 else out₁.1.1.1))).bind fun ct =>
                (ProbComp.eval ((OracleComp.interpret
                  (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
                    (SignatureScheme.signingOracleOf (P.bb1WordKeyGen n d) keys.2))
                  (A.guess n out₁.1.2 ct)).run out₁.2)).bind fun out₂ =>
                  PMF.pure (out₂.1 && !(out₂.2.contains t.1))
            else PMF.pure false := by
  dsimp only [bb1WordGameOn]
  rw [Encryption.eval_privateIBEGameOn_toAdaptive]
  simp only [ProbComp.eval_bind, bb1WordIBE, bb1WordScheme, bb1Valid,
    beq_self_eq_true, Bool.true_and]
  refine congrArg _ (funext fun t => congrArg _ (funext fun keys => ?_))
  have hkeyOracle : Encryption.ibeKeyOracle (P.bb1WordIBE description) n keys.2 =
      SignatureScheme.signingOracleOf (P.bb1WordKeyGen n (description n)) keys.2 := rfl
  rw [hkeyOracle]
  refine congrArg _ (funext fun out₁ => ?_)
  split <;> [simp only [ProbComp.eval_bind, ProbComp.eval_pure]; exact ProbComp.eval_pure false]

private theorem bb1IdealGame_eq_explicit (P : FullDecodablePairingGroupFamily)
    (d : P.G₀.Desc) (A : SelectiveIBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    P.bb1IdealGame d A bit n =
      (ProbComp.eval (A.target n)).bind fun t =>
        (ProbComp.eval (P.bb1IdealSetup d)).bind fun keys =>
          (ProbComp.eval ((OracleComp.interpret
            (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
              (SignatureScheme.signingOracleOf (P.bb1IdealKeyGen d) keys.2))
            (A.choose n t.2 keys.1)).run [])).bind fun out₁ =>
            if bb1IsValidId P.toPairingGroupFamily d t.1 &&
                P.isElemT (d, out₁.1.1.1) && P.isElemT (d, out₁.1.1.2) then
              (ProbComp.eval (P.bb1IdealEncrypt d keys.1 t.1
                (if bit then out₁.1.1.2 else out₁.1.1.1))).bind fun ct =>
                (ProbComp.eval ((OracleComp.interpret
                  (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
                    (SignatureScheme.signingOracleOf (P.bb1IdealKeyGen d) keys.2))
                  (A.guess n out₁.1.2 ct)).run out₁.2)).bind fun out₂ =>
                  PMF.pure (out₂.1 && !(out₂.2.contains t.1))
            else PMF.pure false := by
  dsimp only [bb1IdealGame]
  simp only [ProbComp.eval_bind]
  refine congrArg _ (funext fun t => congrArg _ (funext fun keys =>
    congrArg _ (funext fun out₁ => ?_)))
  rcases out₁ with ⟨⟨⟨m₀, m₁⟩, state⟩, b₁⟩; dsimp only
  split <;> [simp only [ProbComp.eval_bind, ProbComp.eval_pure]; exact ProbComp.eval_pure false]

private theorem closeTo_bb1WordGameOn_ideal (P : FullDecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) {A : SelectiveIBEAdversaryOf (List Bool)} (bit : Bool) (n : ℕ)
    {Q₁ Q₂ : ℕ} (hB : P.BB1BoundsPred description A n Q₁ Q₂) :
    CloseTo (P.bb1WordGameOn description A bit n)
      (P.bb1IdealGame (description n) A bit n)
      (((4 + Q₁ + Q₂ : ℕ) : ℝ≥0∞) * (1 / 2 ^ n : ℝ≥0∞)) := by
  let d := description n
  rw [P.bb1WordGameOn_eq_explicit description A bit n, P.bb1IdealGame_eq_explicit d A bit n]
  refine CloseTo.bind_right (ProbComp.eval (A.target n)) fun t ht => ?_
  have hkeys : ∀ keys ∈ (ProbComp.eval (P.bb1IdealSetup d)).support,
      CloseTo
        ((ProbComp.eval ((OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (SignatureScheme.signingOracleOf (P.bb1WordKeyGen n d) keys.2))
          (A.choose n t.2 keys.1)).run [])).bind fun out₁ =>
          if bb1IsValidId P.toPairingGroupFamily d t.1 &&
              P.isElemT (d, out₁.1.1.1) && P.isElemT (d, out₁.1.1.2) then
            (ProbComp.eval (P.bb1WordEncrypt n d keys.1 t.1
              (if bit then out₁.1.1.2 else out₁.1.1.1))).bind fun ct =>
              (ProbComp.eval ((OracleComp.interpret
                (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
                  (SignatureScheme.signingOracleOf (P.bb1WordKeyGen n d) keys.2))
                (A.guess n out₁.1.2 ct)).run out₁.2)).bind fun out₂ =>
                PMF.pure (out₂.1 && !(out₂.2.contains t.1))
          else PMF.pure false)
        ((ProbComp.eval ((OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (SignatureScheme.signingOracleOf (P.bb1IdealKeyGen d) keys.2))
          (A.choose n t.2 keys.1)).run [])).bind fun out₁ =>
          if bb1IsValidId P.toPairingGroupFamily d t.1 &&
              P.isElemT (d, out₁.1.1.1) && P.isElemT (d, out₁.1.1.2) then
            (ProbComp.eval (P.bb1IdealEncrypt d keys.1 t.1
              (if bit then out₁.1.1.2 else out₁.1.1.1))).bind fun ct =>
              (ProbComp.eval ((OracleComp.interpret
                (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
                  (SignatureScheme.signingOracleOf (P.bb1IdealKeyGen d) keys.2))
                (A.guess n out₁.1.2 ct)).run out₁.2)).bind fun out₂ =>
                PMF.pure (out₂.1 && !(out₂.2.contains t.1))
          else PMF.pure false)
        ((Q₁ : ℝ≥0∞) * (1 / 2 ^ n : ℝ≥0∞) +
          (1 * (1 / 2 ^ n : ℝ≥0∞) + (Q₂ : ℝ≥0∞) * (1 / 2 ^ n : ℝ≥0∞))) := by
    intro keys hkeys'
    obtain ⟨hq₁, hq₂⟩ := hB t ht keys.1 (P.bb1MPKShape_idealSetup d hkeys')
    have hchooseClose := closeTo_run_sumHandler hq₁
      (fun q qs => P.closeTo_signingOracle_word_ideal n d keys.2 q qs) ([] : List (List Bool))
    exact hchooseClose.bind fun out₁ hout₁ =>
      P.bb1WordGameOn_challenge_closeTo n d A bit keys t out₁ (hq₂ _ _ _ _ out₁.1 hout₁)
  refine ((P.closeTo_bb1WordSetup_ideal n d).bind hkeys).mono (le_of_eq ?_)
  push_cast; ring

private theorem bb1SimCore_step_closeTo_ideal (P : FullDecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) {A : SelectiveIBEAdversaryOf (List Bool)} (bit : Bool) (n : ℕ)
    (u₀ : P.G₀.Carrier (description n)) (u₁ : P.G₁.Carrier (description n))
    (v₀ : P.G₀.Carrier (description n)) (w₁ : P.G₁.Carrier (description n))
    (z : P.GT.Carrier (description n)) (t : List Bool × List Bool)
    (ht : t ∈ (ProbComp.eval (A.target n)).support) (δNat : ℕ)
    {Q₁ Q₂ : ℕ} (hB : P.BB1BoundsPred description A n Q₁ Q₂) :
    let d := description n
    let u₀W := P.G₀.encode d u₀; let u₁W := P.G₁.encode d u₁; let v₀W := P.G₀.encode d v₀
    let δSim : ZMod (P.G₀.order d) := δNat
    CloseTo
      (if !bb1IsValidId P.toPairingGroupFamily d t.1 then PMF.pure false
      else
        let mpkW := bb1SimMPK P.toPairingGroupFamily d u₀W u₁W v₀W t.1 δNat
        let ctx : BB1SimCtx P.toPairingGroupFamily := ⟨n, d, t.1, u₀W, v₀W, δNat⟩
        (ProbComp.eval ((OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (bb1SimKeyHandler P.toPairingGroupFamily ctx))
          (A.choose n t.2 mpkW)).run false)).bind fun out₁ =>
          if P.isElemT (d, out₁.1.1.1) && P.isElemT (d, out₁.1.1.2) then
            let ctW := enc3Bits (P.GT.add (d, if bit then out₁.1.1.2 else out₁.1.1.1,
              P.GT.encode d z), P.G₁.encode d w₁, P.G₁.smul (d, δNat, P.G₁.encode d w₁))
            (ProbComp.eval ((OracleComp.interpret
              (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
                (bb1SimKeyHandler P.toPairingGroupFamily ctx))
              (A.guess n out₁.1.2 ctW)).run out₁.2)).bind fun out₂ =>
              PMF.pure (out₂.1 && !out₂.2)
          else PMF.pure false)
      (if !bb1IsValidId P.toPairingGroupFamily d t.1 then PMF.pure false
      else
        let mpkW := bb1SimMPK P.toPairingGroupFamily d u₀W u₁W v₀W t.1 δSim.val
        (ProbComp.eval ((OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (bb1IdealSimKeyHandler P.toPairingGroupFamily d t.1 u₀W v₀W δSim))
          (A.choose n t.2 mpkW)).run false)).bind fun out₁ =>
          if P.isElemT (d, out₁.1.1.1) && P.isElemT (d, out₁.1.1.2) then
            let ctW := enc3Bits (P.GT.add (d, if bit then out₁.1.1.2 else out₁.1.1.1,
              P.GT.encode d z), P.G₁.encode d w₁, P.G₁.smul (d, δSim.val, P.G₁.encode d w₁))
            (ProbComp.eval ((OracleComp.interpret
              (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
                (bb1IdealSimKeyHandler P.toPairingGroupFamily d t.1 u₀W v₀W δSim))
              (A.guess n out₁.1.2 ctW)).run out₁.2)).bind fun out₂ =>
              PMF.pure (out₂.1 && !out₂.2)
          else PMF.pure false)
      ((Q₁ : ℝ≥0∞) * (1 / 2 ^ n : ℝ≥0∞) + (Q₂ : ℝ≥0∞) * (1 / 2 ^ n : ℝ≥0∞)) := by
  intro d u₀W u₁W v₀W δSim
  split
  · exact (CloseTo.refl _).mono bot_le
  · rw [bb1SimMPK_nat_eq_val P.toPairingGroupFamily d u₀ u₁ v₀ t.1 δNat]
    simp_rw [show P.G₁.smul (d, δNat, P.G₁.encode d w₁) =
        P.G₁.smul (d, δSim.val, P.G₁.encode d w₁) by
      simp only [P.G₁.smul_encode, ZMod.natCast_zmod_val, δSim]]
    obtain ⟨hq₁, hq₂⟩ := hB t ht _ (P.bb1MPKShape_simMPK d u₀ u₁ v₀ t.1 δSim.val)
    have hkeyStep := closeTo_bb1SimKeyHandler_ideal P.toPairingGroupFamily n d t.1 u₀ v₀ δNat
    refine (closeTo_run_sumHandler hq₁ hkeyStep false).bind fun out₁ hout₁ => ?_
    split
    · rename_i hm
      simp only [Bool.and_eq_true] at hm
      have hmBit : P.isElemT (d, if bit then out₁.1.1.2 else out₁.1.1.1) = true := by
        cases bit <;> simp [hm]
      obtain ⟨m, hmEq⟩ := P.exists_encode_of_isElemT hmBit
      have hctShape : P.BB1CTShape d
          (enc3Bits (P.GT.add (d, if bit then out₁.1.1.2 else out₁.1.1.1, P.GT.encode d z),
            P.G₁.encode d w₁, P.G₁.smul (d, δSim.val, P.G₁.encode d w₁))) := by
        refine ⟨m + z, w₁, δSim • w₁, ?_⟩
        rw [hmEq, P.GT.add_encode, P.G₁.smul_encode, ZMod.natCast_zmod_val]
      exact (closeTo_run_sumHandler (hq₂ _ _ _ _ out₁.1 hout₁ _ (Or.inl hctShape))
        hkeyStep out₁.2).bind_left _
    · exact (CloseTo.refl _).mono bot_le

private theorem closeTo_bb1SimCore_ideal (P : FullDecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) {A : SelectiveIBEAdversaryOf (List Bool)} (bit : Bool) (n : ℕ)
    (u₀ : P.G₀.Carrier (description n)) (u₁ : P.G₁.Carrier (description n))
    (v₀ : P.G₀.Carrier (description n)) (w₁ : P.G₁.Carrier (description n))
    (z : P.GT.Carrier (description n)) {Q₁ Q₂ : ℕ} (hB : P.BB1BoundsPred description A n Q₁ Q₂) :
    CloseTo (ProbComp.eval (P.bb1SimCore A n (description n) u₀ u₁ v₀ w₁ z bit))
      (ProbComp.eval (P.bb1IdealSimCore A n (description n) u₀ u₁ v₀ w₁ z bit))
      (((1 + Q₁ + Q₂ : ℕ) : ℝ≥0∞) * (1 / 2 ^ n : ℝ≥0∞)) := by
  let d := description n
  dsimp only [bb1SimCore, bb1IdealSimCore]
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform,
    apply_ite (ProbComp.eval : ProbComp Bool → PMF Bool), ProbComp.eval_pure]
  refine CloseTo.bind_right (ProbComp.eval (A.target n)) fun t ht => ?_
  let k : ZMod (P.G₀.order d) → PMF Bool := fun δSim =>
    if !bb1IsValidId P.toPairingGroupFamily d t.1 then PMF.pure false
    else
      let u₀W := P.G₀.encode d u₀; let u₁W := P.G₁.encode d u₁; let v₀W := P.G₀.encode d v₀
      let mpkW := bb1SimMPK P.toPairingGroupFamily d u₀W u₁W v₀W t.1 δSim.val
      (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (bb1IdealSimKeyHandler P.toPairingGroupFamily d t.1 u₀W v₀W δSim))
        (A.choose n t.2 mpkW)).run false)).bind fun out₁ =>
        if P.isElemT (d, out₁.1.1.1) && P.isElemT (d, out₁.1.1.2) then
          let ctW := enc3Bits (P.GT.add (d, if bit then out₁.1.1.2 else out₁.1.1.1,
            P.GT.encode d z), P.G₁.encode d w₁, P.G₁.smul (d, δSim.val, P.G₁.encode d w₁))
          (ProbComp.eval ((OracleComp.interpret
            (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
              (bb1IdealSimKeyHandler P.toPairingGroupFamily d t.1 u₀W v₀W δSim))
            (A.guess n out₁.1.2 ctW)).run out₁.2)).bind fun out₂ =>
            PMF.pure (out₂.1 && !out₂.2)
        else PMF.pure false
  have hk : CloseTo
      ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun δNat =>
        k (δNat : ZMod (P.G₀.order d)))
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind k) (1 / 2 ^ n : ℝ≥0∞) :=
    closeTo_sampleExp_bind P.G₀ n d k
  have hδ := CloseTo.bind_right (ProbComp.eval (P.G₀.sampleExp n d)) fun δNat _ =>
    P.bb1SimCore_step_closeTo_ideal description bit n u₀ u₁ v₀ w₁ z t ht δNat hB
  refine (hδ.trans hk).mono (le_of_eq ?_)
  push_cast; ring

/-! ### Bit-independence of `dbdhRandomGame` and main Selective-ID security theorems -/

private theorem eval_bind_uniform_bb1SimCore (P : FullDecodablePairingGroupFamily)
    (d : P.G₀.Desc) (A : SelectiveIBEAdversaryOf (List Bool)) (n : ℕ)
    (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d) (w₁ : P.G₁.Carrier d)
    (bit : Bool) :
    ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ =>
      ProbComp.eval (P.bb1SimCore A n d u₀ u₁ v₀ w₁ (δ • P.GT.generator d) bit)) =
    ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ =>
      ProbComp.eval (P.bb1SimCore A n d u₀ u₁ v₀ w₁ (δ • P.GT.generator d) false)) := by
  dsimp only [bb1SimCore]
  simp only [ProbComp.eval_bind]
  rw [PMF.bind_comm]
  symm; rw [PMF.bind_comm]; symm
  refine congrArg _ (funext fun t => ?_)
  rw [PMF.bind_comm]
  symm; rw [PMF.bind_comm]; symm
  refine congrArg _ (funext fun δNat => ?_)
  split
  · rfl
  · simp only [ProbComp.eval_bind]
    rw [PMF.bind_comm]
    symm; rw [PMF.bind_comm]; symm
    refine congrArg _ (funext fun out₁ => ?_)
    rcases out₁ with ⟨⟨⟨m₀, m₁⟩, state⟩, b₁⟩
    dsimp only
    split
    · rename_i hm
      simp only [Bool.and_eq_true] at hm
      have hmBit : P.isElemT (d, if bit then m₁ else m₀) = true := by cases bit <;> simp [hm]
      obtain ⟨mBit, hmBit'⟩ := P.exists_encode_of_isElemT hmBit
      obtain ⟨m₀', hm₀'⟩ := P.exists_encode_of_isElemT hm.1
      let f : P.GT.Carrier d → PMF Bool := fun x =>
        (ProbComp.eval ((OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (bb1SimKeyHandler P.toPairingGroupFamily
              ⟨n, d, t.1, P.G₀.encode d u₀, P.G₀.encode d v₀, δNat⟩))
          (A.guess n state (enc3Bits (P.GT.encode d x, P.G₁.encode d w₁,
            P.G₁.smul (d, δNat, P.G₁.encode d w₁))))).run b₁)).bind fun out₂ =>
          PMF.pure (out₂.1 && !out₂.2)
      have hL : (fun δ : ZMod (P.G₀.order d) =>
          let c₀W := P.GT.add (d, if bit then m₁ else m₀, P.GT.encode d (δ • P.GT.generator d))
          (ProbComp.eval ((OracleComp.interpret
            (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
              (bb1SimKeyHandler P.toPairingGroupFamily
                ⟨n, d, t.1, P.G₀.encode d u₀, P.G₀.encode d v₀, δNat⟩))
            (A.guess n state (enc3Bits (c₀W, P.G₁.encode d w₁,
              P.G₁.smul (d, δNat, P.G₁.encode d w₁))))).run b₁)).bind fun out₂ =>
            PMF.pure (out₂.1 && !out₂.2)) = fun δ => f (δ • P.GT.generator d + mBit) := by
        funext δ; dsimp only [f]
        rw [hmBit', P.GT.add_encode, add_comm]
      have hR : (fun δ : ZMod (P.G₀.order d) =>
          let c₀W := P.GT.add (d, m₀, P.GT.encode d (δ • P.GT.generator d))
          (ProbComp.eval ((OracleComp.interpret
            (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
              (bb1SimKeyHandler P.toPairingGroupFamily
                ⟨n, d, t.1, P.G₀.encode d u₀, P.G₀.encode d v₀, δNat⟩))
            (A.guess n state (enc3Bits (c₀W, P.G₁.encode d w₁,
              P.G₁.smul (d, δNat, P.G₁.encode d w₁))))).run b₁)).bind fun out₂ =>
            PMF.pure (out₂.1 && !out₂.2)) = fun δ => f (δ • P.GT.generator d + m₀') := by
        funext δ; dsimp only [f]
        rw [hm₀', P.GT.add_encode, add_comm]
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, Bool.false_eq_true, ↓reduceIte]
      rw [hL, hR]
      exact (P.GT.toFamily.uniform_smul_generator_add d mBit f).trans
        (P.GT.toFamily.uniform_smul_generator_add d m₀' f).symm
    · rfl

private theorem eval_dbdhRandomExperiment_bb1SimCore_eq (P : FullDecodablePairingGroupFamily)
    (d : P.G₀.Desc) (A : SelectiveIBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    ProbComp.eval (dbdhRandomExperiment (P.G₀.order d) (P.G₀.generator d) (P.G₁.generator d)
      (P.GT.generator d) fun u₀ u₁ v₀ w₁ z => P.bb1SimCore A n d u₀ u₁ v₀ w₁ z bit) =
    ProbComp.eval (dbdhRandomExperiment (P.G₀.order d) (P.G₀.generator d) (P.G₁.generator d)
      (P.GT.generator d) fun u₀ u₁ v₀ w₁ z => P.bb1SimCore A n d u₀ u₁ v₀ w₁ z false) := by
  rw [eval_dbdhRandomExperiment, eval_dbdhRandomExperiment]
  simp_rw [eval_bind_uniform_bb1SimCore]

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
  have h1 := P.closeTo_bb1WordGameOn_ideal description bit n hB
  rw [P.bb1IdealGame_eq_idealSimCore d A bit n] at h1
  have h2 : CloseTo
      (ProbComp.eval (dbdhRealExperiment (P.G₀.order d) (P.G₀.generator d)
        (P.G₁.generator d) (P.GT.generator d) fun u₀ u₁ v₀ w₁ z =>
          P.bb1IdealSimCore A n d u₀ u₁ v₀ w₁ z bit))
      (ProbComp.eval (dbdhRealExperiment (P.G₀.order d) (P.G₀.generator d)
        (P.G₁.generator d) (P.GT.generator d) fun u₀ u₁ v₀ w₁ z =>
          P.bb1SimCore A n d u₀ u₁ v₀ w₁ z bit))
      (((1 + Q₁ + Q₂ : ℕ) : ℝ≥0∞) * (1 / 2 ^ n : ℝ≥0∞)) := by
    rw [eval_dbdhRealExperiment, eval_dbdhRealExperiment]
    refine CloseTo.bind_right (PMF.uniformOfFintype (ZMod (P.G₀.order d))) fun α _ =>
      CloseTo.bind_right (PMF.uniformOfFintype (ZMod (P.G₀.order d))) fun β _ =>
        CloseTo.bind_right (PMF.uniformOfFintype (ZMod (P.G₀.order d))) fun γ _ =>
          (P.closeTo_bb1SimCore_ideal description bit n _ _ _ _ _ hB).symm
  refine (h1.trans h2).mono (le_of_eq ?_)
  push_cast; ring

private theorem advantage_uniform_bool_eq_guessingAdvantage (g : Game) :
    Game.advantage g (PMF.uniformOfFintype Bool) = Game.guessingAdvantage g := rfl

/-- Concrete tight selective-ID security bound for word-level `BB1`: the advantage of every
uniform strict (oracle) PPT selective adversary `A` is bounded by twice the `DecisionBDH`
advantage of `P.bb1ToDBDH A` plus a `PolynomiallyBounded / 2 ^ n` `sampleExp` error term. -/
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
      ← P.eval_dbdhRealGame_bb1ToDBDH description A n,
      P.eval_dbdhRandomGame_bb1ToDBDH _ A n,
      ← advantage_uniform_bool_eq_guessingAdvantage]
  have htri := ((Game.advantage_triangle _ (g false) _).trans
    (add_le_add le_rfl (Game.advantage_triangle _ (g true) _))).trans
    (add_le_add (hct false) (add_le_add (le_of_eq hdbdh)
      ((Game.advantage_comm _ _).trans_le (hct true))))
  refine htri.trans (le_of_eq ?_)
  dsimp only
  push_cast
  ring

/-- **Boneh–Boyen (`BB1`) IBE is selectively secure (`IBESelectiveOn`) in the standard model under
`PairingGroupFamily.DecisionBDH`** ([BonehShoup2023], Section 15.6.3, Theorem 15.7). -/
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

/-- Dot-notation alias for `FullDecodablePairingGroupFamily.bb1WordIBE_ibeSelectiveOn`. -/
theorem PairingGroupFamily.DecisionBDH.bb1WordIBE_ibeSelectiveOn
    (P : FullDecodablePairingGroupFamily) {description : ℕ → P.G₀.Desc}
    (hDBDH : P.DecisionBDH fun n => PMF.pure (description n))
    (hdescription : PolynomiallyBounded fun n => (P.G₀.encDesc (description n)).length) :
    Encryption.IBESelectiveOn (P.bb1Valid description) encBits (P.bb1WordIBE description) :=
  P.bb1WordIBE_ibeSelectiveOn hDBDH hdescription

end Cslib.Crypto
