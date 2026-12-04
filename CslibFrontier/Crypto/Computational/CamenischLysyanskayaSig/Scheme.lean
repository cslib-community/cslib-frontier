/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CamenischLysyanskayaSig
public import CslibFrontier.Crypto.Computational.Pairing.BLS
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.Statistical
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# Word-level Camenisch–Lysyanskaya signatures (Scheme A)

Word-level key generation, signing, re-randomization, and pairing-based verification for the
asymmetric `(G₀, G₁, GT)` Camenisch–Lysyanskaya Scheme A signature scheme over any
`DecodablePairingGroupFamily` `P`, together with uniform strict-PPT / polynomial-time
certificates, perfect completeness, message binding, and statistical re-randomization
unlinkability.

Here `P.G₀` is the first source group carrying signatures `(a, b, c)` (with polytime canonical
membership via `P.decode₀`), `P.G₁` is the second source group carrying public keys `(X, Y)`, and
`P.GT` is the target group. Canonical scalar messages are little-endian bit strings `msg` such
that `encNat (ofBits msg) = msg` and `ofBits msg < P.G₀.order d`.

## Main definitions

* `Cslib.Crypto.CamenischLysyanskayaSig.toParams`: instantiate algebraic `Params` from a
  `PairingGroupFamily`.
* `Cslib.Crypto.CamenischLysyanskayaSig.sampleNonzeroExp`: strict-PPT sampler for an almost
  uniform nonzero exponent in `{1, ..., q - 1}`.
* `Cslib.Crypto.CamenischLysyanskayaSig.isValidMsg`,
  `Cslib.Crypto.CamenischLysyanskayaSig.decodeMsg`,
  `Cslib.Crypto.CamenischLysyanskayaSig.encodeSig`,
  `Cslib.Crypto.CamenischLysyanskayaSig.decodeSig`,
  `Cslib.Crypto.CamenischLysyanskayaSig.encodePK`: canonical word codecs for messages, signatures,
  and public keys.
* `Cslib.Crypto.CamenischLysyanskayaSig.clKeyGenWord`,
  `Cslib.Crypto.CamenischLysyanskayaSig.clSignWord`,
  `Cslib.Crypto.CamenischLysyanskayaSig.clRerandWord`,
  `Cslib.Crypto.CamenischLysyanskayaSig.clVerifyWord`: word-level Scheme A algorithms.

## Main results

* `Cslib.Crypto.CamenischLysyanskayaSig.isPPTOn_sampleNonzeroExp`,
  `Cslib.Crypto.CamenischLysyanskayaSig.closeTo_sampleNonzeroExp_units`: efficiency and
  statistical closeness (`1 / 2 ^ n`) of `sampleNonzeroExp` to uniform units `(ZMod q)ˣ`.
* `Cslib.Crypto.CamenischLysyanskayaSig.isPPTOn_clKeyGenWord`,
  `Cslib.Crypto.CamenischLysyanskayaSig.isPPTOn_clSignWord`,
  `Cslib.Crypto.CamenischLysyanskayaSig.isPPTOn_clRerandWord`,
  `Cslib.Crypto.CamenischLysyanskayaSig.computableInPolyTime_clVerifyWord`: uniform strict-PPT
  and polynomial-time certificates.
* `Cslib.Crypto.CamenischLysyanskayaSig.clVerifyWord_iff_verify`,
  `Cslib.Crypto.CamenischLysyanskayaSig.clVerifyWord_clSignWord`,
  `Cslib.Crypto.CamenischLysyanskayaSig.clVerifyWord_clRerandWord`,
  `Cslib.Crypto.CamenischLysyanskayaSig.clVerifyWord_message_binding`,
  `Cslib.Crypto.CamenischLysyanskayaSig.closeTo_clRerandWord_unlinkable`: soundness, completeness,
  re-randomization invariance, message binding, and `2 / 2 ^ n` statistical unlinkability.
-/

public section

namespace Cslib.Crypto.CamenischLysyanskayaSig

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal Cslib.Probability.PMF

/-! ### Pairing-family instantiation and nondegeneracy -/

/-- Instantiate algebraic Scheme A parameters from a `PairingGroupFamily` at descriptor `d`. -/
@[expose] def toParams (P : PairingGroupFamily) (d : P.G₀.Desc) :
    Params (P.G₀.order d) (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) where
  g₁ := P.G₀.generator d
  g₂ := P.G₁.generator d
  pair := P.pair d

/-- Nondegeneracy of `P.pair d` at the second generator `P.G₁.generator d`. -/
theorem pair_nondegenerate (P : PairingGroupFamily) (d : P.G₀.Desc)
    (u : P.G₀.Carrier d) (h : P.pair d u (P.G₁.generator d) = 0) : u = 0 := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  obtain ⟨k, rfl⟩ := P.G₀.smul_generator_surjective d u
  rw [map_smul, LinearMap.smul_apply, P.pair_generator, smul_eq_zero] at h
  rcases h with rfl | hgt
  · exact zero_smul _ _
  · exact absurd hgt (P.GT.generator_ne_zero d)

/-! ### Compound encodings and signature decoder -/

/-- Encoding of a word-level CL public key `(d, X, Y)`. -/
abbrev encCLPK (P : PairingGroupFamily) : (P.G₀.Desc × List Bool × List Bool) ↪ List Bool :=
  encProd P.G₀.encDesc (encProd encBits encBits)

/-- Encoding of a word-level CL secret key `(d, x, y)`. -/
abbrev encCLSK (P : PairingGroupFamily) : (P.G₀.Desc × ℕ × ℕ) ↪ List Bool :=
  encProd P.G₀.encDesc (encProd encNat encNat)

/-- Encoding of a word-level CL signature triple `(a, b, c)`. -/
abbrev encCLSig : (List Bool × List Bool × List Bool) ↪ List Bool :=
  encProd encBits (encProd encBits encBits)

/-- Encoding of the input `(n, sk, msg)` to `clSignWord`. -/
abbrev encCLSignInput (P : PairingGroupFamily) :
    (ℕ × (P.G₀.Desc × ℕ × ℕ) × List Bool) ↪ List Bool :=
  encProd encUnary (encProd (encCLSK P) encBits)

/-- Encoding of the input `(n, d, sig)` to `clRerandWord`. -/
abbrev encCLRerandInput (P : PairingGroupFamily) : (ℕ × P.G₀.Desc × List Bool) ↪ List Bool :=
  encProd encUnary (encProd P.G₀.encDesc encBits)

/-- Encoding of the input `(pk, msg, sig)` to `clVerifyWord`. -/
abbrev encCLVerifyInput (P : PairingGroupFamily) :
    ((P.G₀.Desc × List Bool × List Bool) × List Bool × List Bool) ↪ List Bool :=
  encProd (encCLPK P) (encProd encBits encBits)

/-- Total polynomial-time decoder for a framed signature triple `(a, b, c)`. -/
@[expose] def clSigDecoder : Decoder encCLSig :=
  Decoder.pair Decoder.bits (Decoder.pair Decoder.bits Decoder.bits)

/-! ### Nonzero exponent sampler -/

/-- Strict-PPT sampler drawing an almost uniform nonzero exponent in `{1, ..., q - 1}`. -/
@[expose] noncomputable def sampleNonzeroExp (F : PrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) : ProbComp ℕ :=
  (· + 1) <$> ProbComp.sampleModNat (n + (encNat (F.order d)).length) (F.order d - 1)

/-- `sampleNonzeroExp` is uniformly strict PPT in `(n, d)`. -/
@[program_certificate] theorem isPPTOn_sampleNonzeroExp (F : PrimeOrderGroupFamily)
    {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ} {d : γ → F.Desc}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc) :
    IsPPTOn encIn encNat (fun a => sampleNonzeroExp F (n a) (d a)) := by
  have hord := F.computableInPolyTime_order.comp hd
  have hwidth := hn.unary_add' ((ComputableInPolyTime.encoding_length encNat).comp hord)
  have hmod := ComputableInPolyTime.binary_sub' hord
    (ComputableInPolyTime.const (encIn := encIn) (encOut := encNat) 1)
  have hadd : ComputableInPolyTime (fun r : ℕ => r + 1) encNat encNat :=
    ComputableInPolyTime.binary_add' (by fun_prop)
      (ComputableInPolyTime.const (encIn := encNat) (encOut := encNat) 1)
  exact (isPPTOn_sampleModNat hwidth hmod).map hadd

/-- Every output of `sampleNonzeroExp` lies strictly in `{1, ..., q - 1}`. -/
theorem mem_support_sampleNonzeroExp (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {r : ℕ} (hr : r ∈ (ProbComp.eval (sampleNonzeroExp F n d)).support) :
    1 ≤ r ∧ r < F.order d := by
  have hq : 2 ≤ F.order d := (F.prime_order d).two_le
  simp only [sampleNonzeroExp, ProbComp.eval_map, PMF.mem_support_map_iff] at hr
  rcases hr with ⟨t, ht, rfl⟩
  simp only [ProbComp.sampleModNat, ProbComp.eval_map, PMF.mem_support_map_iff] at ht
  rcases ht with ⟨raw, _, rfl⟩
  have hlt : raw % (F.order d - 1) < F.order d - 1 := Nat.mod_lt raw (by omega)
  omega

/-- Every output of `sampleNonzeroExp` casts to a nonzero element of `ZMod q`. -/
theorem natCast_ne_zero_of_mem_sampleNonzeroExp (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {r : ℕ} (hr : r ∈ (ProbComp.eval (sampleNonzeroExp F n d)).support) :
    (r : ZMod (F.order d)) ≠ 0 := by
  obtain ⟨h1, hlt⟩ := mem_support_sampleNonzeroExp F n d hr
  intro h0
  have hdvd : F.order d ∣ r := (ZMod.natCast_eq_zero_iff r (F.order d)).mp h0
  exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)

/-- Bijection between `ZMod (q - 1)` and `(ZMod q)ˣ` for prime `q`, sending `t ↦ (t.val + 1)`. -/
private noncomputable def zmodPredEquivUnits (q : ℕ) [Fact q.Prime] [NeZero (q - 1)] :
    ZMod (q - 1) ≃ (ZMod q)ˣ := by
  have hq : 2 ≤ q := (Fact.out : q.Prime).two_le
  refine Equiv.ofBijective (fun t : ZMod (q - 1) =>
    Units.mk0 ((t.val + 1 : ℕ) : ZMod q) (by
      intro h0
      have hdvd := (ZMod.natCast_eq_zero_iff (t.val + 1) q).mp h0
      have hlt : t.val + 1 < q := by have := t.val_lt; omega
      exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega))) ?_
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · intro t₁ t₂ h
    have hval := congrArg (fun u : (ZMod q)ˣ => (u : ZMod q).val) h
    have hlt₁ : t₁.val + 1 < q := by have := t₁.val_lt; omega
    have hlt₂ : t₂.val + 1 < q := by have := t₂.val_lt; omega
    simp only [Units.val_mk0, ZMod.val_natCast, Nat.mod_eq_of_lt hlt₁,
      Nat.mod_eq_of_lt hlt₂] at hval
    exact ZMod.val_injective (q - 1) (by omega)
  · simp [ZMod.card, ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : q.Prime)]

/-- `sampleNonzeroExp` is within statistical distance `1 / 2 ^ n` of uniform units `(ZMod q)ˣ`. -/
theorem closeTo_sampleNonzeroExp_units (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    CloseTo ((ProbComp.eval (sampleNonzeroExp F n d)).map (Nat.cast : ℕ → ZMod (F.order d)))
      ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).map Units.val) (1 / 2 ^ n : ℝ≥0) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have hq : 2 ≤ F.order d := (F.prime_order d).two_le
  have : NeZero (F.order d - 1) := ⟨by omega⟩
  have hmap :
      ((ProbComp.eval (sampleNonzeroExp F n d)).map (Nat.cast : ℕ → ZMod (F.order d))) =
        ((ProbComp.eval (ProbComp.sampleModNat (n + (encNat (F.order d)).length)
          (F.order d - 1))).map (Nat.cast : ℕ → ZMod (F.order d - 1))).map
            (fun t => ((zmodPredEquivUnits (F.order d) t : (ZMod (F.order d))ˣ) :
              ZMod (F.order d))) := by
    rw [sampleNonzeroExp, ProbComp.eval_map, PMF.map_comp, PMF.map_comp]
    rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
    refine PMF.bind_congr_on_support _ _ _ fun r hr => ?_
    simp only [ProbComp.sampleModNat, ProbComp.eval_map, PMF.mem_support_map_iff] at hr
    rcases hr with ⟨raw, _, rfl⟩
    have hlt : raw % (F.order d - 1) < F.order d - 1 := Nat.mod_lt raw (by omega)
    simp only [Function.comp_apply, zmodPredEquivUnits, Equiv.ofBijective_apply, Units.val_mk0,
      ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hunif :
      (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map Units.val =
        (PMF.uniformOfFintype (ZMod (F.order d - 1))).map
          (fun t => ((zmodPredEquivUnits (F.order d) t : (ZMod (F.order d))ˣ) :
            ZMod (F.order d))) := by
    rw [← PMF.uniformOfFintype_map_equiv (zmodPredEquivUnits (F.order d)), PMF.map_comp]; rfl
  have hord_le : ((F.order d - 1 : ℕ) : ℝ) ≤ 2 ^ (encNat (F.order d)).length := by
    have h1 : F.order d - 1 ≤ F.order d := Nat.sub_le _ _
    have h2 : F.order d ≤ 2 ^ (encNat (F.order d)).length := by
      simpa only [encNat_apply, ← Nat.size_eq_bits_len] using (Nat.lt_size_self (F.order d)).le
    exact_mod_cast h1.trans h2
  have hbase : CloseTo
      ((ProbComp.eval (ProbComp.sampleModNat (n + (encNat (F.order d)).length)
        (F.order d - 1))).map (Nat.cast : ℕ → ZMod (F.order d - 1)))
      (PMF.uniformOfFintype (ZMod (F.order d - 1))) (1 / 2 ^ n : ℝ≥0) := by
    refine Game.closeTo_of_advantage_decide_le fun E => ?_
    rw [← NNReal.coe_le_coe, Game.advantage_eq_nndist, coe_nndist, ← PMF.bind_pure_comp,
      ← PMF.bind_pure_comp]
    refine (PMF.dist_bind_le _ _ _).trans
      ((ProbComp.dist_map_natCast_eval_sampleModNat_le _ _).trans ?_)
    rw [Nat.add_comm n, pow_add, ← div_div]
    simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_pow, NNReal.coe_ofNat] using
      div_le_div_of_nonneg_right ((div_le_one (by positivity)).mpr hord_le) (by positivity)
  rw [hmap, hunif]
  exact hbase.map _

/-! ### Canonical message, signature, and public-key codecs -/

/-- Boolean test checking whether `msg` is the canonical binary encoding of a natural `< q`. -/
@[expose] def isValidMsg (F : PrimeOrderGroupFamily) (d : F.Desc) (msg : List Bool) : Bool :=
  (encNat (ofBits msg) == msg) && decide (ofBits msg < F.order d)

/-- Partial decoder for canonical scalar messages in `ZMod q`. -/
@[expose] def decodeMsg (F : PrimeOrderGroupFamily) (d : F.Desc) (msg : List Bool) :
    Option (ZMod (F.order d)) :=
  if isValidMsg F d msg then some (ofBits msg : ZMod (F.order d)) else none

/-- `isValidMsg` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_isValidMsg (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime (fun p : F.Desc × List Bool => isValidMsg F p.1 p.2)
      (encProd F.encDesc encBits) encBool := by
  have hd := ComputableInPolyTime.fst F.encDesc encBits
  have hmsg := ComputableInPolyTime.snd F.encDesc encBits
  have hval := ComputableInPolyTime.bitsToNat.comp hmsg
  have hcanon := (ComputableInPolyTime.natBits.comp hval).beq hmsg
  have hlt := ComputableInPolyTime.binary_lt' hval (F.computableInPolyTime_order.comp hd)
  exact hcanon.bool_and' hlt

/-- Decoding `encNat m` for `m < q` recovers `(m : ZMod q)`. -/
theorem decodeMsg_encNat (F : PrimeOrderGroupFamily) (d : F.Desc) {m : ℕ} (hm : m < F.order d) :
    decodeMsg F d (encNat m) = some (m : ZMod (F.order d)) := by
  simp [decodeMsg, isValidMsg, hm]

/-- Canonical message decoding is injective on accepted words. -/
theorem decodeMsg_injective (F : PrimeOrderGroupFamily) (d : F.Desc)
    {msg₁ msg₂ : List Bool} {m : ZMod (F.order d)}
    (h₁ : decodeMsg F d msg₁ = some m) (h₂ : decodeMsg F d msg₂ = some m) :
    msg₁ = msg₂ := by
  simp only [decodeMsg, isValidMsg, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h₁ h₂
  split_ifs at h₁ with hv₁
  · split_ifs at h₂ with hv₂
    · have hcast : (ofBits msg₁ : ZMod (F.order d)) = (ofBits msg₂ : ZMod (F.order d)) := by
        have := Option.some.inj h₁; have := Option.some.inj h₂; exact this ▸ ‹_›
      have hval := congrArg ZMod.val hcast
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hv₁.2,
        Nat.mod_eq_of_lt hv₂.2] at hval
      rw [← hv₁.1, ← hv₂.1, hval]

/-- Encode a Scheme A signature `(a, b, c)` as a framed word triple. -/
@[expose] def encodeSig (P : PairingGroupFamily) (d : P.G₀.Desc)
    (σ : Sig (P.G₀.Carrier d)) : List Bool :=
  encCLSig (P.G₀.encode d σ.a, P.G₀.encode d σ.b, P.G₀.encode d σ.c)

/-- Canonical partial decoder for Scheme A signatures over a `DecodablePairingGroupFamily`. -/
@[expose] def decodeSig (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (sig : List Bool) : Option (Sig (P.G₀.Carrier d)) :=
  let (aW, bW, cW) := clSigDecoder.decode sig
  if encCLSig (aW, bW, cW) == sig then
    match P.decode₀ d aW, P.decode₀ d bW, P.decode₀ d cW with
    | some a, some b, some c => some ⟨a, b, c⟩
    | _, _, _ => none
  else none

/-- Decoding an encoded signature recovers it. -/
theorem decodeSig_encodeSig (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (σ : Sig (P.G₀.Carrier d)) :
    decodeSig P d (encodeSig P.toPairingGroupFamily d σ) = some σ := by
  unfold decodeSig encodeSig
  rw [clSigDecoder.decode_enc]
  simp [P.decode₀_encode]

/-- Canonical signature decoding implies the input word equals `encodeSig`. -/
theorem encodeSig_eq_of_decodeSig_eq_some (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    {sig : List Bool} {σ : Sig (P.G₀.Carrier d)} (h : decodeSig P d sig = some σ) :
    sig = encodeSig P.toPairingGroupFamily d σ := by
  unfold decodeSig at h
  rcases hdec : clSigDecoder.decode sig with ⟨aW, bW, cW⟩
  rw [hdec] at h
  dsimp only at h
  split_ifs at h with hframe
  · cases ha : P.decode₀ d aW <;> cases hb : P.decode₀ d bW <;> cases hc : P.decode₀ d cW <;>
      simp only [ha, hb, hc, reduceCtorEq, Option.some.injEq] at h
    subst h
    have heq := beq_iff_eq.mp hframe
    rw [← heq, encodeSig, P.encode_eq_of_decode₀_eq_some ha, P.encode_eq_of_decode₀_eq_some hb,
      P.encode_eq_of_decode₀_eq_some hc]

/-- Encode a Scheme A public key together with its group descriptor `d`. -/
@[expose] def encodePK (P : PairingGroupFamily) (d : P.G₀.Desc)
    (pk : PublicKey (P.G₁.Carrier d)) : P.G₀.Desc × List Bool × List Bool :=
  (d, P.G₁.encode d pk.X, P.G₁.encode d pk.Y)

/-! ### Word-level Scheme A algorithms and efficiency certificates -/

/-- Word-level Scheme A key generation: sample `x, y` via `sampleExp` and return
`((d, x • g₁, y • g₁), (d, x, y))`. -/
@[expose] noncomputable def clKeyGenWord (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) :
    ProbComp ((P.G₀.Desc × List Bool × List Bool) × (P.G₀.Desc × ℕ × ℕ)) := do
  let x ← P.G₀.sampleExp n d
  let y ← P.G₀.sampleExp n d
  let g₁ := P.G₁.encode d (P.G₁.generator d)
  return ((d, P.G₁.smul (d, x, g₁), P.G₁.smul (d, y, g₁)), (d, x, y))

/-- Word-level Scheme A signing: sample nonzero `r ← sampleNonzeroExp` and compute
`(r • g₀, y • (r • g₀), ((x + m * x * y) % q) • (r • g₀))`. -/
@[expose] noncomputable def clSignWord (P : PairingGroupFamily) (n : ℕ) :
    (P.G₀.Desc × ℕ × ℕ) → List Bool → ProbComp (List Bool)
  | (d, x, y), msg => do
    let r ← sampleNonzeroExp P.G₀ n d
    let m := ofBits msg
    let q := P.G₀.order d
    let g₀ := P.G₀.encode d (P.G₀.generator d)
    let aW := P.G₀.smul (d, r, g₀)
    let bW := P.G₀.smul (d, y % q, aW)
    let e := (x + m * x * y) % q
    let cW := P.G₀.smul (d, e, aW)
    return encCLSig (aW, bW, cW)

/-- Word-level Scheme A signature re-randomization: scale each component by nonzero `t`. -/
@[expose] noncomputable def clRerandWord (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (sig : List Bool) : ProbComp (List Bool) := do
  let t ← sampleNonzeroExp P.G₀ n d
  let (aW, bW, cW) := clSigDecoder.decode sig
  return encCLSig (P.G₀.smul (d, t, aW), P.G₀.smul (d, t, bW), P.G₀.smul (d, t, cW))

/-- Word-level Scheme A pairing verification on `(pk, msg, sig)`. -/
@[expose] def clVerifyWord (P : DecodablePairingGroupFamily) :
    (P.G₀.Desc × List Bool × List Bool) → List Bool → List Bool → Bool
  | (d, xW, yW), msg, sig =>
    let (aW, bW, cW) := clSigDecoder.decode sig
    let g₁ := P.G₁.encode d (P.G₁.generator d)
    let m := ofBits msg
    isValidMsg P.G₀ d msg &&
      (encCLSig (aW, bW, cW) == sig) &&
      P.isElem₀ (d, aW) && P.isElem₀ (d, bW) && P.isElem₀ (d, cW) &&
      (aW != P.G₀.encode d 0) &&
      (P.pairEncoded (d, aW, yW) == P.pairEncoded (d, bW, g₁)) &&
      (P.pairEncoded (d, P.G₀.add (d, aW, P.G₀.smul (d, m, bW)), xW) ==
        P.pairEncoded (d, cW, g₁))

/-- `clKeyGenWord` is uniformly strict PPT in `(n, d)`. -/
@[program_certificate] theorem isPPTOn_clKeyGenWord (P : PairingGroupFamily) :
    IsPPTOn (encProd encUnary P.G₀.encDesc) (encProd (encCLPK P) (encCLSK P))
      (fun p => clKeyGenWord P p.1 p.2) := by
  let E0 := encProd encUnary P.G₀.encDesc
  let E1 := encProd E0 encNat
  let E2 := encProd E1 encNat
  have h1 : IsPPTOn E0 encNat (fun p => P.G₀.sampleExp p.1 p.2) :=
    P.G₀.isPPTOn_sampleExp (ComputableInPolyTime.fst encUnary P.G₀.encDesc)
      (ComputableInPolyTime.snd encUnary P.G₀.encDesc)
  have h2 : IsPPTOn E1 encNat (fun p => P.G₀.sampleExp p.1.1 p.1.2) :=
    P.G₀.isPPTOn_sampleExp (ComputableInPolyTime.fst E0 encNat).fst'
      (ComputableInPolyTime.fst E0 encNat).snd'
  have hd : ComputableInPolyTime (fun p : ((ℕ × P.G₀.Desc) × ℕ) × ℕ => p.1.1.2) E2 P.G₀.encDesc :=
    (ComputableInPolyTime.fst E1 encNat).fst'.snd'
  have hx : ComputableInPolyTime (fun p : ((ℕ × P.G₀.Desc) × ℕ) × ℕ => p.1.2) E2 encNat :=
    (ComputableInPolyTime.fst E1 encNat).snd'
  have hy : ComputableInPolyTime (fun p : ((ℕ × P.G₀.Desc) × ℕ) × ℕ => p.2) E2 encNat :=
    ComputableInPolyTime.snd E1 encNat
  have hg₁ := P.G₁.computableInPolyTime_encode_generator hd
  have hX := P.G₁.computableInPolyTime_smul.comp (hd.prod (hx.prod hg₁))
  have hY := P.G₁.computableInPolyTime_smul.comp (hd.prod (hy.prod hg₁))
  let outFn (q : (ℕ × P.G₀.Desc) × ℕ) (y : ℕ) :=
    ((q.1.2, P.G₁.smul (q.1.2, q.2, P.G₁.encode q.1.2 (P.G₁.generator q.1.2)),
      P.G₁.smul (q.1.2, y, P.G₁.encode q.1.2 (P.G₁.generator q.1.2))), (q.1.2, q.2, y))
  have hout : ComputableInPolyTime (fun p : ((ℕ × P.G₀.Desc) × ℕ) × ℕ => outFn p.1 p.2)
      E2 (encProd (encCLPK P) (encCLSK P)) :=
    (hd.prod (hX.prod hY)).prod (hd.prod (hx.prod hy))
  have hstep : IsPPTOn E1 (encProd (encCLPK P) (encCLSK P))
      (fun q => outFn q <$> P.G₀.sampleExp q.1.1 q.1.2) :=
    h2.map_with (f := outFn) hout
  have hmain := h1.bind_with (second := fun p x => outFn (p, x) <$> P.G₀.sampleExp p.1 p.2) hstep
  have hEq : (fun p : ℕ × P.G₀.Desc => do
        let x ← P.G₀.sampleExp p.1 p.2
        outFn (p, x) <$> P.G₀.sampleExp p.1 p.2) =
      fun p => clKeyGenWord P p.1 p.2 := by
    funext ⟨n, d⟩; simp [clKeyGenWord, outFn, bind_pure_comp]
  exact hEq ▸ hmain

/-- `clSignWord` is uniformly strict PPT in `(n, sk, msg)`. -/
@[program_certificate] theorem isPPTOn_clSignWord (P : PairingGroupFamily) :
    IsPPTOn (encCLSignInput P) encBits (fun p => clSignWord P p.1 p.2.1 p.2.2) := by
  let E0 := encCLSignInput P
  have h0_n := ComputableInPolyTime.fst encUnary (encProd (encCLSK P) encBits)
  have h0_sk := (ComputableInPolyTime.snd encUnary (encProd (encCLSK P) encBits)).fst'
  have h0_d := h0_sk.fst'
  have hsamp : IsPPTOn E0 encNat (fun p => sampleNonzeroExp P.G₀ p.1 p.2.1.1) :=
    isPPTOn_sampleNonzeroExp P.G₀ h0_n h0_d
  have h1_0 := ComputableInPolyTime.fst E0 encNat
  have hr := ComputableInPolyTime.snd E0 encNat
  have hsk := h1_0.snd'.fst'
  have hd := hsk.fst'
  have hx := hsk.snd'.fst'
  have hy := hsk.snd'.snd'
  have hm := ComputableInPolyTime.bitsToNat.comp h1_0.snd'.snd'
  have hq := P.G₀.computableInPolyTime_order.comp hd
  have hg₀ := P.G₀.computableInPolyTime_encode_generator hd
  have ha := P.G₀.computableInPolyTime_smul.comp (hd.prod (hr.prod hg₀))
  have hyq := ComputableInPolyTime.binary_mod' hy hq
  have hb := P.G₀.computableInPolyTime_smul.comp (hd.prod (hyq.prod ha))
  have hmx := ComputableInPolyTime.binary_mul.comp (hm.prod hx)
  have hmxy := ComputableInPolyTime.binary_mul.comp (hmx.prod hy)
  have he := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_add' hx hmxy) hq
  have hc := P.G₀.computableInPolyTime_smul.comp (hd.prod (he.prod ha))
  let outFn (p : ℕ × (P.G₀.Desc × ℕ × ℕ) × List Bool) (r : ℕ) : List Bool :=
    let d := p.2.1.1; let x := p.2.1.2.1; let y := p.2.1.2.2
    let aW := P.G₀.smul (d, r, P.G₀.encode d (P.G₀.generator d))
    encCLSig (aW, P.G₀.smul (d, y % P.G₀.order d, aW),
      P.G₀.smul (d, (x + ofBits p.2.2 * x * y) % P.G₀.order d, aW))
  have hout : ComputableInPolyTime (fun pair => outFn pair.1 pair.2) (encProd E0 encNat) encBits :=
    (ha.prod (hb.prod hc)).encoding_comp
  have hmain := hsamp.map_with (f := outFn) hout
  have hEq : (fun p : ℕ × (P.G₀.Desc × ℕ × ℕ) × List Bool =>
        outFn p <$> sampleNonzeroExp P.G₀ p.1 p.2.1.1) =
      fun p => clSignWord P p.1 p.2.1 p.2.2 := by
    funext ⟨n, ⟨d, x, y⟩, msg⟩; simp [clSignWord, outFn, bind_pure_comp]
  exact hEq ▸ hmain

/-- `clRerandWord` is uniformly strict PPT in `(n, d, sig)`. -/
@[program_certificate] theorem isPPTOn_clRerandWord (P : PairingGroupFamily) :
    IsPPTOn (encCLRerandInput P) encBits (fun p => clRerandWord P p.1 p.2.1 p.2.2) := by
  let E0 := encCLRerandInput P
  have h0_n := ComputableInPolyTime.fst encUnary (encProd P.G₀.encDesc encBits)
  have h0_d := (ComputableInPolyTime.snd encUnary (encProd P.G₀.encDesc encBits)).fst'
  have hsamp : IsPPTOn E0 encNat (fun p => sampleNonzeroExp P.G₀ p.1 p.2.1) :=
    isPPTOn_sampleNonzeroExp P.G₀ h0_n h0_d
  have h1_0 := ComputableInPolyTime.fst E0 encNat
  have ht := ComputableInPolyTime.snd E0 encNat
  have hd := h1_0.snd'.fst'
  have hdec := clSigDecoder.computableInPolyTime.comp h1_0.snd'.snd'
  have ha := P.G₀.computableInPolyTime_smul.comp (hd.prod (ht.prod hdec.fst'))
  have hb := P.G₀.computableInPolyTime_smul.comp (hd.prod (ht.prod hdec.snd'.fst'))
  have hc := P.G₀.computableInPolyTime_smul.comp (hd.prod (ht.prod hdec.snd'.snd'))
  let outFn (p : ℕ × P.G₀.Desc × List Bool) (t : ℕ) : List Bool :=
    encCLSig (P.G₀.smul (p.2.1, t, (clSigDecoder.decode p.2.2).1),
      P.G₀.smul (p.2.1, t, (clSigDecoder.decode p.2.2).2.1),
      P.G₀.smul (p.2.1, t, (clSigDecoder.decode p.2.2).2.2))
  have hout : ComputableInPolyTime (fun pair => outFn pair.1 pair.2) (encProd E0 encNat) encBits :=
    (ha.prod (hb.prod hc)).encoding_comp
  have hmain := hsamp.map_with (f := outFn) hout
  have hEq : (fun p : ℕ × P.G₀.Desc × List Bool => outFn p <$> sampleNonzeroExp P.G₀ p.1 p.2.1) =
      fun p => clRerandWord P p.1 p.2.1 p.2.2 := by
    funext ⟨n, d, sig⟩; simp [clRerandWord, outFn, bind_pure_comp]
  exact hEq ▸ hmain

/-- `clVerifyWord` is computable in plain polynomial time. -/
@[fun_prop, program_certificate] theorem computableInPolyTime_clVerifyWord
    (P : DecodablePairingGroupFamily) :
    ComputableInPolyTime (fun p => clVerifyWord P p.1 p.2.1 p.2.2)
      (encCLVerifyInput P.toPairingGroupFamily) encBool := by
  have hpk := ComputableInPolyTime.fst (encCLPK P.toPairingGroupFamily) (encProd encBits encBits)
  have hms := ComputableInPolyTime.snd (encCLPK P.toPairingGroupFamily) (encProd encBits encBits)
  have hd := hpk.fst'
  have hxW := hpk.snd'.fst'
  have hyW := hpk.snd'.snd'
  have hmsg := hms.fst'
  have hsig := hms.snd'
  have hdec := clSigDecoder.computableInPolyTime.comp hsig
  have haW := hdec.fst'
  have hbW := hdec.snd'.fst'
  have hcW := hdec.snd'.snd'
  have hg₁ := P.G₁.computableInPolyTime_encode_generator hd
  have hm := ComputableInPolyTime.bitsToNat.comp hmsg
  have hvMsg := (computableInPolyTime_isValidMsg P.G₀).comp (hd.prod hmsg)
  have hvFrame := hdec.encoding_comp.beq hsig
  have hvA := P.computableInPolyTime_isElem₀_app hd haW
  have hvB := P.computableInPolyTime_isElem₀_app hd hbW
  have hvC := P.computableInPolyTime_isElem₀_app hd hcW
  have hvNz := ComputableInPolyTime.bool_not.comp
    (haW.beq (P.G₀.computableInPolyTime_encode_zero hd))
  have hp1 := (P.computableInPolyTime_pairEncoded.comp (hd.prod (haW.prod hyW))).beq
    (P.computableInPolyTime_pairEncoded.comp (hd.prod (hbW.prod hg₁)))
  have hamb := P.G₀.computableInPolyTime_add.comp
    (hd.prod (haW.prod (P.G₀.computableInPolyTime_smul.comp (hd.prod (hm.prod hbW)))))
  have hp2 := (P.computableInPolyTime_pairEncoded.comp (hd.prod (hamb.prod hxW))).beq
    (P.computableInPolyTime_pairEncoded.comp (hd.prod (hcW.prod hg₁)))
  exact ((((((hvMsg.bool_and' hvFrame).bool_and' hvA).bool_and' hvB).bool_and' hvC).bool_and'
    hvNz).bool_and' hp1).bool_and' hp2

/-! ### Correctness, soundness, binding, and statistical unlinkability -/

/-- Word-level verification holds iff `msg` and `sig` decode canonically and satisfy algebraic
`Params.Verify`. -/
theorem clVerifyWord_iff_verify (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (pk : PublicKey (P.G₁.Carrier d)) (msg sig : List Bool) :
    clVerifyWord P (encodePK P.toPairingGroupFamily d pk) msg sig = true ↔
      ∃ m σ, decodeMsg P.G₀ d msg = some m ∧ decodeSig P d sig = some σ ∧
        (toParams P.toPairingGroupFamily d).Verify pk m σ := by
  rcases hdec : clSigDecoder.decode sig with ⟨aW, bW, cW⟩
  simp only [clVerifyWord, encodePK, hdec, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨hvMsg, hframe⟩, haE⟩, hbE⟩, hcE⟩, haNz⟩, hp1⟩, hp2⟩
    dsimp only [DecodablePairingGroupFamily.isElem₀, DecodablePrimeOrderGroupFamily.isElem,
      DecodablePairingGroupFamily.toDecodableG₀] at haE hbE hcE
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp haE
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hbE
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hcE
    have haW : aW = P.G₀.encode d a := P.encode_eq_of_decode₀_eq_some ha
    have hbW : bW = P.G₀.encode d b := P.encode_eq_of_decode₀_eq_some hb
    have hcW : cW = P.G₀.encode d c := P.encode_eq_of_decode₀_eq_some hc
    refine ⟨(ofBits msg : ZMod (P.G₀.order d)), ⟨a, b, c⟩, ?_, ?_, ?_, ?_, ?_⟩
    · simp [decodeMsg, hvMsg]
    · simp [decodeSig, hdec, hframe, ha, hb, hc]
    · intro h0; exact haNz (haW.trans (congrArg (P.G₀.encode d) h0))
    · rw [haW, hbW, P.pairEncoded_encode, P.pairEncoded_encode] at hp1
      exact P.GT.encode_injective d hp1
    · rw [haW, hbW, hcW, P.G₀.smul_encode, P.G₀.add_encode, P.pairEncoded_encode,
        P.pairEncoded_encode] at hp2
      exact P.GT.encode_injective d hp2
  · rintro ⟨m, ⟨a, b, c⟩, hm, hσ, haNz, hp1, hp2⟩
    have hvMsg : isValidMsg P.G₀ d msg = true := by
      simp only [decodeMsg] at hm; split_ifs at hm with hv; exact hv
    have hmEq : (ofBits msg : ZMod (P.G₀.order d)) = m := by
      simp only [decodeMsg, hvMsg, ↓reduceIte, Option.some.injEq] at hm; exact hm
    have hsigEq : sig = encodeSig P.toPairingGroupFamily d ⟨a, b, c⟩ :=
      encodeSig_eq_of_decodeSig_eq_some P d hσ
    have htrip : (aW, bW, cW) = (P.G₀.encode d a, P.G₀.encode d b, P.G₀.encode d c) := by
      rw [← hdec, hsigEq, encodeSig, clSigDecoder.decode_enc]
    rcases Prod.mk.inj htrip with ⟨rfl, hbc⟩
    rcases Prod.mk.inj hbc with ⟨rfl, rfl⟩
    refine ⟨⟨⟨⟨⟨⟨⟨hvMsg, hsigEq.symm⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · simp [DecodablePairingGroupFamily.isElem₀, DecodablePrimeOrderGroupFamily.isElem,
        DecodablePairingGroupFamily.toDecodableG₀, P.decode₀_encode]
    · simp [DecodablePairingGroupFamily.isElem₀, DecodablePrimeOrderGroupFamily.isElem,
        DecodablePairingGroupFamily.toDecodableG₀, P.decode₀_encode]
    · simp [DecodablePairingGroupFamily.isElem₀, DecodablePrimeOrderGroupFamily.isElem,
        DecodablePairingGroupFamily.toDecodableG₀, P.decode₀_encode]
    · intro h0; exact haNz (P.G₀.encode_injective d h0)
    · rw [P.pairEncoded_encode, P.pairEncoded_encode]; exact congrArg (P.GT.encode d) hp1
    · rw [P.G₀.smul_encode, P.G₀.add_encode, P.pairEncoded_encode, P.pairEncoded_encode, hmEq]
      exact congrArg (P.GT.encode d) hp2

/-- `clSignWord` outputs the exact encoding of algebraic `sign` with base `r • g₀`. -/
theorem eval_clSignWord_eq (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) (x y : ℕ)
    (msg : List Bool) :
    ProbComp.eval (clSignWord P n (d, x, y) msg) =
      (ProbComp.eval (sampleNonzeroExp P.G₀ n d)).map fun (r : ℕ) =>
        encodeSig P d (sign ⟨(x : ZMod (P.G₀.order d)), (y : ZMod (P.G₀.order d))⟩
          (ofBits msg : ZMod (P.G₀.order d)) ((r : ZMod (P.G₀.order d)) • P.G₀.generator d)) := by
  simp only [clSignWord, ProbComp.eval_bind, ProbComp.eval_pure, ← PMF.bind_pure_comp]
  congr 1; funext r
  have ha : P.G₀.smul (d, r, P.G₀.encode d (P.G₀.generator d)) =
      P.G₀.encode d ((r : ZMod (P.G₀.order d)) • P.G₀.generator d) := P.G₀.smul_encode _ _ _
  have hb : P.G₀.smul (d, y % P.G₀.order d,
      P.G₀.encode d ((r : ZMod (P.G₀.order d)) • P.G₀.generator d)) =
      P.G₀.encode d ((y : ZMod (P.G₀.order d)) •
        ((r : ZMod (P.G₀.order d)) • P.G₀.generator d)) := by
    rw [P.G₀.smul_encode, ZMod.natCast_mod]
  have hc : P.G₀.smul (d, (x + ofBits msg * x * y) % P.G₀.order d,
      P.G₀.encode d ((r : ZMod (P.G₀.order d)) • P.G₀.generator d)) =
      P.G₀.encode d (((x : ZMod (P.G₀.order d)) + (ofBits msg : ZMod (P.G₀.order d)) *
        (x : ZMod (P.G₀.order d)) * (y : ZMod (P.G₀.order d))) •
          ((r : ZMod (P.G₀.order d)) • P.G₀.generator d)) := by
    rw [P.G₀.smul_encode, ZMod.natCast_mod]; push_cast; rfl
  simp only [Function.comp_apply, ha, hb, hc, encodeSig, sign]

/-- Perfect completeness: every signature produced by `clSignWord` on a canonical message verifies
under the corresponding public key. -/
theorem clVerifyWord_clSignWord (P : DecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (x y : ℕ) (msg : List Bool) (hmsg : isValidMsg P.G₀ d msg = true)
    {sig : List Bool} (hsig : sig ∈ (ProbComp.eval (clSignWord P.toPairingGroupFamily n
      (d, x, y) msg)).support) :
    clVerifyWord P (encodePK P.toPairingGroupFamily d
      ((toParams P.toPairingGroupFamily d).publicKey
        ⟨(x : ZMod (P.G₀.order d)), (y : ZMod (P.G₀.order d))⟩)) msg sig = true := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  rw [eval_clSignWord_eq, PMF.mem_support_map_iff] at hsig
  rcases hsig with ⟨r, hr, rfl⟩
  rw [clVerifyWord_iff_verify]
  refine ⟨(ofBits msg : ZMod (P.G₀.order d)), _, by simp [decodeMsg, hmsg],
    decodeSig_encodeSig P d _, (toParams P.toPairingGroupFamily d).verify_sign _ _ ?_⟩
  exact smul_ne_zero (natCast_ne_zero_of_mem_sampleNonzeroExp P.G₀ n d hr)
    (P.G₀.generator_ne_zero d)

/-- `clRerandWord` on an encoded signature scales all three components by `t ← sampleNonzeroExp`. -/
theorem eval_clRerandWord_encodeSig (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (σ : Sig (P.G₀.Carrier d)) :
    ProbComp.eval (clRerandWord P n d (encodeSig P d σ)) =
      (ProbComp.eval (sampleNonzeroExp P.G₀ n d)).map fun (t : ℕ) =>
        encodeSig P d (rerand (t : ZMod (P.G₀.order d)) σ) := by
  simp only [clRerandWord, encodeSig, clSigDecoder.decode_enc, ProbComp.eval_bind,
    ProbComp.eval_pure, ← PMF.bind_pure_comp]
  congr 1; funext t
  simp only [Function.comp_apply, P.G₀.smul_encode, rerand]

/-- Perfect re-randomization invariance: every re-randomized output of an accepted signature is
still accepted by `clVerifyWord`. -/
theorem clVerifyWord_clRerandWord (P : DecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (pk : PublicKey (P.G₁.Carrier d)) (msg sig : List Bool)
    (hver : clVerifyWord P (encodePK P.toPairingGroupFamily d pk) msg sig = true)
    {sig' : List Bool}
    (hsig' : sig' ∈ (ProbComp.eval (clRerandWord P.toPairingGroupFamily n d sig)).support) :
    clVerifyWord P (encodePK P.toPairingGroupFamily d pk) msg sig' = true := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  obtain ⟨m, σ, hm, hσ, hv⟩ := (clVerifyWord_iff_verify P d pk msg sig).mp hver
  have hsigEq := encodeSig_eq_of_decodeSig_eq_some P d hσ
  rw [hsigEq, eval_clRerandWord_encodeSig, PMF.mem_support_map_iff] at hsig'
  rcases hsig' with ⟨t, ht, rfl⟩
  rw [clVerifyWord_iff_verify]
  exact ⟨m, rerand (t : ZMod (P.G₀.order d)) σ, hm, decodeSig_encodeSig P d _,
    ((toParams P.toPairingGroupFamily d).verify_rerand_iff
      (natCast_ne_zero_of_mem_sampleNonzeroExp P.G₀ n d ht) pk m σ).mpr hv⟩

/-- Message binding for word-level verification under nonzero secret exponents `x, y`. -/
theorem clVerifyWord_message_binding (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    {sk : SecretKey (P.G₀.order d)} (hx : sk.x ≠ 0) (hy : sk.y ≠ 0)
    {msg₁ msg₂ sig : List Bool}
    (h₁ : clVerifyWord P (encodePK P.toPairingGroupFamily d
      ((toParams P.toPairingGroupFamily d).publicKey sk)) msg₁ sig = true)
    (h₂ : clVerifyWord P (encodePK P.toPairingGroupFamily d
      ((toParams P.toPairingGroupFamily d).publicKey sk)) msg₂ sig = true) :
    msg₁ = msg₂ := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  obtain ⟨m₁, σ₁, hm₁, hσ₁, hv₁⟩ := (clVerifyWord_iff_verify P d _ msg₁ sig).mp h₁
  obtain ⟨m₂, σ₂, hm₂, hσ₂, hv₂⟩ := (clVerifyWord_iff_verify P d _ msg₂ sig).mp h₂
  have hσEq : σ₁ = σ₂ := Option.some.inj (hσ₁.symm.trans hσ₂)
  subst hσEq
  obtain ⟨_, hsign⟩ := ((toParams P.toPairingGroupFamily d).verify_iff_eq_sign
    (pair_nondegenerate P.toPairingGroupFamily d) sk m₁ σ₁).mp hv₁
  rw [hsign] at hv₂
  have hmEq : m₂ = m₁ := (toParams P.toPairingGroupFamily d).eq_of_verify_sign
    (pair_nondegenerate P.toPairingGroupFamily d) hx hy hv₂
  exact decodeMsg_injective P.G₀ d hm₁ (hmEq ▸ hm₂)

/-- Statistical unlinkability: re-randomizing any two accepted signatures on `msg` yields
distributions within statistical distance `2 / 2 ^ n`. -/
theorem closeTo_clRerandWord_unlinkable (P : DecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (sk : SecretKey (P.G₀.order d)) (msg sig₁ sig₂ : List Bool)
    (h₁ : clVerifyWord P (encodePK P.toPairingGroupFamily d
      ((toParams P.toPairingGroupFamily d).publicKey sk)) msg sig₁ = true)
    (h₂ : clVerifyWord P (encodePK P.toPairingGroupFamily d
      ((toParams P.toPairingGroupFamily d).publicKey sk)) msg sig₂ = true) :
    CloseTo (ProbComp.eval (clRerandWord P.toPairingGroupFamily n d sig₁))
      (ProbComp.eval (clRerandWord P.toPairingGroupFamily n d sig₂)) (2 / 2 ^ n : ℝ≥0) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  obtain ⟨m₁, σ₁, hm₁, hσ₁, hv₁⟩ := (clVerifyWord_iff_verify P d _ msg sig₁).mp h₁
  obtain ⟨m₂, σ₂, hm₂, hσ₂, hv₂⟩ := (clVerifyWord_iff_verify P d _ msg sig₂).mp h₂
  have hmEq : m₁ = m₂ := Option.some.inj (hm₁.symm.trans hm₂)
  subst hmEq
  rw [encodeSig_eq_of_decodeSig_eq_some P d hσ₁, encodeSig_eq_of_decodeSig_eq_some P d hσ₂,
    eval_clRerandWord_encodeSig, eval_clRerandWord_encodeSig]
  have hstep : ∀ σ : Sig (P.G₀.Carrier d),
      CloseTo ((ProbComp.eval (sampleNonzeroExp P.G₀ n d)).map
        fun (t : ℕ) => encodeSig P.toPairingGroupFamily d (rerand (t : ZMod (P.G₀.order d)) σ))
      (((PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).map
        fun t : (ZMod (P.G₀.order d))ˣ => rerand (t : ZMod (P.G₀.order d)) σ).map
          (encodeSig P.toPairingGroupFamily d)) (1 / 2 ^ n : ℝ≥0) := fun σ => by
    have h := (closeTo_sampleNonzeroExp_units P.G₀ n d).map
      (fun t => encodeSig P.toPairingGroupFamily d (rerand t σ))
    simpa only [PMF.map_comp, Function.comp_def] using h
  have hc₁ := hstep σ₁
  have hc₂ := hstep σ₂
  have heq : (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).map
        (fun t : (ZMod (P.G₀.order d))ˣ => rerand (t : ZMod (P.G₀.order d)) σ₁) =
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).map
        (fun t : (ZMod (P.G₀.order d))ˣ => rerand (t : ZMod (P.G₀.order d)) σ₂) :=
    (toParams P.toPairingGroupFamily d).map_rerand_eq_map_rerand
      (pair_nondegenerate P.toPairingGroupFamily d)
      (fun u => (P.G₀.smul_generator_surjective d u).imp fun _ h => h.symm) sk m₁ hv₁ hv₂
  rw [heq] at hc₁
  have htri := hc₁.trans hc₂.symm
  have hsum : ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) =
      ((2 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_add, ← add_div, one_add_one_eq_two]
  exact hsum ▸ htri

end Cslib.Crypto.CamenischLysyanskayaSig
