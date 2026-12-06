/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BonehBoyenSig
public import CslibFrontier.Crypto.Computational.BonehBoyenSig.QSDH
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible

/-!
# Weak chosen-message security of Boneh–Boyen short signatures under `q`-SDH

Word-level key generation, signing, and pairing verification for Weak Boneh–Boyen signatures over a
decodable pairing-group family `P : DecodablePairingGroupFamily`, together with the weak
chosen-message attack game (`WeakCMA`) and a uniform strict-PPT reduction to `QSDHHard`.

## Main definitions

* `Cslib.Crypto.BonehBoyenSig.PublicKey`, `SecretKey`, `weakKeyGen`, `weakSignWord`,
  `weakVerifyWord`: word-level Weak Boneh–Boyen signature scheme.
* `Cslib.Crypto.BonehBoyenSig.WeakForger`, `WeakForger.IsPPT`, `weakCmaGame`, `WeakCMA`:
  two-stage weak chosen-message security experiment and predicate.
* `Cslib.Crypto.BonehBoyenSig.qsdhAdversary`: uniform strict-PPT `q`-SDH reduction.

## Main results

* `Cslib.Crypto.BonehBoyenSig.weakVerifyWord_weakSignWord`: completeness of word-level
  verification on honestly signed messages.
* `Cslib.Crypto.BonehBoyenSig.eq_encode_inv_of_weakVerifyWord`: algebraic extraction from an
  accepted word-level signature.
* `Cslib.Crypto.BonehBoyenSig.isPPT_qsdhAdversary`: uniform strict-PPT certificate for the
  `q`-SDH reduction.
* `Cslib.Crypto.BonehBoyenSig.succProbability_weakCmaGame_le`: concrete security bound
  `WeakCMA ≤ QSDH + 3 / 2 ^ n`.
* `Cslib.Crypto.BonehBoyenSig.QSDHHard.weakCma_bounded`, `QSDHHard.weakCma`: asymptotic
  `WeakCMA` security from `QSDHHard`.
-/

public section

namespace Cslib.Crypto.BonehBoyenSig

open Probability Turing.MultiTapeTM
open scoped NNReal Cslib.Probability.PMF

/-! ### Word-level Weak Boneh–Boyen signature scheme -/

/-- Word-level public key `(d, g₀', u)` where `g₀' = α • g₀` and `u = x • g₁`. -/
structure PublicKey (P : PairingGroupFamily) where
  /-- Public pairing-group descriptor. -/
  desc : P.G₀.Desc
  /-- Encoded re-randomized base generator `α • g₀`. -/
  g₀Word : List Bool
  /-- Encoded public key component `x • g₁`. -/
  uWord : List Bool

/-- Bit-string encoding of a Weak Boneh–Boyen public key as `(desc, g₀Word, uWord)`. -/
enc_structure encPublicKey (P : PairingGroupFamily) : PublicKey P where
  desc : P.G₀.encDesc, g₀Word : encBits, uWord : encBits

/-- Word-level secret key `(d, α, x)` storing scalar exponents in `ℕ`. -/
structure SecretKey (P : PairingGroupFamily) where
  /-- Public pairing-group descriptor. -/
  desc : P.G₀.Desc
  /-- Nonzero scalar exponent `α ∈ {1, …, q - 1}`. -/
  αNat : ℕ
  /-- Signing secret exponent `x ∈ {0, …, q - 1}`. -/
  xNat : ℕ

/-- Bit-string encoding of a Weak Boneh–Boyen secret key as `(desc, αNat, xNat)`. -/
enc_structure encSecretKey (P : PairingGroupFamily) : SecretKey P where
  desc : P.G₀.encDesc, αNat : encNat, xNat : encNat

/-- Deterministic pairing-group key-pair constructor from sampled scalars `(α, x)`. -/
private def weakKeyGenPair (P : PairingGroupFamily) (d : P.G₀.Desc) (α x : ℕ) :
    PublicKey P × SecretKey P :=
  let g₀Word := P.G₀.smul (d, α, P.G₀.encode d (P.G₀.generator d))
  let uWord := P.G₁.smul (d, x, P.G₁.encode d (P.G₁.generator d))
  (⟨d, g₀Word, uWord⟩, ⟨d, α, x⟩)

/-- Sample a Weak Boneh–Boyen key pair `(pk, sk)` at security parameter `n` and group parameters
`d`: draw `α ∈ {1, …, q - 1}` and `x mod q`, setting `g₀' = α • g₀` and `u = x • g₁`. -/
noncomputable def weakKeyGen (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) :
    ProbComp (PublicKey P × SecretKey P) := do
  let α ← P.G₀.sampleNonzeroExp n d
  let x ← P.G₀.sampleExp n d
  return weakKeyGenPair P d α x

private theorem computableInPolyTime_weakKeyGenPair (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : ((ℕ × P.G₀.Desc) × ℕ) × ℕ => weakKeyGenPair P p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd encUnary P.G₀.encDesc) encNat) encNat)
      (encProd (encPublicKey P) (encSecretKey P)) := by
  let encIn := encProd (encProd (encProd encUnary P.G₀.encDesc) encNat) encNat
  have hd : ComputableInPolyTime (fun p : ((ℕ × P.G₀.Desc) × ℕ) × ℕ => p.1.1.2)
      encIn P.G₀.encDesc := by fun_prop
  have hα : ComputableInPolyTime (fun p : ((ℕ × P.G₀.Desc) × ℕ) × ℕ => p.1.2)
      encIn encNat := by fun_prop
  have hx : ComputableInPolyTime (fun p : ((ℕ × P.G₀.Desc) × ℕ) × ℕ => p.2)
      encIn encNat := by fun_prop
  have hg₀ := P.G₀.computableInPolyTime_smul_comp hd hα
    (P.G₀.computableInPolyTime_encode_generator hd)
  have hg₁ := P.G₁.toFamily.computableInPolyTime_smul_comp hd hx
    (P.G₁.toFamily.computableInPolyTime_encode_generator hd)
  exact (encPublicKey_mk_polyTime P hd hg₀ hg₁).prod (encSecretKey_mk_polyTime P hd hα hx)

theorem isPPTOn_weakKeyGen (P : PairingGroupFamily) :
    IsPPTOn (encProd encUnary P.G₀.encDesc) (encProd (encPublicKey P) (encSecretKey P))
      (fun input => weakKeyGen P input.1 input.2) := by
  let encIn := encProd encUnary P.G₀.encDesc
  have hunit := P.G₀.isPPTOn_sampleNonzeroExp
    (by fun_prop : ComputableInPolyTime (fun input : ℕ × P.G₀.Desc => input.1) encIn encUnary)
    (by fun_prop : ComputableInPolyTime (fun input : ℕ × P.G₀.Desc => input.2) encIn P.G₀.encDesc)
  have hexp : IsPPTOn (encProd encIn encNat) encNat
      (fun p => P.G₀.sampleExp p.1.1 p.1.2) :=
    P.G₀.isPPTOn_sampleExp
      (by fun_prop : ComputableInPolyTime (fun p : (ℕ × P.G₀.Desc) × ℕ => p.1.1)
        (encProd encIn encNat) encUnary)
      (by fun_prop : ComputableInPolyTime (fun p : (ℕ × P.G₀.Desc) × ℕ => p.1.2)
        (encProd encIn encNat) P.G₀.encDesc)
  unfold weakKeyGen
  exact hunit.bind_with (hexp.bind_with (computableInPolyTime_weakKeyGenPair P).isPPTOn)

/-- Deterministic word-level Weak Boneh–Boyen signing algorithm: returns `((x + m)⁻¹ * α) • g₀`
when `x + m ≢ 0 (mod q)` and `0` otherwise. -/
def weakSignWord (P : PairingGroupFamily) (sk : SecretKey P) (m : ℕ) : List Bool :=
  let q := P.G₀.order sk.desc
  let denom := (sk.xNat + m) % q
  if denom = 0 then P.G₀.encode sk.desc 0
  else
    let inv := BinaryGcd.modInv denom q
    P.G₀.smul (sk.desc, (inv * sk.αNat) % q, P.G₀.encode sk.desc (P.G₀.generator sk.desc))

theorem computableInPolyTime_weakSignWord (P : PairingGroupFamily) :
    ComputableInPolyTime (fun p : SecretKey P × ℕ => weakSignWord P p.1 p.2)
      (encProd (encSecretKey P) encNat) encBits := by
  let encIn := encProd (encSecretKey P) encNat
  have hid := ComputableInPolyTime.id' (encIn := encIn)
  have hd : ComputableInPolyTime (fun p : SecretKey P × ℕ => p.1.desc) encIn P.G₀.encDesc :=
    by fun_prop
  have hα : ComputableInPolyTime (fun p : SecretKey P × ℕ => p.1.αNat) encIn encNat :=
    by fun_prop
  have hx : ComputableInPolyTime (fun p : SecretKey P × ℕ => p.1.xNat) encIn encNat :=
    by fun_prop
  have hm := hid.snd'
  have hq := P.G₀.computableInPolyTime_order_comp hd
  have hdenom := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_add' hx hm) hq
  have hexp := ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.binary_modInv' hdenom hq) hα) hq
  have hzero := P.G₀.computableInPolyTime_encode_zero hd
  have hnonzero := P.G₀.computableInPolyTime_smul_comp hd hexp
    (P.G₀.computableInPolyTime_encode_generator hd)
  exact (ComputableInPolyTime.decide_eq' hdenom (ComputableInPolyTime.const 0)).ite_decide
    hzero hnonzero

theorem weakSignWord_eq_encode_weakSignVal (P : PairingGroupFamily) (sk : SecretKey P) (m : ℕ) :
    weakSignWord P sk m =
      P.G₀.encode sk.desc
        (weakSignVal ((sk.αNat : ZMod (P.G₀.order sk.desc)) • P.G₀.generator sk.desc)
          (sk.xNat : ZMod (P.G₀.order sk.desc)) m) := by
  have hq : (P.G₀.order sk.desc).Prime := P.G₀.prime_order sk.desc
  have hpos : 0 < P.G₀.order sk.desc := hq.pos
  unfold weakSignWord weakSignVal
  dsimp only
  split_ifs with h0
  · have hz : (sk.xNat : ZMod (P.G₀.order sk.desc)) + (m : ZMod (P.G₀.order sk.desc)) = 0 := by
      rw [← Nat.cast_add]
      exact (ZMod.natCast_eq_zero_iff (sk.xNat + m) (P.G₀.order sk.desc)).mpr
        (Nat.dvd_of_mod_eq_zero h0)
    rw [hz, inv_zero, zero_smul]
  · rw [P.G₀.smul_encode, ZMod.natCast_mod, Nat.cast_mul, smul_smul]
    have hlt : (sk.xNat + m) % P.G₀.order sk.desc < P.G₀.order sk.desc := Nat.mod_lt _ hpos
    have hpos_d : 0 < (sk.xNat + m) % P.G₀.order sk.desc := Nat.pos_of_ne_zero h0
    have hcop : Nat.Coprime ((sk.xNat + m) % P.G₀.order sk.desc) (P.G₀.order sk.desc) :=
      (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hpos_d hlt)).symm
    have hinv : (BinaryGcd.modInv ((sk.xNat + m) % P.G₀.order sk.desc) (P.G₀.order sk.desc) :
          ZMod (P.G₀.order sk.desc)) =
        ((sk.xNat : ZMod (P.G₀.order sk.desc)) + (m : ZMod (P.G₀.order sk.desc)))⁻¹ := by
      rw [BinaryGcd.modInv_eq_zmod_inv_val hpos hcop, ZMod.natCast_zmod_val, ZMod.natCast_mod,
        Nat.cast_add]
    rw [hinv]

/-- Deterministic word-level Weak Boneh–Boyen verification algorithm: checks `σWord` and
`pk.g₀Word` encode `G₀` elements and `e(σ, u + m • g₁) = e(g₀', g₁)`. -/
def weakVerifyWord (P : DecodablePairingGroupFamily)
    (pk : PublicKey P.toPairingGroupFamily) (m : ℕ) (σWord : List Bool) : Bool :=
  P.isElem₀ (pk.desc, σWord) && P.isElem₀ (pk.desc, pk.g₀Word) &&
    (P.pairEncoded (pk.desc, σWord,
      P.G₁.add (pk.desc, pk.uWord,
        P.G₁.smul (pk.desc, m, P.G₁.encode pk.desc (P.G₁.generator pk.desc)))) ==
      P.pairEncoded (pk.desc, pk.g₀Word, P.G₁.encode pk.desc (P.G₁.generator pk.desc)))

theorem computableInPolyTime_weakVerifyWord (P : DecodablePairingGroupFamily) :
    ComputableInPolyTime (fun p : (PublicKey P.toPairingGroupFamily × ℕ) × List Bool =>
      weakVerifyWord P p.1.1 p.1.2 p.2)
      (encProd (encProd (encPublicKey P.toPairingGroupFamily) encNat) encBits) encBool := by
  let encIn := encProd (encProd (encPublicKey P.toPairingGroupFamily) encNat) encBits
  have hid := ComputableInPolyTime.id' (encIn := encIn)
  have hd : ComputableInPolyTime
      (fun p : (PublicKey P.toPairingGroupFamily × ℕ) × List Bool => p.1.1.desc)
      encIn P.G₀.encDesc := by fun_prop
  have hg₀ : ComputableInPolyTime
      (fun p : (PublicKey P.toPairingGroupFamily × ℕ) × List Bool => p.1.1.g₀Word)
      encIn encBits := by fun_prop
  have hu : ComputableInPolyTime
      (fun p : (PublicKey P.toPairingGroupFamily × ℕ) × List Bool => p.1.1.uWord)
      encIn encBits := by fun_prop
  have hm := hid.fst'.snd'
  have hσ := hid.snd'
  have he1 := P.computableInPolyTime_isElem₀_app hd hσ
  have he2 := P.computableInPolyTime_isElem₀_app hd hg₀
  have hrhs_g₁ := P.G₁.toFamily.computableInPolyTime_encode_generator hd
  have hmg₁ := P.G₁.toFamily.computableInPolyTime_smul_comp hd hm hrhs_g₁
  have husum := P.G₁.toFamily.computableInPolyTime_add_comp hd hu hmg₁
  have hpairL := P.computableInPolyTime_pairEncoded.comp (hd.prod (hσ.prod husum))
  have hpairR := P.computableInPolyTime_pairEncoded.comp (hd.prod (hg₀.prod hrhs_g₁))
  unfold weakVerifyWord
  exact (he1.bool_and' he2).bool_and' (ComputableInPolyTime.beq hpairL hpairR)

theorem weakVerifyWord_weakSignWord (P : DecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    {pk : PublicKey P.toPairingGroupFamily} {sk : SecretKey P.toPairingGroupFamily}
    (hkeys : (pk, sk) ∈ (ProbComp.eval (weakKeyGen P.toPairingGroupFamily n d)).support)
    (m : ℕ) (hm : (sk.xNat + m : ZMod (P.G₀.order d)) ≠ 0) :
    weakVerifyWord P pk m (weakSignWord P.toPairingGroupFamily sk m) = true := by
  simp only [weakKeyGen, weakKeyGenPair, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkeys
  rcases hkeys with ⟨α, -, x, -, hpair⟩
  have hpk : pk = ⟨d, P.G₀.smul (d, α, P.G₀.encode d (P.G₀.generator d)),
      P.G₁.smul (d, x, P.G₁.encode d (P.G₁.generator d))⟩ := congrArg Prod.fst hpair
  have hsk : sk = ⟨d, α, x⟩ := congrArg Prod.snd hpair
  subst hpk hsk
  dsimp only [weakVerifyWord]
  rw [weakSignWord_eq_encode_weakSignVal]
  have h1 : P.isElem₀ (d, P.G₀.encode d (weakSignVal ((α : ZMod (P.G₀.order d)) •
      P.G₀.generator d) (x : ZMod (P.G₀.order d)) m)) = true :=
    P.toDecodableG₀.isElem_encode d _
  have h2 : P.isElem₀ (d, P.G₀.smul (d, α, P.G₀.encode d (P.G₀.generator d))) = true := by
    rw [P.G₀.smul_encode]
    exact P.toDecodableG₀.isElem_encode d _
  simp only [h1, h2, Bool.true_and]
  simp only [P.G₀.smul_encode, P.G₁.smul_encode, P.G₁.add_encode, P.pairEncoded_encode,
    beq_iff_eq, (P.GT.encode_injective d).eq_iff]
  have hm' : (x : ZMod (P.G₀.order d)) + (m : ZMod (P.G₀.order d)) ≠ 0 := by
    simpa [Nat.cast_add] using hm
  exact weakVerify_weakSignVal (P.pair d) ((α : ZMod (P.G₀.order d)) • P.G₀.generator d)
    (P.G₁.generator d) (x := (x : ZMod (P.G₀.order d))) (m := (m : ZMod (P.G₀.order d))) hm'

theorem eq_encode_inv_of_weakVerifyWord (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (α : (ZMod (P.G₀.order d))ˣ) (x : ZMod (P.G₀.order d)) (m : ℕ) (σWord : List Bool)
    (hver : weakVerifyWord P
      ⟨d, P.G₀.encode d ((α : ZMod (P.G₀.order d)) • P.G₀.generator d),
        P.G₁.encode d (x • P.G₁.generator d)⟩ m σWord = true) :
    x + (m : ZMod (P.G₀.order d)) ≠ 0 ∧
      σWord = P.G₀.encode d (((x + (m : ZMod (P.G₀.order d)))⁻¹ * (α : ZMod (P.G₀.order d))) •
        P.G₀.generator d) := by
  let q := P.G₀.order d
  simp only [weakVerifyWord, Bool.and_eq_true, beq_iff_eq] at hver
  rcases hver with ⟨⟨hσElem, -⟩, hpair⟩
  obtain ⟨σ, hdec⟩ := P.toDecodableG₀.exists_decode_eq_some_of_isElem (d := d) (w := σWord) hσElem
  let σ' : P.G₀.Carrier d := σ
  have hσEq : σWord = P.G₀.encode d σ' := hdec.2.symm
  rw [hσEq] at hpair
  rw [P.G₁.smul_encode, P.G₁.add_encode, P.pairEncoded_encode, P.pairEncoded_encode,
    (P.GT.encode_injective d).eq_iff] at hpair
  obtain ⟨s, hs_gen⟩ := P.G₀.smul_generator_surjective d σ'
  rw [← hs_gen] at hpair hσEq
  simp only [map_smul, LinearMap.smul_apply, ← add_smul, smul_smul, P.pair_generator] at hpair
  have hscalar : (x + (m : ZMod q)) * s = (α : ZMod q) :=
    P.GT.toFamily.smul_generator_injective d hpair
  have hne : x + (m : ZMod q) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hscalar
    exact α.ne_zero hscalar.symm
  have hs : s = (x + (m : ZMod q))⁻¹ * (α : ZMod q) := by
    have hmul := congrArg ((x + (m : ZMod q))⁻¹ * ·) hscalar
    simp only [← mul_assoc, inv_mul_cancel₀ hne, one_mul] at hmul
    exact hmul
  exact ⟨hne, by rw [hσEq, hs]⟩

/-! ### Weak chosen-message attack experiment -/

/-- A two-stage weak chosen-message forger: `commit n d` outputs a list of chosen messages
`msgs : List ℕ` and state `st`, and `forge n pk sigs st` outputs a candidate `(m*, σ*)`. -/
structure WeakForger (P : PairingGroupFamily) where
  /-- Private state passed from the commit stage to the forgery stage. -/
  State : Type
  /-- Bit-string encoding of the forger's state. -/
  encState : State ↪ List Bool
  /-- First stage: select chosen messages and state given `(n, d)`. -/
  commit : ℕ → P.G₀.Desc → ProbComp (List ℕ × State)
  /-- Second stage: output a forgery `(m*, σ*)` given `(n, pk, sigs, st)`. -/
  forge : ℕ → PublicKey P → List (List Bool) → State → ProbComp (ℕ × List Bool)

/-- Uniform strict-PPT predicate on two-stage weak chosen-message forgers. -/
@[expose] def WeakForger.IsPPT {P : PairingGroupFamily} (A : WeakForger P) : Prop :=
  IsPPTOn (encProd encUnary P.G₀.encDesc) (encProd (encList encNat) A.encState)
      (fun input => A.commit input.1 input.2) ∧
    IsPPTOn (encProd encUnary (encProd (encPublicKey P) (encProd (encList encBits) A.encState)))
      (encProd encNat encBits) (fun input => A.forge input.1 input.2.1 input.2.2.1 input.2.2.2)

/-- The Weak-CMA game (`weakCmaGame`): draw `d ← setup n`, run `A.commit n d` to obtain
`msgs`, generate `(pk, sk) ← weakKeyGen`, sign every message in `msgs`, run `A.forge`, and accept
when `m*` is fresh modulo `P.G₀.order d` and verifies under `pk`. -/
@[expose] noncomputable def weakCmaGame (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (A : WeakForger P.toPairingGroupFamily) (n : ℕ) : Game := do
  let d ← setup n
  let (msgs, st) ← ProbComp.eval (A.commit n d)
  let (pk, sk) ← ProbComp.eval (weakKeyGen P.toPairingGroupFamily n d)
  let sigs := msgs.map (weakSignWord P.toPairingGroupFamily sk)
  let (mStar, σWord) ← ProbComp.eval (A.forge n pk sigs st)
  return decide ((∀ m ∈ msgs, (m : ZMod (P.G₀.order d)) ≠ (mStar : ZMod (P.G₀.order d))) ∧
    weakVerifyWord P pk mStar σWord = true)

/-- Weak chosen-message unforgeability (`WeakCMA`): every uniform strict-PPT two-stage forger
wins `weakCmaGame` with negligible probability. -/
@[expose] def WeakCMA (P : DecodablePairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc) : Prop :=
  ∀ A : WeakForger P.toPairingGroupFamily, A.IsPPT →
    Negligible fun n => Game.succProbability (weakCmaGame P setup A n)

/-! ### The `q`-SDH reduction -/

private def qsdhFindZero (P : PairingGroupFamily) (d : P.G₀.Desc) (powers : List (List Bool))
    (msgs : List ℕ) : Option ℕ :=
  let g₀Word := powers.getD 0 []
  let u₀Word := powers.getD 1 []
  let zeroWord := P.G₀.encode d 0
  msgs.find? fun m => P.G₀.add (d, u₀Word, P.G₀.smul (d, m, g₀Word)) == zeroWord

private def qsdhSimSignatures (P : PairingGroupFamily) (cap : ℕ) (d : P.G₀.Desc)
    (powers : List (List Bool)) (f : List ℕ) (msgs : List ℕ) : List (List Bool) :=
  let q := P.G₀.order d
  msgs.map fun m => polyEvalG₀ P.G₀ cap d powers (polyDivLinear q m f).1

private def qsdhFinish (P : PairingGroupFamily) (cap : ℕ) (d : P.G₀.Desc)
    (powers : List (List Bool)) (f : List ℕ) (mStar : ℕ) (σWord : List Bool) : ℕ × List Bool :=
  let q := P.G₀.order d
  let divRes := polyDivLinear q mStar f
  let qStarVal := polyEvalG₀ P.G₀ cap d powers divRes.1
  let negQStar := P.G₀.smul (d, q - 1, qStarVal)
  let diff := P.G₀.add (d, σWord, negQStar)
  (mStar, P.G₀.smul (d, BinaryGcd.modInv divRes.2 q, diff))

/-- Direct uniform `q`-SDH reduction from a two-stage Weak-CMA forger `A`, bounded by `deg n`. -/
noncomputable def qsdhAdversary (P : PairingGroupFamily) (deg : ℕ → ℕ) (A : WeakForger P)
    (n : ℕ) (inp : QSDHInput P) : ProbComp (ℕ × List Bool) := do
  let (msgs, st) ← A.commit n inp.desc
  if deg n < msgs.length then
    return (0, [])
  else
    match qsdhFindZero P inp.desc inp.powers msgs with
    | some m => return (m + 1, inp.powers.getD 0 [])
    | none =>
      let β ← P.G₀.sampleNonzeroExp n inp.desc
      let q := P.G₀.order inp.desc
      let cap := P.G₀.elemLenBound inp.desc
      let f := polyProd q β msgs
      let g₀Word := polyEvalG₀ P.G₀ cap inp.desc inp.powers f
      let sigs := qsdhSimSignatures P cap inp.desc inp.powers f msgs
      let pkSim : PublicKey P := ⟨inp.desc, g₀Word, inp.uWord⟩
      let (mStar, σWord) ← A.forge n pkSim sigs st
      return qsdhFinish P cap inp.desc inp.powers f mStar σWord

private theorem computableInPolyTime_qsdhFindZero (P : PairingGroupFamily) :
    ComputableInPolyTime (fun p : (P.G₀.Desc × List (List Bool)) × List ℕ =>
      qsdhFindZero P p.1.1 p.1.2 p.2)
      (encProd (encProd P.G₀.encDesc (encList encBits)) (encList encNat))
      (encSilentOption encNat) := by
  let encIn := encProd (encProd P.G₀.encDesc (encList encBits)) (encList encNat)
  have hid := ComputableInPolyTime.id' (encIn := encIn)
  have hzero := P.G₀.computableInPolyTime_encode_zero hid.fst'.fst'
  have hg₀ : ComputableInPolyTime (fun x : P.G₀.Desc × List (List Bool) => x.2.getD 0 [])
      (encProd P.G₀.encDesc (encList encBits)) encBits :=
    ComputableInPolyTime.listGetDWithInput (by fun_prop) (ComputableInPolyTime.const 0) []
  have hu₀ : ComputableInPolyTime (fun x : P.G₀.Desc × List (List Bool) => x.2.getD 1 [])
      (encProd P.G₀.encDesc (encList encBits)) encBits :=
    ComputableInPolyTime.listGetDWithInput (by fun_prop) (ComputableInPolyTime.const 1) []
  have hpar : ComputableInPolyTime
      (fun x : (P.G₀.Desc × List (List Bool)) × List ℕ =>
        (x.1.1, (x.1.2.getD 0 [], (x.1.2.getD 1 [], P.G₀.encode x.1.1 0))))
      encIn (encProd P.G₀.encDesc (encProd encBits (encProd encBits encBits))) :=
    hid.fst'.fst'.prod ((hg₀.comp hid.fst').prod ((hu₀.comp hid.fst').prod hzero))
  have htest : ComputableInPolyTime
      (fun t : (P.G₀.Desc × (List Bool × (List Bool × List Bool))) × ℕ =>
        P.G₀.add (t.1.1, t.1.2.2.1, P.G₀.smul (t.1.1, t.2, t.1.2.1)) == t.1.2.2.2)
      (encProd (encProd P.G₀.encDesc (encProd encBits (encProd encBits encBits))) encNat)
      encBool := by
    let encT :=
      encProd (encProd P.G₀.encDesc (encProd encBits (encProd encBits encBits))) encNat
    have ht := ComputableInPolyTime.id' (encIn := encT)
    have had := P.G₀.computableInPolyTime_add_comp ht.fst'.fst' ht.fst'.snd'.snd'.fst'
      (P.G₀.computableInPolyTime_smul_comp ht.fst'.fst' ht.snd' ht.fst'.snd'.fst')
    exact ComputableInPolyTime.beq had ht.fst'.snd'.snd'.snd'
  exact ComputableInPolyTime.findWith htest hpar hid.snd'

private theorem computableInPolyTime_qsdhSimSignatures (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : (P.G₀.Desc × (ℕ × (List (List Bool) × List ℕ))) × List ℕ =>
        qsdhSimSignatures P p.1.2.1 p.1.1 p.1.2.2.1 p.1.2.2.2 p.2)
      (encProd
        (encProd P.G₀.encDesc (encProd encUnary (encProd (encList encBits) (encList encNat))))
        (encList encNat))
      (encList encBits) := by
  let encP :=
    encProd P.G₀.encDesc (encProd encUnary (encProd (encList encBits) (encList encNat)))
  have hmap : ComputableInPolyTime
      (fun t : (P.G₀.Desc × (ℕ × (List (List Bool) × List ℕ))) × ℕ =>
        polyEvalG₀ P.G₀ t.1.2.1 t.1.1 t.1.2.2.1
          (polyDivLinear (P.G₀.order t.1.1) t.2 t.1.2.2.2).1)
      (encProd encP encNat) encBits := by
    have ht := ComputableInPolyTime.id' (encIn := encProd encP encNat)
    have hdiv := computableInPolyTime_polyDivLinear.comp
      (((P.G₀.computableInPolyTime_order_comp ht.fst'.fst').prod ht.snd').prod
        ht.fst'.snd'.snd'.snd')
    exact (computableInPolyTime_polyEvalG₀ P.G₀).comp
      (ht.fst'.fst'.prod (ht.fst'.snd'.fst'.prod (ht.fst'.snd'.snd'.fst'.prod hdiv.fst')))
  exact ComputableInPolyTime.mapWith hmap (by fun_prop) (by fun_prop)

private theorem computableInPolyTime_qsdhFinish (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : ((P.G₀.Desc × (ℕ × (List (List Bool) × List ℕ))) × (ℕ × List Bool)) =>
        qsdhFinish P p.1.2.1 p.1.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2)
      (encProd
        (encProd P.G₀.encDesc (encProd encUnary (encProd (encList encBits) (encList encNat))))
        (encProd encNat encBits))
      (encProd encNat encBits) := by
  let encIn :=
    encProd (encProd P.G₀.encDesc (encProd encUnary (encProd (encList encBits) (encList encNat))))
      (encProd encNat encBits)
  have hid := ComputableInPolyTime.id' (encIn := encIn)
  have hd := hid.fst'.fst'
  have hcap := hid.fst'.snd'.fst'
  have hpow := hid.fst'.snd'.snd'.fst'
  have hf := hid.fst'.snd'.snd'.snd'
  have hm := hid.snd'.fst'
  have hσ := hid.snd'.snd'
  have hq := P.G₀.computableInPolyTime_order_comp hd
  have hdiv := computableInPolyTime_polyDivLinear.comp ((hq.prod hm).prod hf)
  have hqstar := (computableInPolyTime_polyEvalG₀ P.G₀).comp
    (hd.prod (hcap.prod (hpow.prod hdiv.fst')))
  have hneg := P.G₀.computableInPolyTime_smul_comp hd
    (ComputableInPolyTime.binary_sub' hq (ComputableInPolyTime.const 1)) hqstar
  have hdiff := P.G₀.computableInPolyTime_add_comp hd hσ hneg
  have hinv := ComputableInPolyTime.binary_modInv' hdiv.snd' hq
  exact hm.prod (P.G₀.computableInPolyTime_smul_comp hd hinv hdiff)

private theorem isPPTOn_qsdhNoneBranch (P : PairingGroupFamily) (A : WeakForger P)
    (hforge : IsPPTOn
      (encProd encUnary (encProd (encPublicKey P) (encProd (encList encBits) A.encState)))
      (encProd encNat encBits)
      (fun input => A.forge input.1 input.2.1 input.2.2.1 input.2.2.2)) :
    IsPPTOn (encProd (encProd encUnary (encQSDHInput P)) (encProd (encList encNat) A.encState))
      (encProd encNat encBits)
      (fun p => do
        let β ← P.G₀.sampleNonzeroExp p.1.1 p.1.2.desc
        let q := P.G₀.order p.1.2.desc
        let cap := P.G₀.elemLenBound p.1.2.desc
        let f := polyProd q β p.2.1
        let g₀Word := polyEvalG₀ P.G₀ cap p.1.2.desc p.1.2.powers f
        let sigs := qsdhSimSignatures P cap p.1.2.desc p.1.2.powers f p.2.1
        let pkSim : PublicKey P := ⟨p.1.2.desc, g₀Word, p.1.2.uWord⟩
        let (mStar, σWord) ← A.forge p.1.1 pkSim sigs p.2.2
        return qsdhFinish P cap p.1.2.desc p.1.2.powers f mStar σWord) := by
  let encCtx := encProd (encProd encUnary (encQSDHInput P)) (encProd (encList encNat) A.encState)
  have hctx := ComputableInPolyTime.id' (encIn := encCtx)
  have hβ := P.G₀.isPPTOn_sampleNonzeroExp hctx.fst'.fst'
    (encQSDHInput_desc_polyTime P hctx.fst'.snd')
  let encMid := encProd encCtx encNat
  have hm := ComputableInPolyTime.id' (encIn := encMid)
  have hd2 : ComputableInPolyTime (fun p : ((ℕ × QSDHInput P) × (List ℕ × A.State)) × ℕ =>
      p.1.1.2.desc) encMid P.G₀.encDesc := by fun_prop
  have hpow2 : ComputableInPolyTime (fun p : ((ℕ × QSDHInput P) × (List ℕ × A.State)) × ℕ =>
      p.1.1.2.powers) encMid (encList encBits) := by fun_prop
  have hcap2 : ComputableInPolyTime (fun p : ((ℕ × QSDHInput P) × (List ℕ × A.State)) × ℕ =>
      P.G₀.elemLenBound p.1.1.2.desc) encMid encUnary := by fun_prop
  have hf2 := computableInPolyTime_polyProd.comp
    (((P.G₀.computableInPolyTime_order_comp hd2).prod hm.snd').prod hm.fst'.snd'.fst')
  have hg₀2 := (computableInPolyTime_polyEvalG₀ P.G₀).comp
    (hd2.prod (hcap2.prod (hpow2.prod hf2)))
  have hsigs2 := (computableInPolyTime_qsdhSimSignatures P).comp
    ((hd2.prod (hcap2.prod (hpow2.prod hf2))).prod hm.fst'.snd'.fst')
  have hpk2 : ComputableInPolyTime
      (fun p : ((ℕ × QSDHInput P) × (List ℕ × A.State)) × ℕ =>
        (⟨p.1.1.2.desc,
          polyEvalG₀ P.G₀ (P.G₀.elemLenBound p.1.1.2.desc) p.1.1.2.desc p.1.1.2.powers
            (polyProd (P.G₀.order p.1.1.2.desc) p.2 p.1.2.1),
          p.1.1.2.uWord⟩ : PublicKey P)) encMid (encPublicKey P) := by
    have hu2 : ComputableInPolyTime (fun p : ((ℕ × QSDHInput P) × (List ℕ × A.State)) × ℕ =>
        p.1.1.2.uWord) encMid encBits := by fun_prop
    exact encPublicKey_mk_polyTime P hd2 hg₀2 hu2
  have hforgeArg : ComputableInPolyTime
      (fun p : ((ℕ × QSDHInput P) × (List ℕ × A.State)) × ℕ =>
        (p.1.1.1,
          (⟨p.1.1.2.desc,
            polyEvalG₀ P.G₀ (P.G₀.elemLenBound p.1.1.2.desc) p.1.1.2.desc p.1.1.2.powers
              (polyProd (P.G₀.order p.1.1.2.desc) p.2 p.1.2.1),
            p.1.1.2.uWord⟩ : PublicKey P),
          qsdhSimSignatures P (P.G₀.elemLenBound p.1.1.2.desc) p.1.1.2.desc p.1.1.2.powers
            (polyProd (P.G₀.order p.1.1.2.desc) p.2 p.1.2.1) p.1.2.1,
          p.1.2.2))
      encMid (encProd encUnary (encProd (encPublicKey P) (encProd (encList encBits) A.encState))) :=
    hm.fst'.fst'.fst'.prod (hpk2.prod (hsigs2.prod hm.fst'.snd'.snd'))
  have hforgeRun := IsPPTOn.preprocess hforge hforgeArg
  have hfin : ComputableInPolyTime
      (fun q : (((ℕ × QSDHInput P) × (List ℕ × A.State)) × ℕ) × (ℕ × List Bool) =>
        qsdhFinish P (P.G₀.elemLenBound q.1.1.1.2.desc) q.1.1.1.2.desc q.1.1.1.2.powers
          (polyProd (P.G₀.order q.1.1.1.2.desc) q.1.2 q.1.1.2.1) q.2.1 q.2.2)
      (encProd encMid (encProd encNat encBits)) (encProd encNat encBits) := by
    have hqid := ComputableInPolyTime.id' (encIn := encProd encMid (encProd encNat encBits))
    exact (computableInPolyTime_qsdhFinish P).comp
      (((hd2.comp hqid.fst').prod ((hcap2.comp hqid.fst').prod
        ((hpow2.comp hqid.fst').prod (hf2.comp hqid.fst')))).prod hqid.snd')
  exact hβ.bind_with (hforgeRun.bind_with hfin.isPPTOn)

private theorem isPPTOn_qsdhMatchBranch (P : PairingGroupFamily) {A : WeakForger P}
    (hA : A.IsPPT) :
    IsPPTOn (encProd (encProd encUnary (encQSDHInput P)) (encProd (encList encNat) A.encState))
      (encProd encNat encBits)
      (fun p =>
        match qsdhFindZero P p.1.2.desc p.1.2.powers p.2.1 with
        | some m => pure (m + 1, p.1.2.powers.getD 0 [])
        | none => do
            let β ← P.G₀.sampleNonzeroExp p.1.1 p.1.2.desc
            let q := P.G₀.order p.1.2.desc
            let cap := P.G₀.elemLenBound p.1.2.desc
            let f := polyProd q β p.2.1
            let g₀Word := polyEvalG₀ P.G₀ cap p.1.2.desc p.1.2.powers f
            let sigs := qsdhSimSignatures P cap p.1.2.desc p.1.2.powers f p.2.1
            let pkSim : PublicKey P := ⟨p.1.2.desc, g₀Word, p.1.2.uWord⟩
            let (mStar, σWord) ← A.forge p.1.1 pkSim sigs p.2.2
            return qsdhFinish P cap p.1.2.desc p.1.2.powers f mStar σWord) := by
  let encCtx := encProd (encProd encUnary (encQSDHInput P)) (encProd (encList encNat) A.encState)
  have hctx := ComputableInPolyTime.id' (encIn := encCtx)
  have hfind : ComputableInPolyTime
      (fun p : (ℕ × QSDHInput P) × (List ℕ × A.State) =>
        qsdhFindZero P p.1.2.desc p.1.2.powers p.2.1)
      encCtx (encSilentOption encNat) :=
    (computableInPolyTime_qsdhFindZero P).comp
      ((((encQSDHInput_desc_polyTime P hctx.fst'.snd').prod
        (encQSDHInput_powers_polyTime P hctx.fst'.snd'))).prod hctx.snd'.fst')
  have hnoneTest : ComputableInPolyTime
      (fun p : (ℕ × QSDHInput P) × (List ℕ × A.State) =>
        qsdhFindZero P p.1.2.desc p.1.2.powers p.2.1 == none) encCtx encBool :=
    ComputableInPolyTime.beq hfind (ComputableInPolyTime.const none)
  have hgetD : ComputableInPolyTime
      (fun p : (ℕ × QSDHInput P) × (List ℕ × A.State) =>
        (qsdhFindZero P p.1.2.desc p.1.2.powers p.2.1).getD 0) encCtx encNat :=
    ComputableInPolyTime.optionGetDWithInput hfind (ComputableInPolyTime.const 0)
  have hsome : ComputableInPolyTime
      (fun p : (ℕ × QSDHInput P) × (List ℕ × A.State) =>
        ((qsdhFindZero P p.1.2.desc p.1.2.powers p.2.1).getD 0 + 1,
          p.1.2.powers.getD 0 [])) encCtx (encProd encNat encBits) :=
    (ComputableInPolyTime.binary_add' hgetD (ComputableInPolyTime.const 1)).prod
      (ComputableInPolyTime.listGetDWithInput
        (encQSDHInput_powers_polyTime P hctx.fst'.snd') (ComputableInPolyTime.const 0) [])
  have hcond := IsPPTOn.cond hnoneTest (isPPTOn_qsdhNoneBranch P A hA.2) hsome.isPPTOn
  exact hcond.congr fun p => by
    cases h : qsdhFindZero P p.1.2.desc p.1.2.powers p.2.1 <;> simp

theorem isPPT_qsdhAdversary (P : PairingGroupFamily) {deg : ℕ → ℕ}
    (hdeg : ComputableInPolyTime deg encUnary encUnary) {A : WeakForger P} (hA : A.IsPPT) :
    QSDHAdversary.IsPPT (qsdhAdversary P deg A) := by
  let encIn := encProd encUnary (encQSDHInput P)
  have hcommit : IsPPTOn encIn (encProd (encList encNat) A.encState)
      (fun input => A.commit input.1 input.2.desc) :=
    IsPPTOn.preprocess hA.1
      (by fun_prop : ComputableInPolyTime (fun input : ℕ × QSDHInput P => (input.1, input.2.desc))
        encIn (encProd encUnary P.G₀.encDesc))
  let encCtx := encProd encIn (encProd (encList encNat) A.encState)
  have hctx := ComputableInPolyTime.id' (encIn := encCtx)
  have hdegC : ComputableInPolyTime (fun p : (ℕ × QSDHInput P) × (List ℕ × A.State) => deg p.1.1)
      encCtx encUnary := hdeg.comp hctx.fst'.fst'
  have hlenC : ComputableInPolyTime
      (fun p : (ℕ × QSDHInput P) × (List ℕ × A.State) => p.2.1.length) encCtx encUnary :=
    (ComputableInPolyTime.length encNat).comp hctx.snd'.fst'
  have hguard : ComputableInPolyTime
      (fun p : (ℕ × QSDHInput P) × (List ℕ × A.State) => decide (deg p.1.1 < p.2.1.length))
      encCtx encBool :=
    ComputableInPolyTime.unary_lt.comp (hdegC.prod hlenC)
  refine hcommit.bind_with ?_
  refine (IsPPTOn.cond hguard (ComputableInPolyTime.const (0, ([] : List Bool))).isPPTOn
    (isPPTOn_qsdhMatchBranch P hA)).congr fun p => ?_
  rcases p with ⟨⟨n, inp⟩, ⟨msgs, st⟩⟩
  dsimp only
  by_cases hlt : deg n < msgs.length <;> simp [hlt]

/-! ### Three-hop security proof and asymptotic theorems -/

private noncomputable def weakCmaIdealInner (P : DecodablePairingGroupFamily)
    (A : WeakForger P.toPairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (msgs : List ℕ) (st : A.State) (α : (ZMod (P.G₀.order d))ˣ)
    (x : ZMod (P.G₀.order d)) : Game :=
  let g₀' := (α : ZMod (P.G₀.order d)) • P.G₀.generator d
  let pk : PublicKey P.toPairingGroupFamily :=
    ⟨d, P.G₀.encode d g₀', P.G₁.encode d (x • P.G₁.generator d)⟩
  let sigs := List.map (fun m : ℕ =>
    P.G₀.encode d (weakSignVal g₀' x (m : ZMod (P.G₀.order d)))) msgs
  (ProbComp.eval (A.forge n pk sigs st)).bind fun (mStar, σWord) =>
    PMF.pure (decide ((∀ m ∈ msgs, (m : ZMod (P.G₀.order d)) ≠ (mStar : ZMod (P.G₀.order d))) ∧
      weakVerifyWord P pk mStar σWord = true))

private noncomputable def weakCmaIdealExperiment (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (A : WeakForger P.toPairingGroupFamily) (n : ℕ) : Game := do
  let d ← setup n
  let (msgs, st) ← ProbComp.eval (A.commit n d)
  let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ
  let x ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  weakCmaIdealInner P A n d msgs st α x

private noncomputable def qsdhIdealInner (P : PairingGroupFamily) (deg : ℕ → ℕ)
    (A : WeakForger P) (n : ℕ) (d : P.G₀.Desc) (x : ZMod (P.G₀.order d))
    (msgs : List ℕ) (st : A.State) : PMF Bool :=
  let powers := qsdhPowers P d (deg n) x
  let uWord := P.G₁.encode d (x • P.G₁.generator d)
  if deg n < msgs.length then
    PMF.pure (decide (x + (0 : ZMod (P.G₀.order d)) ≠ 0 ∧
      ([] : List Bool) = P.G₀.encode d ((x + (0 : ZMod (P.G₀.order d)))⁻¹ • P.G₀.generator d)))
  else
    match qsdhFindZero P d powers msgs with
    | some m =>
      PMF.pure (decide (x + ((m + 1 : ℕ) : ZMod (P.G₀.order d)) ≠ 0 ∧
        powers.getD 0 [] = P.G₀.encode d
          ((x + ((m + 1 : ℕ) : ZMod (P.G₀.order d)))⁻¹ • P.G₀.generator d)))
    | none => do
      let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ
      let q := P.G₀.order d
      let cap := P.G₀.elemLenBound d
      let f := polyProd q (β : ZMod q).val msgs
      let g₀Word := polyEvalG₀ P.G₀ cap d powers f
      let sigs := qsdhSimSignatures P cap d powers f msgs
      let pkSim : PublicKey P := ⟨d, g₀Word, uWord⟩
      let (mStar, σWord) ← ProbComp.eval (A.forge n pkSim sigs st)
      let res := qsdhFinish P cap d powers f mStar σWord
      return decide (x + (res.1 : ZMod q) ≠ 0 ∧
        res.2 = P.G₀.encode d ((x + (res.1 : ZMod q))⁻¹ • P.G₀.generator d))

private noncomputable def qsdhIdealExperiment (P : PairingGroupFamily) (deg : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : WeakForger P) (n : ℕ) : Game := do
  let d ← setup n
  let (msgs, st) ← ProbComp.eval (A.commit n d)
  let x ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  qsdhIdealInner P deg A n d x msgs st

private theorem advantage_weakCmaCommit_ideal_le (P : DecodablePairingGroupFamily)
    (A : WeakForger P.toPairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (msgs : List ℕ) (st : A.State) :
    Game.advantage
      ((ProbComp.eval (weakKeyGen P.toPairingGroupFamily n d)).bind fun (pk, sk) =>
        (ProbComp.eval (A.forge n pk (msgs.map (weakSignWord P.toPairingGroupFamily sk)) st)).bind
          fun (mStar, σWord) =>
            PMF.pure (decide ((∀ m ∈ msgs, (m : ZMod (P.G₀.order d)) ≠
              (mStar : ZMod (P.G₀.order d))) ∧ weakVerifyWord P pk mStar σWord = true)))
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun α =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun x =>
          weakCmaIdealInner P A n d msgs st α x) ≤ 2 / 2 ^ n := by
  let kα : (ZMod (P.G₀.order d))ˣ → Game := fun α =>
    (ProbComp.eval (P.G₀.sampleExp n d)).bind fun x =>
      weakCmaIdealInner P A n d msgs st α (x : ZMod (P.G₀.order d))
  have hrew : ((ProbComp.eval (weakKeyGen P.toPairingGroupFamily n d)).bind fun (pk, sk) =>
      (ProbComp.eval (A.forge n pk (msgs.map (weakSignWord P.toPairingGroupFamily sk)) st)).bind
        fun (mStar, σWord) =>
          PMF.pure (decide ((∀ m ∈ msgs, (m : ZMod (P.G₀.order d)) ≠
            (mStar : ZMod (P.G₀.order d))) ∧ weakVerifyWord P pk mStar σWord = true))) =
      (ProbComp.eval (P.G₀.sampleNonzeroExp n d)).bind fun α =>
        if hα0 : (α : ZMod (P.G₀.order d)) = 0 then PMF.pure false
        else kα (Units.mk0 _ hα0) := by
    simp only [weakKeyGen, weakKeyGenPair, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
      PMF.pure_bind]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun α hα => ?_
    have hαne : (α : ZMod (P.G₀.order d)) ≠ 0 :=
      P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d hα
    rw [dite_eq_right fun h => absurd h hαne]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun x _ => ?_
    dsimp only [kα, weakCmaIdealInner]
    simp only [Units.val_mk0]
    rw [P.G₀.smul_encode, P.G₁.smul_encode]
    have hsigs : msgs.map (weakSignWord P.toPairingGroupFamily ⟨d, α, x⟩) =
        List.map (fun m : ℕ => P.G₀.encode d (weakSignVal ((α : ZMod (P.G₀.order d)) •
          P.G₀.generator d) (x : ZMod (P.G₀.order d)) (m : ZMod (P.G₀.order d)))) msgs :=
      List.map_congr_left fun m _ =>
        weakSignWord_eq_encode_weakSignVal P.toPairingGroupFamily ⟨d, α, x⟩ m
    rw [hsigs]
    rfl
  rw [hrew]
  have h1 := P.G₀.advantage_bind_sampleNonzeroExp_units_le n d kα
  have h2 := Game.advantage_bind_le_nnreal (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ) _ _
    fun α => P.G₀.advantage_bind_sampleExp_le n d (weakCmaIdealInner P A n d msgs st α)
  calc _ ≤ _ := Game.advantage_triangle _ _ _
    _ ≤ (1 : ℝ≥0) / 2 ^ n + 1 / 2 ^ n := add_le_add h1 h2
    _ = 2 / 2 ^ n := by rw [← add_div, one_add_one_eq_two]

private theorem advantage_weakCmaGame_weakCmaIdealGame_le (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (A : WeakForger P.toPairingGroupFamily) (n : ℕ) :
    Game.advantage (weakCmaGame P setup A n) (weakCmaIdealExperiment P setup A n) ≤ 2 / 2 ^ n := by
  unfold weakCmaGame weakCmaIdealExperiment
  refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d => ?_
  refine Game.advantage_bind_le_nnreal (ProbComp.eval (A.commit n d)) _ _ fun ⟨msgs, st⟩ => ?_
  exact advantage_weakCmaCommit_ideal_le P A n d msgs st

private theorem qsdhFindZero_some_iff (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (x : ZMod (P.G₀.order d)) (msgs : List ℕ) (hle : msgs.length ≤ deg) :
    (∀ m, qsdhFindZero P d (qsdhPowers P d deg x) msgs = some m →
      x + (m : ZMod (P.G₀.order d)) = 0) ∧
    (qsdhFindZero P d (qsdhPowers P d deg x) msgs = none →
      ∀ m ∈ msgs, x + (m : ZMod (P.G₀.order d)) ≠ 0) := by
  by_cases hempty : msgs = []
  · subst hempty
    simp [qsdhFindZero]
  · have hpos : 1 ≤ deg := by
      have : 0 < msgs.length := List.length_pos_of_ne_nil hempty
      omega
    have hp0 := getD_qsdhPowers P d deg x (Nat.zero_le deg)
    have hp1 := getD_qsdhPowers P d deg x hpos
    have hpred : ∀ m : ℕ,
        (P.G₀.add (d, (qsdhPowers P d deg x).getD 1 [],
          P.G₀.smul (d, m, (qsdhPowers P d deg x).getD 0 [])) == P.G₀.encode d 0) =
          decide (x + (m : ZMod (P.G₀.order d)) = 0) := by
      intro m
      rw [hp0, hp1, pow_zero, pow_one, one_smul, P.G₀.smul_encode, P.G₀.add_encode]
      refine Bool.eq_iff_iff.mpr ?_
      rw [beq_iff_eq, decide_eq_true_eq, (P.G₀.encode_injective d).eq_iff, ← add_smul,
        ← zero_smul (ZMod (P.G₀.order d)) (P.G₀.generator d)]
      exact (P.G₀.smul_generator_injective d).eq_iff
    constructor
    · intro m hm
      unfold qsdhFindZero at hm
      have hmem := List.find?_some hm
      simpa only [hpred m, decide_eq_true_eq] using hmem
    · intro hnone m hm
      unfold qsdhFindZero at hnone
      have hfalse := List.find?_eq_none.mp hnone m hm
      rw [hpred m, decide_eq_true_eq] at hfalse
      exact hfalse

private theorem polyEvalG₀_polyDivLinear_powers (P : PairingGroupFamily) (d : P.G₀.Desc)
    (deg : ℕ) (x : ZMod (P.G₀.order d)) (f : List ℕ) (m : ℕ) (hf_len : f.length ≤ deg + 1) :
    polyEvalG₀ P.G₀ (P.G₀.elemLenBound d) d (qsdhPowers P d deg x)
        (polyDivLinear (P.G₀.order d) m f).1 =
      P.G₀.encode d (polyEvalZMod (P.G₀.order d) (polyDivLinear (P.G₀.order d) m f).1 x •
        P.G₀.generator d) := by
  have hpos : 0 < P.G₀.order d := (P.G₀.prime_order d).pos
  have hdiv_len : (polyDivLinear (P.G₀.order d) m f).1.length ≤ deg + 1 :=
    (polyDivLinear_quot_length_le hpos f).trans hf_len
  exact polyEvalG₀_powers P.G₀ (P.G₀.elemLenBound d) d
    (P.G₀.length_encode_le_elemLenBound d) (qsdhPowers P d deg x) x
    (P.G₀.generator d) (polyDivLinear (P.G₀.order d) m f).1
    (fun i hi => getD_qsdhPowers P d deg x (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hi hdiv_len)))

private theorem qsdhSimSignatures_eq (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (x : ZMod (P.G₀.order d)) (msgs : List ℕ) (hle : msgs.length ≤ deg)
    (hnone : ∀ m ∈ msgs, x + (m : ZMod (P.G₀.order d)) ≠ 0)
    (β α : (ZMod (P.G₀.order d))ˣ)
    (hf_eval : polyEvalZMod (P.G₀.order d)
      (polyProd (P.G₀.order d) (β : ZMod (P.G₀.order d)).val msgs) x = (α : ZMod (P.G₀.order d))) :
    let q := P.G₀.order d
    let powers := qsdhPowers P d deg x
    let f := polyProd q (β : ZMod q).val msgs
    qsdhSimSignatures P (P.G₀.elemLenBound d) d powers f msgs =
      List.map (fun m : ℕ =>
        P.G₀.encode d (weakSignVal ((α : ZMod q) • P.G₀.generator d) x (m : ZMod q))) msgs := by
  let q := P.G₀.order d
  have hpos : 0 < q := (P.G₀.prime_order d).pos
  let f := polyProd q (β : ZMod q).val msgs
  have hf_len : f.length ≤ deg + 1 := (polyProd_length_le hpos msgs).trans (Nat.succ_le_succ hle)
  refine List.map_congr_left fun m hm => ?_
  have hrem0 : (polyDivLinear q m f).2 = 0 := by
    have hev := polyEvalZMod_polyDivLinear (m := m) hpos f (-(m : ZMod q))
    have hfz : polyEvalZMod q f (-(m : ZMod q)) = 0 := by
      rw [polyEvalZMod_polyProd hpos]
      have hmem0 : (0 : ZMod q) ∈ List.map (fun m' : ℕ => -(m : ZMod q) + (m' : ZMod q)) msgs := by
        rw [List.mem_map]
        exact ⟨m, hm, neg_add_cancel _⟩
      rw [List.prod_eq_zero hmem0, mul_zero]
    rw [hfz, neg_add_cancel, zero_mul, zero_add] at hev
    have hlt := polyDivLinear_rem_lt (m := m) hpos f
    rw [← ZMod.val_natCast_of_lt hlt, ← hev, ZMod.val_zero]
  have hq_eval : polyEvalZMod q (polyDivLinear q m f).1 x =
      (x + (m : ZMod q))⁻¹ * (α : ZMod q) := by
    have hev := polyEvalZMod_polyDivLinear (m := m) hpos f x
    rw [hf_eval, hrem0, Nat.cast_zero, add_zero] at hev
    have hmul := congrArg ((x + (m : ZMod q))⁻¹ * ·) hev
    simpa only [← mul_assoc, inv_mul_cancel₀ (hnone m hm), one_mul] using hmul.symm
  rw [polyEvalG₀_polyDivLinear_powers P d deg x f m hf_len, hq_eval]
  simp only [weakSignVal, smul_smul]

private theorem qsdhFinish_win_eq (P : DecodablePairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (x : ZMod (P.G₀.order d)) (msgs : List ℕ) (hle : msgs.length ≤ deg)
    (β α : (ZMod (P.G₀.order d))ˣ)
    (hf_eval : polyEvalZMod (P.G₀.order d)
      (polyProd (P.G₀.order d) (β : ZMod (P.G₀.order d)).val msgs) x = (α : ZMod (P.G₀.order d)))
    (mStar : ℕ) (σWord : List Bool)
    (hfresh : ∀ m ∈ msgs, (m : ZMod (P.G₀.order d)) ≠ (mStar : ZMod (P.G₀.order d)))
    (hver : weakVerifyWord P
      ⟨d, P.G₀.encode d ((α : ZMod (P.G₀.order d)) • P.G₀.generator d),
        P.G₁.encode d (x • P.G₁.generator d)⟩ mStar σWord = true) :
    let q := P.G₀.order d
    let powers := qsdhPowers P.toPairingGroupFamily d deg x
    let f := polyProd q (β : ZMod q).val msgs
    let res := qsdhFinish P.toPairingGroupFamily (P.G₀.elemLenBound d) d powers f mStar σWord
    x + (res.1 : ZMod q) ≠ 0 ∧
      res.2 = P.G₀.encode d ((x + (res.1 : ZMod q))⁻¹ • P.G₀.generator d) := by
  let q := P.G₀.order d
  have hq : q.Prime := P.G₀.prime_order d
  have hpos : 0 < q := hq.pos
  let f := polyProd q (β : ZMod q).val msgs
  have hf_len : f.length ≤ deg + 1 := (polyProd_length_le hpos msgs).trans (Nat.succ_le_succ hle)
  obtain ⟨hxne, hσ⟩ := eq_encode_inv_of_weakVerifyWord P d α x mStar σWord hver
  refine ⟨hxne, ?_⟩
  dsimp only [qsdhFinish]
  have hqstar := polyEvalG₀_polyDivLinear_powers P.toPairingGroupFamily d deg x f mStar hf_len
  have hβval : (((β : ZMod q).val : ℕ) : ZMod q) ≠ 0 := by
    rw [ZMod.natCast_zmod_val]
    exact β.ne_zero
  have hrem := polyDivLinear_polyProd_rem_ne_zero hq msgs hβval hfresh
  have hrem_spec : 0 < (polyDivLinear q mStar f).2 ∧ (polyDivLinear q mStar f).2 < q ∧
      Nat.Coprime (polyDivLinear q mStar f).2 q := by
    simpa only [f, ZMod.natCast_zmod_val] using hrem
  have hinv : (BinaryGcd.modInv (polyDivLinear q mStar f).2 q : ZMod q) =
      (((polyDivLinear q mStar f).2 : ZMod q))⁻¹ := by
    rw [BinaryGcd.modInv_eq_zmod_inv_val hpos hrem_spec.2.2, ZMod.natCast_zmod_val]
  have hneg1 : ((q - 1 : ℕ) : ZMod q) = -1 := by
    rw [Nat.cast_sub hpos, ZMod.natCast_self, zero_sub, Nat.cast_one]
  have hev := polyEvalZMod_polyDivLinear (m := mStar) hpos f x
  rw [hf_eval] at hev
  have hrem0 : ((polyDivLinear q mStar f).2 : ZMod q) ≠ 0 := by
    intro hz
    have hval := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt hrem_spec.2.1, ZMod.val_zero] at hval
    exact absurd hval (Nat.ne_of_gt hrem_spec.1)
  have hcalc : ((polyDivLinear q mStar f).2 : ZMod q)⁻¹ *
      ((x + (mStar : ZMod q))⁻¹ * (α : ZMod q) +
        (-1) * polyEvalZMod q (polyDivLinear q mStar f).1 x) =
      (x + (mStar : ZMod q))⁻¹ := by
    rw [hev]
    field_simp [hxne, hrem0]
    ring
  rw [hσ, hqstar, P.G₀.smul_encode, P.G₀.add_encode, P.G₀.smul_encode, hinv, hneg1,
    smul_smul, ← add_smul, smul_smul, hcalc]

private theorem qsdhIdeal_none_case_le (P : DecodablePairingGroupFamily) (deg : ℕ → ℕ)
    (A : WeakForger P.toPairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) (x : ZMod (P.G₀.order d))
    (msgs : List ℕ) (st : A.State) (hle : msgs.length ≤ deg n)
    (hnone : ∀ m ∈ msgs, x + (m : ZMod (P.G₀.order d)) ≠ 0)
    (hfind : qsdhFindZero P.toPairingGroupFamily d (qsdhPowers P.toPairingGroupFamily d (deg n) x)
      msgs = none) :
    ((PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun α =>
        weakCmaIdealInner P A n d msgs st α x) true ≤
      qsdhIdealInner P.toPairingGroupFamily deg A n d x msgs st true := by
  let q := P.G₀.order d
  have hpos : 0 < q := (P.G₀.prime_order d).pos
  have hnotlt : ¬ deg n < msgs.length := Nat.not_lt.mpr hle
  dsimp only [qsdhIdealInner]
  simp only [hnotlt, ↓reduceIte, hfind]
  let prodVal : ZMod q := (List.map (fun m : ℕ => x + (m : ZMod q)) msgs).prod
  have hprod0 : prodVal ≠ 0 := List.prod_ne_zero fun h0 => by
    rw [List.mem_map] at h0
    rcases h0 with ⟨m, hm, hzm⟩
    exact hnone m hm hzm
  let prodUnit : (ZMod q)ˣ := Units.mk0 prodVal hprod0
  rw [← Cslib.Probability.PMF.uniformOfFintype_bind_equiv (Equiv.mulRight prodUnit)]
  refine Cslib.Probability.PMF.bind_apply_mono_on_support _ true fun β _ => ?_
  let α : (ZMod q)ˣ := β * prodUnit
  let powers := qsdhPowers P.toPairingGroupFamily d (deg n) x
  let cap := P.G₀.elemLenBound d
  let f := polyProd q (β : ZMod q).val msgs
  have hf_len : f.length ≤ deg n + 1 := (polyProd_length_le hpos msgs).trans (Nat.succ_le_succ hle)
  have hf_eval : polyEvalZMod q f x = (α : ZMod q) := by
    dsimp [f, α, prodUnit, prodVal]
    rw [polyEvalZMod_polyProd hpos, ZMod.natCast_zmod_val]
  have hg₀_eq : polyEvalG₀ P.G₀ cap d powers f =
      P.G₀.encode d ((α : ZMod q) • P.G₀.generator d) := by
    rw [polyEvalG₀_powers P.G₀ cap d (P.G₀.length_encode_le_elemLenBound d) powers x
      (P.G₀.generator d) f (fun i hi => getD_qsdhPowers _ _ _ _ (by omega)), hf_eval]
  have hsigs_eq :=
    qsdhSimSignatures_eq P.toPairingGroupFamily d (deg n) x msgs hle hnone β α hf_eval
  dsimp only [weakCmaIdealInner]
  rw [hg₀_eq, hsigs_eq]
  refine Cslib.Probability.PMF.bind_apply_mono_on_support _ true fun ⟨mStar, σWord⟩ _ => ?_
  have heqv : (Equiv.mulRight prodUnit) β = α := rfl
  let res := qsdhFinish P.toPairingGroupFamily cap d powers f mStar σWord
  by_cases hwin : (∀ m ∈ msgs, (m : ZMod q) ≠ (mStar : ZMod q)) ∧
      weakVerifyWord P ⟨d, P.G₀.encode d ((α : ZMod q) • P.G₀.generator d),
        P.G₁.encode d (x • P.G₁.generator d)⟩ mStar σWord = true
  · have hqsdh := qsdhFinish_win_eq P d (deg n) x msgs hle β α hf_eval mStar σWord hwin.1 hwin.2
    have hL : true = decide ((∀ m ∈ msgs, (m : ZMod q) ≠ (mStar : ZMod q)) ∧
        weakVerifyWord P ⟨d, P.G₀.encode d ((α : ZMod q) • P.G₀.generator d),
          P.G₁.encode d (x • P.G₁.generator d)⟩ mStar σWord = true) :=
      (decide_eq_true hwin).symm
    have hR : true = decide (x + (res.1 : ZMod q) ≠ 0 ∧
        res.2 = P.G₀.encode d ((x + (res.1 : ZMod q))⁻¹ • P.G₀.generator d)) :=
      (decide_eq_true ⟨hqsdh.1, hqsdh.2⟩).symm
    have hpure : ∀ b : Bool, (pure b : PMF Bool) = PMF.pure b := fun _ => rfl
    rw [heqv, hpure, PMF.pure_apply, PMF.pure_apply, ← hL, ← hR]
  · have hL : decide ((∀ m ∈ msgs, (m : ZMod q) ≠ (mStar : ZMod q)) ∧
        weakVerifyWord P ⟨d, P.G₀.encode d ((α : ZMod q) • P.G₀.generator d),
          P.G₁.encode d (x • P.G₁.generator d)⟩ mStar σWord = true) = false :=
      decide_eq_false hwin
    rw [heqv, PMF.pure_apply, hL]
    simp only [Bool.true_eq_false, ↓reduceIte]
    exact zero_le

private theorem succProbability_weakCmaIdealGame_le_qsdhIdealGame
    (P : DecodablePairingGroupFamily) (deg : ℕ → ℕ) (setup : ℕ → PMF P.G₀.Desc)
    (A : WeakForger P.toPairingGroupFamily) (n : ℕ)
    (hbound : ∀ d ∈ (setup n).support, ∀ res ∈ (ProbComp.eval (A.commit n d)).support,
      res.1.length ≤ deg n) :
    Game.succProbability (weakCmaIdealExperiment P setup A n) ≤
      Game.succProbability (qsdhIdealExperiment P.toPairingGroupFamily deg setup A n) := by
  unfold weakCmaIdealExperiment qsdhIdealExperiment
  refine Game.succProbability_mono (Cslib.Probability.PMF.bind_apply_mono_on_support
    (setup n) true fun d hd => ?_)
  refine Cslib.Probability.PMF.bind_apply_mono_on_support _ true fun ⟨msgs, st⟩ hcommit => ?_
  have hle : msgs.length ≤ deg n := hbound d hd (msgs, st) hcommit
  change ((PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun α =>
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun x =>
      weakCmaIdealInner P A n d msgs st α x) true ≤ _
  rw [PMF.bind_comm]
  refine Cslib.Probability.PMF.bind_apply_mono_on_support _ true fun x _ => ?_
  have hfz := qsdhFindZero_some_iff P.toPairingGroupFamily d (deg n) x msgs hle
  cases hf : qsdhFindZero P.toPairingGroupFamily d (qsdhPowers P.toPairingGroupFamily d (deg n) x)
      msgs with
  | some m =>
    have hm0 := hfz.1 m hf
    have hnotlt : ¬ deg n < msgs.length := Nat.not_lt.mpr hle
    have h1 : qsdhIdealInner P.toPairingGroupFamily deg A n d x msgs st = PMF.pure true := by
      dsimp only [qsdhIdealInner]
      simp only [hnotlt, ↓reduceIte, hf]
      have hpos : 1 ≤ deg n := by
        unfold qsdhFindZero at hf
        have := List.mem_of_find?_eq_some hf
        have hlen : 0 < msgs.length := List.length_pos_of_mem this
        omega
      have hp0 := getD_qsdhPowers P.toPairingGroupFamily d (deg n) x (Nat.zero_le _)
      have hne1 : x + ((m + 1 : ℕ) : ZMod (P.G₀.order d)) ≠ 0 := by
        rw [Nat.cast_add, Nat.cast_one, ← add_assoc, hm0, zero_add]
        have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
        exact one_ne_zero
      have hinv1 : ((x + ((m + 1 : ℕ) : ZMod (P.G₀.order d)))⁻¹ • P.G₀.generator d) =
          P.G₀.generator d := by
        rw [Nat.cast_add, Nat.cast_one, ← add_assoc, hm0, zero_add, inv_one, one_smul]
      rw [hp0, pow_zero, one_smul, hinv1]
      congr 1
      simp only [and_true, decide_eq_true hne1]
    rw [h1, PMF.pure_apply]
    simp only [↓reduceIte]
    exact PMF.coe_le_one _ _
  | none => exact qsdhIdeal_none_case_le P deg A n d x msgs st hle (hfz.2 hf) hf

private theorem advantage_qsdhIdealInner_le (P : PairingGroupFamily) (deg : ℕ → ℕ)
    (A : WeakForger P) (n : ℕ) (d : P.G₀.Desc) (msgs : List ℕ) (st : A.State)
    (x : ZMod (P.G₀.order d)) :
    Game.advantage (qsdhIdealInner P deg A n d x msgs st)
      (let inp : QSDHInput P :=
        ⟨d, qsdhPowers P d (deg n) x, P.G₁.encode d (x • P.G₁.generator d)⟩
      let rest : ProbComp (ℕ × List Bool) :=
        if deg n < msgs.length then return (0, [])
        else
          match qsdhFindZero P d inp.powers msgs with
          | some m => return (m + 1, inp.powers.getD 0 [])
          | none => do
            let β ← P.G₀.sampleNonzeroExp n d
            let q := P.G₀.order d
            let cap := P.G₀.elemLenBound d
            let f := polyProd q β msgs
            let g₀Word := polyEvalG₀ P.G₀ cap d inp.powers f
            let sigs := qsdhSimSignatures P cap d inp.powers f msgs
            let pkSim : PublicKey P := ⟨d, g₀Word, inp.uWord⟩
            let (mStar, σWord) ← A.forge n pkSim sigs st
            return qsdhFinish P cap d inp.powers f mStar σWord
      (ProbComp.eval rest).bind fun (c, σWord) =>
        PMF.pure (decide (x + (c : ZMod (P.G₀.order d)) ≠ 0 ∧
          σWord = P.G₀.encode d ((x + (c : ZMod (P.G₀.order d)))⁻¹ • P.G₀.generator d)))) ≤
      1 / 2 ^ n := by
  by_cases hlt : deg n < msgs.length
  · simp [qsdhIdealInner, hlt]
  · simp only [qsdhIdealInner, hlt, ↓reduceIte]
    cases hf : qsdhFindZero P d (qsdhPowers P d (deg n) x) msgs with
    | some m => simp
    | none =>
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
      rw [Game.advantage_comm]
      let kβ : (ZMod (P.G₀.order d))ˣ → Game := fun β =>
        let q := P.G₀.order d
        let cap := P.G₀.elemLenBound d
        let powers := qsdhPowers P d (deg n) x
        let f := polyProd q (β : ZMod q).val msgs
        let g₀Word := polyEvalG₀ P.G₀ cap d powers f
        let sigs := qsdhSimSignatures P cap d powers f msgs
        let pkSim : PublicKey P := ⟨d, g₀Word, P.G₁.encode d (x • P.G₁.generator d)⟩
        (ProbComp.eval (A.forge n pkSim sigs st)).bind fun ⟨mStar, σWord⟩ =>
          let res := qsdhFinish P cap d powers f mStar σWord
          PMF.pure (decide (x + (res.1 : ZMod q) ≠ 0 ∧
            res.2 = P.G₀.encode d ((x + (res.1 : ZMod q))⁻¹ • P.G₀.generator d)))
      refine le_of_eq_of_le ?_ (P.G₀.advantage_bind_sampleNonzeroExp_units_le n d kβ)
      refine congrArg (fun g => Game.advantage g _) ?_
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun β hβ => ?_
      have hr := P.G₀.mem_support_sampleNonzeroExp n d hβ
      have hne : (β : ZMod (P.G₀.order d)) ≠ 0 :=
        P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d hβ
      rw [dite_eq_right fun h => absurd h hne]
      simp only [kβ, Units.val_mk0, ZMod.val_natCast_of_lt hr.2]

private theorem advantage_qsdhIdealGame_qsdhGame_le (P : PairingGroupFamily) (deg : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : WeakForger P) (n : ℕ) :
    Game.advantage (qsdhIdealExperiment P deg setup A n)
      (qsdhGame P deg setup (qsdhAdversary P deg A) n) ≤ 1 / 2 ^ n := by
  unfold qsdhIdealExperiment qsdhGame qsdhAdversary
  refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d => ?_
  simp only [ProbComp.eval_bind, pmf_norm]
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (P.G₀.order d)))]
  refine Game.advantage_bind_le_nnreal (ProbComp.eval (A.commit n d)) _ _ fun ⟨msgs, st⟩ => ?_
  refine Game.advantage_bind_le_nnreal _ _ _ fun x => ?_
  dsimp only
  exact advantage_qsdhIdealInner_le P deg A n d msgs st x

/-- Concrete security reduction: any Weak-CMA forger whose first stage outputs at most `deg n`
messages wins `weakCmaGame` with probability at most the success probability of `qsdhAdversary`
plus `3 / 2 ^ n`. -/
theorem succProbability_weakCmaGame_le (P : DecodablePairingGroupFamily) (deg : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : WeakForger P.toPairingGroupFamily) (n : ℕ)
    (hbound : ∀ d ∈ (setup n).support, ∀ res ∈ (ProbComp.eval (A.commit n d)).support,
      res.1.length ≤ deg n) :
    Game.succProbability (weakCmaGame P setup A n) ≤
      Game.succProbability (qsdhGame P.toPairingGroupFamily deg setup
        (qsdhAdversary P.toPairingGroupFamily deg A) n) + 3 / 2 ^ n := by
  have h1 := Game.succProbability_le_add_of_advantage_le
    (advantage_weakCmaGame_weakCmaIdealGame_le P setup A n)
  have h2 := succProbability_weakCmaIdealGame_le_qsdhIdealGame P deg setup A n hbound
  have h3 := Game.succProbability_le_add_of_advantage_le
    (advantage_qsdhIdealGame_qsdhGame_le P.toPairingGroupFamily deg setup A n)
  calc Game.succProbability (weakCmaGame P setup A n)
      ≤ Game.succProbability (weakCmaIdealExperiment P setup A n) + 2 / 2 ^ n := h1
    _ ≤ Game.succProbability (qsdhIdealExperiment P.toPairingGroupFamily deg setup A n) +
        2 / 2 ^ n := add_le_add h2 le_rfl
    _ ≤ (Game.succProbability (qsdhGame P.toPairingGroupFamily deg setup
          (qsdhAdversary P.toPairingGroupFamily deg A) n) + 1 / 2 ^ n) + 2 / 2 ^ n :=
        add_le_add h3 le_rfl
    _ = Game.succProbability (qsdhGame P.toPairingGroupFamily deg setup
          (qsdhAdversary P.toPairingGroupFamily deg A) n) + 3 / 2 ^ n := by
        rw [add_assoc, ← add_div]
        norm_num

/-- Step toward weak chosen-message unforgeability: under `QSDHHard`, any uniform strict-PPT
weak forger whose first-stage message list has polynomially bounded length `≤ deg n` succeeds with
negligible probability. -/
theorem QSDHHard.weakCma_bounded (P : DecodablePairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    (hqsdh : QSDHHard P.toPairingGroupFamily setup) (deg : ℕ → ℕ)
    (hdeg : PolynomiallyBounded deg) (A : WeakForger P.toPairingGroupFamily) (hA : A.IsPPT)
    (hbound : ∀ n, ∀ d ∈ (setup n).support, ∀ res ∈ (ProbComp.eval (A.commit n d)).support,
      res.1.length ≤ deg n) :
    Negligible fun n => Game.succProbability (weakCmaGame P setup A n) := by
  unfold QSDHHard at hqsdh
  obtain ⟨c, k, hdeg_le⟩ := polynomiallyBounded_iff_le.mp hdeg
  let deg' : ℕ → ℕ := fun n => c * (n + 1) ^ k
  have hdeg'_poly : PolynomiallyBounded deg' := by dsimp [deg']; fun_prop
  have hdeg'_pt : ComputableInPolyTime deg' encUnary encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const c)
      ((ComputableInPolyTime.unary_pow k).comp
        (ComputableInPolyTime.unary_add' ComputableInPolyTime.id'
          (ComputableInPolyTime.const 1)))
  have hq := hqsdh deg' hdeg'_poly (qsdhAdversary P.toPairingGroupFamily deg' A)
    (isPPT_qsdhAdversary P.toPairingGroupFamily hdeg'_pt hA)
  have hbound' : ∀ n, ∀ d ∈ (setup n).support, ∀ res ∈ (ProbComp.eval (A.commit n d)).support,
      res.1.length ≤ deg' n := fun n d hd res hres => (hbound n d hd res hres).trans (hdeg_le n)
  have hpow : Negligible fun n : ℕ => ((1 / 2 : ℝ≥0) ^ n) :=
    negligible_geometric (by norm_num : (1 / 2 : ℝ≥0) < 1)
  have hloss : Negligible fun n : ℕ => (3 / 2 ^ n : ℝ≥0) := by
    simpa only [mul_one_div, one_div_pow] using hpow.const_mul 3
  negligible using fun n => succProbability_weakCmaGame_le P deg' setup A n (hbound' n)

/-- Step toward full Boneh–Boyen signatures (`#5739`): under `QSDHHard` for any polynomially sized
parameter setup, the word-level Weak Boneh–Boyen signature scheme satisfies `WeakCMA`. -/
theorem QSDHHard.weakCma (P : DecodablePairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    (hqsdh : QSDHHard P.toPairingGroupFamily setup)
    (hsetup : ∃ c k : ℕ, ∀ n, ∀ d ∈ (setup n).support, (P.G₀.encDesc d).length ≤ c * (n + 1) ^ k) :
    WeakCMA P setup := by
  intro A hA
  obtain ⟨c_s, k_s, hs⟩ := hsetup
  obtain ⟨c_a, k_a, ha⟩ := hA.1.length_le
  let deg : ℕ → ℕ := fun n => c_a * (2 * n + 1 + c_s * (n + 1) ^ k_s + 1) ^ k_a
  have hdeg_poly : PolynomiallyBounded deg := by dsimp [deg]; fun_prop
  refine QSDHHard.weakCma_bounded P setup hqsdh deg hdeg_poly A hA fun n d hd res hres => ?_
  have hlen1 := length_le_length_encList encNat res.1
  have hlen2 := length_le_encProd_left (encList encNat) A.encState res
  have hlen3 := ha (n, d) res hres
  have hsd := hs n d hd
  have hpow_le : ((encProd encUnary P.G₀.encDesc (n, d)).length + 1) ^ k_a ≤
      (2 * n + 1 + c_s * (n + 1) ^ k_s + 1) ^ k_a := by
    apply Nat.pow_le_pow_left
    simp only [length_encProd, encUnary_apply, List.length_replicate]
    omega
  exact hlen1.trans (hlen2.trans (hlen3.trans (Nat.mul_le_mul_left c_a hpow_le)))

end Cslib.Crypto.BonehBoyenSig
