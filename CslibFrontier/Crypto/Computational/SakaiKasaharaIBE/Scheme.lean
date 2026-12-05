/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SakaiKasaharaIBE
public import CslibFrontier.Crypto.Computational.SakaiKasaharaIBE.BDHI
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.PolyTime.Init

/-!
# Word-level Sakai–Kasahara identity-based encryption algorithms and completeness

Word-level public keys, master secret keys, ciphertexts, uniform strict-PPT key generation,
identity secret-key extraction, encryption, and decryption for Sakai–Kasahara IBE over an
asymmetric `PairingGroupFamily`, plus decryption completeness linked to
`Cslib.Crypto.SakaiKasaharaIBE.Params.decrypt_encrypt`.

## Main definitions

* `Cslib.Crypto.SakaiKasaharaIBE.PublicKey`, `SecretKey`, `CiphertextWord`: word-level keys
  and ciphertexts with injective bit-string encodings.
* `Cslib.Crypto.SakaiKasaharaIBE.skKeyGen`, `skExtract`, `skEncryptWord`, `skEncrypt`,
  `skDecrypt`: word-level Sakai–Kasahara IBE algorithms.
* `Cslib.Crypto.SakaiKasaharaIBE.subGT`: polynomial-time subtraction in `P.GT`.

## Main results

* `Cslib.Crypto.SakaiKasaharaIBE.isPPTOn_skKeyGen`, `computableInPolyTime_skExtract`,
  `computableInPolyTime_skEncryptWord`, `isPPTOn_skEncrypt`, `computableInPolyTime_skDecrypt`:
  uniform polynomial-time and strict-PPT certificates.
* `Cslib.Crypto.SakaiKasaharaIBE.skDecrypt_skEncryptWord`, `skDecrypt_skEncrypt`: word-level
  decryption completeness whenever `(s + idTag : ZMod q) ≠ 0`.
-/

public section

namespace Cslib.Crypto.SakaiKasaharaIBE

open Probability Turing.MultiTapeTM
open scoped NNReal Cslib.Probability.PMF

/-! ### Unit exponent sampling -/

/-- Sample an approximately uniform unit modulo `F.order d` in `{1, …, F.order d - 1}` via
`ProbComp.sampleModNat`, within statistical distance `1 / 2 ^ n` of uniform on `(ZMod q)ˣ`. -/
@[expose] noncomputable def sampleUnitExp (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    ProbComp ℕ :=
  (fun r => r % (F.order d - 1) + 1) <$>
    ProbComp.sampleModNat (n + (encNat (F.order d - 1)).length) (F.order d - 1)

theorem isPPTOn_sampleUnitExp (F : PrimeOrderGroupFamily) {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {d : γ → F.Desc}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc) :
    IsPPTOn encIn encNat (fun a => sampleUnitExp F (n a) (d a)) := by
  have hord := F.computableInPolyTime_order.comp hd
  have hm := ComputableInPolyTime.binary_sub' hord (ComputableInPolyTime.const 1)
  have hsample := isPPTOn_sampleModNat
    (hn.unary_add' ((ComputableInPolyTime.encoding_length encNat).comp hm)) hm
  have hpost : ComputableInPolyTime (fun p : γ × ℕ => p.2 % (F.order (d p.1) - 1) + 1)
      (encProd encIn encNat) encNat := by
    have hm' := hm.comp (ComputableInPolyTime.fst encIn encNat)
    have hmod := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.snd encIn encNat) hm'
    exact ComputableInPolyTime.binary_add' hmod (ComputableInPolyTime.const 1)
  exact IsPPTOn.map_with hsample hpost

/-- Map `z : ZMod (q - 1)` to `(z.val + 1 : ZMod q)ˣ` for prime `q`. -/
@[expose] noncomputable def zmodSubOneToUnit (q : ℕ) [Fact q.Prime] :
    ZMod (q - 1) → (ZMod q)ˣ := fun z =>
  let h1 : 1 < q := (Fact.out : q.Prime).one_lt
  have : NeZero (q - 1) := ⟨Nat.sub_ne_zero_of_lt h1⟩
  have hne : ((z.val + 1 : ℕ) : ZMod q) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff (z.val + 1) q).mp h0
    have hlt : z.val + 1 < q := by have := z.val_lt; omega
    exact absurd (Nat.le_of_dvd (Nat.succ_pos _) hdvd) (not_le_of_gt hlt)
  Units.mk0 ((z.val + 1 : ℕ) : ZMod q) hne

/-- Bijection `ZMod (q - 1) ≃ (ZMod q)ˣ` given by `z ↦ z.val + 1` for prime `q`. -/
@[expose] noncomputable def zmodSubOneEquivUnit (q : ℕ) [Fact q.Prime] :
    ZMod (q - 1) ≃ (ZMod q)ˣ := by
  have h1 : 1 < q := (Fact.out : q.Prime).one_lt
  have : NeZero (q - 1) := ⟨Nat.sub_ne_zero_of_lt h1⟩
  refine Equiv.ofBijective (zmodSubOneToUnit q) ?_
  have hinj : Function.Injective (zmodSubOneToUnit q) := by
    intro a b hab
    have hval : (((a.val + 1 : ℕ) : ZMod q)) = (((b.val + 1 : ℕ) : ZMod q)) :=
      congrArg (fun u : (ZMod q)ˣ => (u : ZMod q)) hab
    have ha : a.val + 1 < q := by have := a.val_lt; omega
    have hb : b.val + 1 < q := by have := b.val_lt; omega
    have hnat : a.val + 1 = b.val + 1 := by
      have h1 := congrArg ZMod.val hval
      rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at h1
    exact ZMod.val_injective (q - 1) (by omega)
  have hcard : Fintype.card (ZMod (q - 1)) = Fintype.card (ZMod q)ˣ := by
    rw [ZMod.card (q - 1), Fintype.card_units, ZMod.card q]
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩

private theorem zmodSubOneEquivUnit_coe (q : ℕ) [Fact q.Prime] (r : ℕ) :
    ((zmodSubOneEquivUnit q (r : ZMod (q - 1)) : (ZMod q)ˣ) : ZMod q) =
      ((r % (q - 1) + 1 : ℕ) : ZMod q) := by
  have h1 : 1 < q := (Fact.out : q.Prime).one_lt
  have : NeZero (q - 1) := ⟨Nat.sub_ne_zero_of_lt h1⟩
  dsimp only [zmodSubOneEquivUnit, zmodSubOneToUnit, Equiv.ofBijective, Equiv.coe_fn_mk,
    Units.val_mk0]
  rw [ZMod.val_natCast]

theorem advantage_bind_sampleUnitExp_le (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (k : (ZMod (F.order d))ˣ → Game) :
    Game.advantage
      ((ProbComp.eval (sampleUnitExp F n d)).bind fun α =>
        k (zmodSubOneEquivUnit (F.order d) ((α : ZMod (F.order d - 1)) - 1)))
      ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind k) ≤ 1 / 2 ^ n := by
  have h1 : 1 < F.order d := (F.prime_order d).one_lt
  have hpos : 0 < F.order d - 1 := Nat.sub_pos_of_lt h1
  have : NeZero (F.order d - 1) := ⟨Nat.ne_of_gt hpos⟩
  let f : ℕ → (ZMod (F.order d))ˣ := fun r =>
    zmodSubOneEquivUnit (F.order d) (r : ZMod (F.order d - 1))
  have hmap : (ProbComp.eval (sampleUnitExp F n d)).bind (fun α =>
      k (zmodSubOneEquivUnit (F.order d) ((α : ZMod (F.order d - 1)) - 1))) =
      ((ProbComp.eval (ProbComp.sampleModNat
        (n + (encNat (F.order d - 1)).length) (F.order d - 1))).map f).bind k := by
    simp only [sampleUnitExp, ProbComp.eval_map, PMF.bind_map]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun r _ => ?_
    dsimp only [Function.comp_def, f]
    congr 2
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, ZMod.natCast_mod]
  have hunif : PMF.uniformOfFintype (ZMod (F.order d))ˣ =
      (PMF.uniformOfFintype (ZMod (F.order d - 1))).map (zmodSubOneEquivUnit (F.order d)) :=
    (PMF.uniformOfFintype_map_equiv (zmodSubOneEquivUnit (F.order d))).symm
  have hm_le : ((F.order d - 1 : ℕ) : ℝ) ≤ 2 ^ (encNat (F.order d - 1)).length := by
    exact_mod_cast (by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact (Nat.lt_size_self (F.order d - 1)).le)
  rw [hmap, ← NNReal.coe_le_coe, Game.advantage_eq_nndist, coe_nndist, hunif]
  refine (PMF.dist_bind_le _ _ k).trans ?_
  have hdist : dist ((ProbComp.eval (ProbComp.sampleModNat
      (n + (encNat (F.order d - 1)).length) (F.order d - 1))).map f)
      ((PMF.uniformOfFintype (ZMod (F.order d - 1))).map (zmodSubOneEquivUnit (F.order d))) ≤
      ((F.order d - 1 : ℕ) : ℝ) / 2 ^ (n + (encNat (F.order d - 1)).length) := by
    have hcomp : ((ProbComp.eval (ProbComp.sampleModNat
        (n + (encNat (F.order d - 1)).length) (F.order d - 1))).map f) =
        ((ProbComp.eval (ProbComp.sampleModNat
          (n + (encNat (F.order d - 1)).length) (F.order d - 1))).map
            (Nat.cast : ℕ → ZMod (F.order d - 1))).map (zmodSubOneEquivUnit (F.order d)) := by
      rw [PMF.map_comp]; rfl
    rw [hcomp]
    refine (PMF.dist_map_le _ _ _).trans ?_
    exact_mod_cast ProbComp.dist_map_natCast_eval_sampleModNat_le
      (n + (encNat (F.order d - 1)).length) (F.order d - 1)
  refine hdist.trans ?_
  rw [Nat.add_comm n, pow_add, ← div_div, NNReal.coe_div, NNReal.coe_one, NNReal.coe_pow,
    NNReal.coe_ofNat]
  exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).mpr hm_le) (by positivity)

theorem sampleUnitExp_mem_range {F : PrimeOrderGroupFamily} {n : ℕ} {d : F.Desc} {α : ℕ}
    (hα : α ∈ (ProbComp.eval (sampleUnitExp F n d)).support) :
    1 ≤ α ∧ α < F.order d := by
  have h1 : 1 < F.order d := (F.prime_order d).one_lt
  have hpos : 0 < F.order d - 1 := Nat.sub_pos_of_lt h1
  simp only [sampleUnitExp, ProbComp.eval_map, PMF.mem_support_map_iff] at hα
  rcases hα with ⟨r, _, rfl⟩
  have hlt := Nat.mod_lt r hpos
  omega

theorem zmodSubOneEquivUnit_sub_one {q α : ℕ} [Fact q.Prime] (h1 : 1 ≤ α) (h2 : α < q) :
    ((zmodSubOneEquivUnit q ((α : ZMod (q - 1)) - 1) : (ZMod q)ˣ) : ZMod q) = (α : ZMod q) := by
  have hq1 : 1 < q := (Fact.out : q.Prime).one_lt
  have : NeZero (q - 1) := ⟨Nat.sub_ne_zero_of_lt hq1⟩
  have heq : ((α - 1 : ℕ) : ZMod (q - 1)) = (α : ZMod (q - 1)) - 1 := by
    rw [Nat.cast_sub h1, Nat.cast_one]
  rw [← heq, zmodSubOneEquivUnit_coe, Nat.mod_eq_of_lt (by omega), Nat.sub_add_cancel h1]

/-! ### Word-level Sakai–Kasahara keys, ciphertexts, and encodings -/

/-- Word-level master public key `(d, g₁', s • g₂)`. -/
structure PublicKey (P : PairingGroupFamily) where
  /-- Public pairing-group descriptor. -/
  desc : P.G₀.Desc
  /-- Encoded re-randomized generator `β • g₀` in `G₀`. -/
  g₁Word : List Bool
  /-- Encoded master public key `s • g₁` in `G₁`. -/
  pkWord : List Bool

/-- Bit-string encoding of a Sakai–Kasahara public key. -/
@[expose] def encPublicKey (P : PairingGroupFamily) : PublicKey P ↪ List Bool where
  toFun pk := encProd P.G₀.encDesc (encProd encBits encBits) (pk.desc, (pk.g₁Word, pk.pkWord))
  inj' a b h := by
    have hp := (encProd P.G₀.encDesc (encProd encBits encBits)).injective h
    rcases a with ⟨d₁, g₁, p₁⟩
    rcases b with ⟨d₂, g₂, p₂⟩
    simp only [Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl, rfl⟩
    rfl

theorem computableInPolyTime_publicKey_mk {P : PairingGroupFamily} {α : Type}
    {enc : α ↪ List Bool} {d : α → P.G₀.Desc} {g₁ pk : α → List Bool}
    (hd : ComputableInPolyTime d enc P.G₀.encDesc)
    (hg₁ : ComputableInPolyTime g₁ enc encBits)
    (hpk : ComputableInPolyTime pk enc encBits) :
    ComputableInPolyTime (fun a => (⟨d a, g₁ a, pk a⟩ : PublicKey P)) enc (encPublicKey P) :=
  (hd.prod (hg₁.prod hpk)).of_enc_eq fun _ => rfl

/-- Word-level master secret key `(d, βNat, sNat)` representing `g₁' = βNat • g₀` and `sNat`. -/
structure SecretKey (P : PairingGroupFamily) where
  /-- Public pairing-group descriptor. -/
  desc : P.G₀.Desc
  /-- Base generator multiplier `βNat ∈ {1, …, q - 1}`. -/
  βNat : ℕ
  /-- Master secret scalar `sNat < q`. -/
  sNat : ℕ

/-- Bit-string encoding of a Sakai–Kasahara master secret key. -/
@[expose] def encSecretKey (P : PairingGroupFamily) : SecretKey P ↪ List Bool where
  toFun sk := encProd P.G₀.encDesc (encProd encNat encNat) (sk.desc, (sk.βNat, sk.sNat))
  inj' a b h := by
    have hp := (encProd P.G₀.encDesc (encProd encNat encNat)).injective h
    rcases a with ⟨d₁, b₁, s₁⟩
    rcases b with ⟨d₂, b₂, s₂⟩
    simp only [Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl, rfl⟩
    rfl

/-- Word-level Sakai–Kasahara ciphertext `(uWord, vWord)` in `G₁ × GT`. -/
@[ext] structure CiphertextWord where
  /-- Encoded ephemeral header `r • (pk + id • g₁)` in `G₁`. -/
  uWord : List Bool
  /-- Encoded masked payload `m + r • pair g₁' g₁` in `GT`. -/
  vWord : List Bool

instance instDecidableEqCiphertextWord : DecidableEq CiphertextWord :=
  fun a b => decidable_of_iff (a.uWord = b.uWord ∧ a.vWord = b.vWord) CiphertextWord.ext_iff.symm

/-- Bit-string encoding of a `CiphertextWord`. -/
@[expose] def encCiphertextWord : CiphertextWord ↪ List Bool where
  toFun ct := encProd encBits encBits (ct.uWord, ct.vWord)
  inj' a b h := by
    have hp := (encProd encBits encBits).injective h
    rcases a with ⟨u₁, v₁⟩
    rcases b with ⟨u₂, v₂⟩
    simp only [Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩
    rfl

@[fun_prop] theorem computableInPolyTime_ciphertextWord_mk {α : Type} {enc : α ↪ List Bool}
    {u v : α → List Bool} (hu : ComputableInPolyTime u enc encBits)
    (hv : ComputableInPolyTime v enc encBits) :
    ComputableInPolyTime (fun a => (⟨u a, v a⟩ : CiphertextWord)) enc encCiphertextWord :=
  (hu.prod hv).of_enc_eq fun _ => rfl

/-- Algebraic `SakaiKasaharaIBE.Params` attached to descriptor `d` and generator scalar `β`. -/
@[expose] noncomputable def toParams (P : PairingGroupFamily) (d : P.G₀.Desc)
    (β : ZMod (P.G₀.order d)) :
    Params (P.G₀.order d) (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) where
  g₁ := β • P.G₀.generator d
  g₂ := P.G₁.generator d
  pair := P.pair d

/-! ### Word-level key generation, extraction, encryption, and decryption -/

/-- Deterministic key-pair constructor from sampled scalars `(β, s)`. -/
@[expose] def skKeyGenPair (P : PairingGroupFamily) (d : P.G₀.Desc) (β s : ℕ) :
    PublicKey P × SecretKey P :=
  (⟨d, P.G₀.smul (d, β, P.G₀.encode d (P.G₀.generator d)),
      P.G₁.smul (d, s, P.G₁.toFamily.encode d (P.G₁.generator d))⟩,
    ⟨d, β, s⟩)

/-- Sample a Sakai–Kasahara master key pair `(pk, sk)` at `(n, d)`. -/
@[expose] noncomputable def skKeyGen (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) :
    ProbComp (PublicKey P × SecretKey P) := do
  let β ← sampleUnitExp P.G₀ n d
  let s ← P.G₀.sampleExp n d
  return skKeyGenPair P d β s

theorem isPPTOn_skKeyGen (P : PairingGroupFamily) :
    IsPPTOn (encProd encUnary P.G₀.encDesc) (encProd (encPublicKey P) (encSecretKey P))
      (fun input => skKeyGen P input.1 input.2) := by
  have hunit := isPPTOn_sampleUnitExp P.G₀
    (ComputableInPolyTime.fst encUnary P.G₀.encDesc)
    (ComputableInPolyTime.snd encUnary P.G₀.encDesc)
  have hexp : IsPPTOn (encProd (encProd encUnary P.G₀.encDesc) encNat) encNat
      (fun p => P.G₀.sampleExp p.1.1 p.1.2) :=
    P.G₀.isPPTOn_sampleExp
      ((ComputableInPolyTime.fst encUnary P.G₀.encDesc).comp (ComputableInPolyTime.fst _ _))
      ((ComputableInPolyTime.snd encUnary P.G₀.encDesc).comp (ComputableInPolyTime.fst _ _))
  let encIn := encProd (encProd (encProd encUnary P.G₀.encDesc) encNat) encNat
  have hid := ComputableInPolyTime.id' (encIn := encIn)
  have hd := hid.fst'.fst'.snd'
  have hβ := hid.fst'.snd'
  have hs := hid.snd'
  have hg₁ := P.G₀.computableInPolyTime_smul_comp hd hβ
    (P.G₀.computableInPolyTime_encode_generator hd)
  have hpkW := P.G₁.toFamily.computableInPolyTime_smul_comp hd hs
    (P.G₁.computableInPolyTime_encode_generator hd)
  have hpk : ComputableInPolyTime
      (fun p : ((ℕ × P.G₀.Desc) × ℕ) × ℕ => (skKeyGenPair P p.1.1.2 p.1.2 p.2).1)
      encIn (encPublicKey P) :=
    computableInPolyTime_publicKey_mk hd hg₁ hpkW
  have hsk : ComputableInPolyTime
      (fun p : ((ℕ × P.G₀.Desc) × ℕ) × ℕ => (skKeyGenPair P p.1.1.2 p.1.2 p.2).2)
      encIn (encSecretKey P) :=
    (hd.prod (hβ.prod hs)).of_enc_eq fun _ => rfl
  unfold skKeyGen
  exact IsPPTOn.bind_with hunit (IsPPTOn.bind_with hexp (hpk.prod hsk).isPPTOn)

/-- Deterministic word-level identity key extraction: `((s + idTag)⁻¹ * β) • g₀` when
`s + idTag ≢ 0 (mod q)` and `0` otherwise. -/
@[expose] def skExtract (P : PairingGroupFamily) (sk : SecretKey P) (idTag : ℕ) : List Bool :=
  let q := P.G₀.order sk.desc
  let denom := (sk.sNat + idTag) % q
  if denom = 0 then P.G₀.encode sk.desc 0
  else
    let inv := BinaryGcd.modInv denom q
    P.G₀.smul (sk.desc, (inv * sk.βNat) % q, P.G₀.encode sk.desc (P.G₀.generator sk.desc))

@[fun_prop] theorem computableInPolyTime_skExtract (P : PairingGroupFamily) :
    ComputableInPolyTime (fun p : SecretKey P × ℕ => skExtract P p.1 p.2)
      (encProd (encSecretKey P) encNat) encBits := by
  let encIn := encProd (encSecretKey P) encNat
  have hid := ComputableInPolyTime.id' (encIn := encIn)
  have hraw : ComputableInPolyTime (fun p : SecretKey P × ℕ => (p.1.desc, (p.1.βNat, p.1.sNat)))
      encIn (encProd P.G₀.encDesc (encProd encNat encNat)) :=
    (ComputableInPolyTime.of_eq (f := fun sk : SecretKey P => (sk.desc, (sk.βNat, sk.sNat)))
      (encIn := encSecretKey P) (encOut := encProd P.G₀.encDesc (encProd encNat encNat))
      fun _ => rfl).comp hid.fst'
  have hd := hraw.fst'
  have hβ := hraw.snd'.fst'
  have hs := hraw.snd'.snd'
  have hm := hid.snd'
  have hq := P.G₀.computableInPolyTime_order_comp hd
  have hdenom := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_add' hs hm) hq
  have hexp := ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.binary_modInv' hdenom hq) hβ) hq
  have hzero : ComputableInPolyTime (fun p : SecretKey P × ℕ => P.G₀.encode p.1.desc 0)
      encIn encBits := by
    have heq : (fun p : SecretKey P × ℕ => P.G₀.encode p.1.desc 0) =
        fun p => P.G₀.smul (p.1.desc, P.G₀.order p.1.desc,
          P.G₀.encode p.1.desc (P.G₀.generator p.1.desc)) := by
      funext p; rw [P.G₀.smul_encode, ZMod.natCast_self, zero_smul]
    rw [heq]
    exact P.G₀.computableInPolyTime_smul_comp hd hq (P.G₀.computableInPolyTime_encode_generator hd)
  have hnonzero := P.G₀.computableInPolyTime_smul_comp hd hexp
    (P.G₀.computableInPolyTime_encode_generator hd)
  exact (ComputableInPolyTime.decide_eq' hdenom (ComputableInPolyTime.const 0)).ite_decide
    hzero hnonzero

theorem skExtract_eq_encode (P : PairingGroupFamily) (sk : SecretKey P) (idTag : ℕ)
    (hne : ((sk.sNat + idTag : ℕ) : ZMod (P.G₀.order sk.desc)) ≠ 0) :
    skExtract P sk idTag = P.G₀.encode sk.desc
      ((toParams P sk.desc (sk.βNat : ZMod (P.G₀.order sk.desc))).extractKey
        (sk.sNat : ZMod (P.G₀.order sk.desc)) (idTag : ZMod (P.G₀.order sk.desc))) := by
  have hprime := P.G₀.prime_order sk.desc
  have hpos : 0 < P.G₀.order sk.desc := hprime.pos
  have hd0 : (sk.sNat + idTag) % P.G₀.order sk.desc ≠ 0 := by
    intro h0
    apply hne
    exact (ZMod.natCast_eq_zero_iff (sk.sNat + idTag) (P.G₀.order sk.desc)).mpr
      (Nat.dvd_of_mod_eq_zero h0)
  have hcop : Nat.Coprime ((sk.sNat + idTag) % P.G₀.order sk.desc) (P.G₀.order sk.desc) :=
    (hprime.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hd0) (Nat.mod_lt _ hpos))).symm
  have hinv := BinaryGcd.modInv_eq_zmod_inv_val
    (a := (sk.sNat + idTag) % P.G₀.order sk.desc) hpos hcop
  unfold skExtract Params.extractKey toParams
  simp only [hd0, ↓reduceIte, P.G₀.smul_encode, ZMod.natCast_mod, Nat.cast_mul]
  congr 1
  rw [hinv, ZMod.natCast_zmod_val, ZMod.natCast_mod, Nat.cast_add, smul_smul]

/-- Subtraction in `P.GT` via `a + (q - 1) • b`. -/
@[expose] def subGT (P : PairingGroupFamily) (d : P.G₀.Desc) (a b : List Bool) : List Bool :=
  P.GT.add (d, a, P.GT.smul (d, P.G₀.order d - 1, b))

theorem subGT_encode (P : PairingGroupFamily) (d : P.G₀.Desc) (x y : P.GT.Carrier d) :
    subGT P d (P.GT.encode d x) (P.GT.encode d y) = P.GT.encode d (x - y) := by
  have hpos : 0 < P.G₀.order d := (P.G₀.prime_order d).pos
  unfold subGT
  rw [P.GT.smul_encode, P.GT.add_encode]
  congr 1
  rw [Nat.cast_sub hpos, Nat.cast_one, ZMod.natCast_self, zero_sub, neg_smul, one_smul,
    sub_eq_add_neg]

@[fun_prop] theorem computableInPolyTime_subGT (P : PairingGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {d : α → P.G₀.Desc} {a b : α → List Bool}
    (hd : ComputableInPolyTime d enc P.G₀.encDesc)
    (ha : ComputableInPolyTime a enc encBits)
    (hb : ComputableInPolyTime b enc encBits) :
    ComputableInPolyTime (fun x => subGT P (d x) (a x) (b x)) enc encBits := by
  unfold subGT
  have hqSub := ComputableInPolyTime.binary_sub'
    (P.G₀.computableInPolyTime_order_comp hd) (ComputableInPolyTime.const 1)
  exact P.GT.toFamily.computableInPolyTime_add_comp hd ha
    (P.GT.toFamily.computableInPolyTime_smul_comp hd hqSub hb)

/-- Deterministic word-level encryption of an encoded target-group element `mWord` to `idTag`
using randomness `rNat`. -/
@[expose] def skEncryptWord (P : PairingGroupFamily) (pk : PublicKey P) (idTag rNat : ℕ)
    (mWord : List Bool) : CiphertextWord :=
  let d := pk.desc
  let g₂Word := P.G₁.toFamily.encode d (P.G₁.generator d)
  let base := P.G₁.add (d, pk.pkWord, P.G₁.smul (d, idTag, g₂Word))
  let uWord := P.G₁.smul (d, rNat, base)
  let mask := P.GT.smul (d, rNat, P.pairEncoded (d, pk.g₁Word, g₂Word))
  ⟨uWord, P.GT.add (d, mWord, mask)⟩

@[fun_prop] theorem computableInPolyTime_skEncryptWord (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : PublicKey P × ℕ × ℕ × List Bool => skEncryptWord P p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd (encPublicKey P) (encProd encNat (encProd encNat encBits))) encCiphertextWord := by
  let encIn := encProd (encPublicKey P) (encProd encNat (encProd encNat encBits))
  have hid := ComputableInPolyTime.id' (encIn := encIn)
  have hraw : ComputableInPolyTime
      (fun p : PublicKey P × ℕ × ℕ × List Bool => (p.1.desc, (p.1.g₁Word, p.1.pkWord)))
      encIn (encProd P.G₀.encDesc (encProd encBits encBits)) :=
    (ComputableInPolyTime.of_eq (f := fun pk : PublicKey P => (pk.desc, (pk.g₁Word, pk.pkWord)))
      (encIn := encPublicKey P) (encOut := encProd P.G₀.encDesc (encProd encBits encBits))
      fun _ => rfl).comp hid.fst'
  have hd := hraw.fst'
  have hg₁ := hraw.snd'.fst'
  have hpk := hraw.snd'.snd'
  have hidTag := hid.snd'.fst'
  have hr := hid.snd'.snd'.fst'
  have hm := hid.snd'.snd'.snd'
  have hg₂ := P.G₁.computableInPolyTime_encode_generator hd
  have hbase := P.G₁.toFamily.computableInPolyTime_add_comp hd hpk
    (P.G₁.toFamily.computableInPolyTime_smul_comp hd hidTag hg₂)
  have hu := P.G₁.toFamily.computableInPolyTime_smul_comp hd hr hbase
  have hpair := P.computableInPolyTime_pairEncoded.comp (hd.prod (hg₁.prod hg₂))
  have hmask := P.GT.toFamily.computableInPolyTime_smul_comp hd hr hpair
  have hv := P.GT.toFamily.computableInPolyTime_add_comp hd hm hmask
  exact computableInPolyTime_ciphertextWord_mk hu hv

theorem skEncryptWord_eq (P : PairingGroupFamily) (d : P.G₀.Desc)
    (β s : ZMod (P.G₀.order d)) (idTag rNat : ℕ) (m : P.GT.Carrier d) :
    let pk : PublicKey P :=
      ⟨d, P.G₀.encode d (β • P.G₀.generator d), P.G₁.encode d (s • P.G₁.generator d)⟩
    let ct := (toParams P d β).encrypt (s • P.G₁.generator d) (idTag : ZMod (P.G₀.order d))
      (rNat : ZMod (P.G₀.order d)) m
    skEncryptWord P pk idTag rNat (P.GT.encode d m) =
      ⟨P.G₁.encode d ct.u, P.GT.encode d ct.v⟩ := by
  simp [skEncryptWord, Params.encrypt, toParams, P.G₁.smul_encode, P.G₁.add_encode,
    P.pairEncoded_encode, P.GT.smul_encode, P.GT.add_encode]

/-- Probabilistic word-level encryption of message scalar `mNat` to identity tag `idTag`. -/
@[expose] noncomputable def skEncrypt (P : PairingGroupFamily) (n : ℕ) (pk : PublicKey P)
    (idTag mNat : ℕ) : ProbComp CiphertextWord := do
  let r ← P.G₀.sampleExp n pk.desc
  let mWord := P.GT.smul (pk.desc, mNat, P.GT.toFamily.encode pk.desc (P.GT.generator pk.desc))
  return skEncryptWord P pk idTag r mWord

theorem isPPTOn_skEncrypt (P : PairingGroupFamily) :
    IsPPTOn (encProd encUnary (encProd (encPublicKey P) (encProd encNat encNat)))
      encCiphertextWord (fun input => skEncrypt P input.1 input.2.1 input.2.2.1 input.2.2.2) := by
  let encIn := encProd encUnary (encProd (encPublicKey P) (encProd encNat encNat))
  have hid := ComputableInPolyTime.id' (encIn := encIn)
  have hraw : ComputableInPolyTime
      (fun x : ℕ × PublicKey P × ℕ × ℕ => (x.2.1.desc, (x.2.1.g₁Word, x.2.1.pkWord)))
      encIn (encProd P.G₀.encDesc (encProd encBits encBits)) :=
    (ComputableInPolyTime.of_eq (f := fun pk : PublicKey P => (pk.desc, (pk.g₁Word, pk.pkWord)))
      (encIn := encPublicKey P) (encOut := encProd P.G₀.encDesc (encProd encBits encBits))
      fun _ => rfl).comp hid.snd'.fst'
  have hd : ComputableInPolyTime (fun x : ℕ × PublicKey P × ℕ × ℕ => x.2.1.desc)
      encIn P.G₀.encDesc := hraw.fst'.of_enc_eq fun _ => rfl
  have hr := P.G₀.isPPTOn_sampleExp hid.fst' hd
  let encOut := encProd encIn encNat
  have hq := ComputableInPolyTime.id' (encIn := encOut)
  have hqd := hd.comp hq.fst'
  have hm := P.GT.toFamily.computableInPolyTime_smul_comp hqd hq.fst'.snd'.snd'.snd'
    (P.GT.computableInPolyTime_encode_generator hqd)
  have hres := (computableInPolyTime_skEncryptWord P).comp
    (hq.fst'.snd'.fst'.prod (hq.fst'.snd'.snd'.fst'.prod (hq.snd'.prod hm)))
  exact IsPPTOn.bind_with hr hres.isPPTOn

/-- Deterministic word-level decryption returning the encoded `GT` message word. -/
@[expose] def skDecrypt (P : PairingGroupFamily) (pk : PublicKey P) (skWord : List Bool)
    (ct : CiphertextWord) : List Bool :=
  subGT P pk.desc ct.vWord (P.pairEncoded (pk.desc, skWord, ct.uWord))

@[fun_prop] theorem computableInPolyTime_skDecrypt (P : PairingGroupFamily) :
    ComputableInPolyTime (fun p : PublicKey P × List Bool × CiphertextWord =>
      skDecrypt P p.1 p.2.1 p.2.2)
      (encProd (encPublicKey P) (encProd encBits encCiphertextWord)) encBits := by
  let encIn := encProd (encPublicKey P) (encProd encBits encCiphertextWord)
  have hid := ComputableInPolyTime.id' (encIn := encIn)
  have hd : ComputableInPolyTime (fun p : PublicKey P × List Bool × CiphertextWord => p.1.desc)
      encIn P.G₀.encDesc :=
    ((ComputableInPolyTime.fst P.G₀.encDesc _).comp
      (ComputableInPolyTime.of_eq (f := fun pk : PublicKey P => (pk.desc, (pk.g₁Word, pk.pkWord)))
        (encIn := encPublicKey P) (encOut := encProd P.G₀.encDesc (encProd encBits encBits))
        fun _ => rfl)).comp hid.fst'
  have hct : ComputableInPolyTime
      (fun p : PublicKey P × List Bool × CiphertextWord => (p.2.2.uWord, p.2.2.vWord))
      encIn (encProd encBits encBits) :=
    (ComputableInPolyTime.of_eq (f := fun ct : CiphertextWord => (ct.uWord, ct.vWord))
      (encIn := encCiphertextWord) (encOut := encProd encBits encBits) fun _ => rfl).comp
      hid.snd'.snd'
  have hpair := P.computableInPolyTime_pairEncoded.comp (hd.prod (hid.snd'.fst'.prod hct.fst'))
  exact computableInPolyTime_subGT P hd hct.snd' hpair

/-! ### Decryption completeness -/

theorem skDecrypt_skEncryptWord (P : PairingGroupFamily) (d : P.G₀.Desc)
    (β s : ZMod (P.G₀.order d)) (idTag rNat : ℕ) (m : P.GT.Carrier d)
    (hne : s + (idTag : ZMod (P.G₀.order d)) ≠ 0) :
    let pk : PublicKey P :=
      ⟨d, P.G₀.encode d (β • P.G₀.generator d), P.G₁.encode d (s • P.G₁.generator d)⟩
    let skWord := P.G₀.encode d ((toParams P d β).extractKey s (idTag : ZMod (P.G₀.order d)))
    skDecrypt P pk skWord (skEncryptWord P pk idTag rNat (P.GT.encode d m)) =
      P.GT.encode d m := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro pk skWord
  rw [skEncryptWord_eq]
  simp only [skDecrypt, pk, skWord, P.pairEncoded_encode, subGT_encode]
  congr 1
  simpa [Params.decrypt, Params.mpk, toParams] using
    (toParams P d β).decrypt_encrypt hne (rNat : ZMod (P.G₀.order d)) m

/-- Word-level decryption completeness: for any key pair `(pk, sk) ← skKeyGen` and ciphertext
`ct ← skEncrypt n pk idTag mNat`, `skDecrypt` recovers `encode ((mNat : ZMod q) • gT)` whenever
`sk.sNat + idTag ≢ 0 (mod q)`. -/
theorem skDecrypt_skEncrypt (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    {pk : PublicKey P} {sk : SecretKey P}
    (hk : (pk, sk) ∈ (ProbComp.eval (skKeyGen P n d)).support)
    (idTag mNat : ℕ) {ct : CiphertextWord}
    (he : ct ∈ (ProbComp.eval (skEncrypt P n pk idTag mNat)).support)
    (hne : ((sk.sNat + idTag : ℕ) : ZMod (P.G₀.order d)) ≠ 0) :
    skDecrypt P pk (skExtract P sk idTag) ct =
      P.GT.encode d ((mNat : ZMod (P.G₀.order d)) • P.GT.generator d) := by
  simp only [skKeyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hk
  rcases hk with ⟨β, _, s, _, hpksk⟩
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hpksk
  simp only [skEncrypt, skKeyGenPair, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at he
  rcases he with ⟨r, _, hct⟩
  subst hct
  dsimp only [skKeyGenPair] at hne ⊢
  rw [skExtract_eq_encode P ⟨d, β, s⟩ idTag hne, P.G₀.smul_encode, P.G₁.smul_encode,
    P.GT.smul_encode]
  simpa [skKeyGenPair, P.G₀.smul_encode, P.G₁.smul_encode, Nat.cast_add] using
    skDecrypt_skEncryptWord P d (β : ZMod (P.G₀.order d)) (s : ZMod (P.G₀.order d))
      idTag r ((mNat : ZMod (P.G₀.order d)) • P.GT.generator d)
      (by simpa [Nat.cast_add] using hne)

end Cslib.Crypto.SakaiKasaharaIBE
